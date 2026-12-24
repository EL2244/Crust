//! One batch of key generation. All active parties must act. A batch ends with keys, or it is void, shows all
//! its values and names those at fault, and the caller starts the next batch without them.
use crate::blame::{self, Record};
use crate::hash;
use crate::key::{Key, Keys};
use crate::ring::{self, VECTOR};
use crate::secret::{self, DIGITS, SQUARES};
use varve::count::{self, Held};
use varve::deal::{Dealt, Frame, Shares, Sharing, wipe};
use varve::log::{self, Post};
use varve::open::{self, Points, packed};
use varve::session::{collect, posted, proved};
use varve::setup::{Identity, Setup, TAIL, others, place, set_bytes};
use varve::source::Source;
use varve::wire::{DIGEST, Digest};
use varve::{Abort, Carry, Table, ext, field};
use zeroize::Zeroizing;

/// The step of a post.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// A fresh key for this batch.
    Join = 17,
    /// The two dealings.
    Deal,
    /// Statements on the dealings.
    State,
    /// The first round of the squares.
    Spread,
    /// The second round of the squares.
    Gather,
    /// Go or void.
    Decide,
    /// The seed of a void batch.
    Reveal,
    /// A point of the digits of the matrix seeds.
    Digits,
    /// The first round of the keys.
    SpreadKeys,
    /// The second round of the keys.
    GatherKeys,
    /// The signature on the root.
    Show,
}

/// How a batch ends.
pub enum End {
    /// The keys, with T signatures on their root.
    Keys(Keys, Vec<u8>),
    /// The batch is void.
    Void {
        /// The parties whose signed posts prove a fault.
        named: Vec<u16>,
        /// The parties from which a post is lacking. They are at fault only if the log is timely.
        silent: Vec<u16>,
        /// What the next batch needs. It leaves out the named parties, and the silent ones if the plan says timely.
        carry: Carry,
    },
}

type Values = Zeroizing<Vec<u16>>;

/// A member of a batch.
pub struct Member {
    me: u16,
    last: Option<Step>,
    context: Digest,
    /// The digest of the table's root, the number of the batch and the parties left out.
    base: Digest,
    /// The run of the table, which names keys and messages.
    run: Digest,
    table_root: Digest,
    active: Vec<u16>,
    seed: Source,
    /// The coins of signatures, which outlast the seeds and do not give them.
    hedge: Source,
    frame: Option<Frame>,
    /// The dealer's own points.
    own: Shares,
    held: Vec<Held>,
    counted: Digest,
    /// The member's points of all a and then of all digits.
    values: Values,
    squares: Vec<u16>,
    /// The ranks of the views that get a key, and the seeds of their matrices.
    ranks: Vec<usize>,
    seeds: Vec<[u8; 32]>,
    /// The seed, keys and tails of the phase, and the key that signs all posts but the last.
    carry: Carry,
    signer: Option<ext::SigningKey>,
    record: Record,
    keys: Option<Keys>,
}

fn need<T>(value: Option<T>) -> Result<T, Abort> {
    match value {
        Some(value) => Ok(value),
        None => Err(Abort::TooFew),
    }
}

/// Whether the posts of a step have parts.
fn parted(step: Step) -> bool {
    step == Step::Deal || step == Step::Spread || step == Step::SpreadKeys
}

/// The posts of these parties. A post that names parts at a step that has none is malformed, and loses its body.
fn of_parties(parties: &[u16], step: Step, posts: &[Post]) -> Vec<Post> {
    let mut out = Vec::new();
    for i in 0..posts.len() {
        let mut post = posts[i].clone();
        if !parted(step) && !post.parts.is_empty() {
            post.body.from = post.body.to;
        }
        if place(parties, post.sender).is_some() {
            out.push(post);
        }
    }
    out
}

/// Whether T parties signed the root of the keys beside the root of the table.
pub fn certified(setup: &Setup, table_root: &Digest, keys_root: &Digest, proof: &[u8]) -> bool {
    proved(setup, Step::Show as u8, &hash::shown(table_root, keys_root), proof)
}

/// Whether a post of these parties, or a part that a post names, did not come. posts holds theirs alone.
fn lacking(parties: &[u16], step: Step, posts: &[Post]) -> bool {
    let mut any = posts.len() < parties.len();
    for i in 0..posts.len() {
        any = any || (parted(step) && posts[i].parts.len() > 1 && posts[i].part.is_none());
    }
    any
}

/// Adds the parties that are not yet in the list.
fn add_new(list: &mut Vec<u16>, parties: &[u16]) {
    for i in 0..parties.len() {
        if place(list, parties[i]).is_none() {
            list.push(parties[i]);
        }
    }
}

/// The two sharings of a batch: uniform values at degree f, and zeros at degree 2f.
pub(crate) fn sharings(setup: &Setup, frame: &mut Frame) {
    let (keys, rows) = (setup.plan.count, frame.members.len() - setup.f);
    frame.sharings.push(Sharing {
        degree: setup.f,
        len: (keys * (SQUARES + DIGITS)).div_ceil(rows),
        zero: false,
    });
    frame.sharings.push(Sharing { degree: 2 * setup.f, len: (keys * SQUARES).div_ceil(rows), zero: true });
}

/// A member's dealing, which follows from its seed and the frame.
pub(crate) fn deal(frame: &Frame, me: u16, seed: &Source) -> Option<Dealt> {
    let bound = seed.under(&frame.run);
    let uniform = bound.values(4, 0, frame.sharings[0].len);
    frame.deal(me, &[uniform, Zeroizing::new(Vec::new())], &bound)
}

fn raise(powers: &mut [u16], by: &[u16]) {
    for k in 0..powers.len() {
        let power = powers[k];
        powers[k] = field::mul(power, by[k]);
    }
}

/// One value y_j of each dealer j gives the sums of j^l y_j for l below the number of dealers less f.
fn power_sums(f: usize, dealers: &[u16], rows: &[Vec<u16>], len: usize) -> Vec<u16> {
    let (all, mut powers) = (field::first(dealers.len()), vec![1; dealers.len()]);
    let mut out = Vec::with_capacity(len * (dealers.len() - f));
    for _ in 0..dealers.len() - f {
        out.extend_from_slice(&Zeroizing::new(field::combine(&powers, rows, &all, 0, len)));
        raise(&mut powers, dealers);
    }
    out
}

/// These sums on one sharing, whose points are taken out and erased.
fn extract(f: usize, dealers: &[u16], shares: &mut [Shares], kind: usize, len: usize) -> Values {
    let mut rows = Vec::new();
    for k in 0..dealers.len() {
        rows.push(core::mem::take(&mut *shares[k][kind]));
    }
    let out = Zeroizing::new(power_sums(f, dealers, &rows, len));
    wipe(&mut rows);
    out
}

fn add_squares(list: &mut [u16], values: &[u16]) {
    for i in 0..list.len() {
        let zeta = list[i];
        list[i] = field::add(zeta, field::mul(values[i], values[i]));
    }
}

/// A member's points of the uniform values, and its parts of the first round on a^2 + zeta.
pub(crate) fn squares(setup: &Setup, frame: &Frame, shares: &mut [Shares]) -> (Values, Vec<Vec<u8>>) {
    let values = extract(setup.f, &frame.members, shares, 0, frame.sharings[0].len);
    let mut list = extract(setup.f, &frame.members, shares, 1, frame.sharings[1].len);
    list.truncate(setup.plan.count * SQUARES);
    add_squares(&mut list, &values);
    let parts = open::spread(setup.n, setup.f, &frame.members, &list);
    (values, parts)
}

/// The number of columns of the squares.
pub(crate) fn width(setup: &Setup) -> usize {
    open::columns(setup.f, setup.plan.count * SQUARES)
}

/// Takes the member's points out of the posts that hold some.
fn points_of(counted: &mut [Held]) -> Vec<Shares> {
    let mut shares = Vec::new();
    for k in 0..counted.len() {
        if let Some(points) = counted[k].shares.take() {
            shares.push(points);
        }
    }
    shares
}

/// Appends a member's points of t and of the offset, from its points of s, e and the tail.
fn add_key(both: &mut [u16], rho: &[u8; 32], tail: &[u16], list: &mut Vec<u16>) {
    let mut offset = Zeroizing::new(secret::pack(&both[..VECTOR]));
    field::sub_assign(&mut offset, tail);
    ring::ntt(both);
    let mut vector = Zeroizing::new(ring::matrix_times(rho, &both[..VECTOR]));
    field::add_assign(&mut vector, &both[VECTOR..]);
    list.extend_from_slice(&vector);
    list.extend_from_slice(&offset);
}

/// The ranks of the views that get a key, the seeds of their matrices, and the member's points for them if it has
/// the tails.
fn keyed(
    keys: usize,
    values: &[u16],
    squares: &[u16],
    digits: &[u16],
    tails: &[u16],
) -> (Vec<usize>, Vec<[u8; 32]>, Values) {
    let roots = secret::inverse_roots();
    let (mut ranks, mut seeds) = (Vec::new(), Vec::new());
    let mut list = Vec::with_capacity(keys * (VECTOR + TAIL));
    for rank in 0..keys {
        let (from, to) = (rank * SQUARES, (rank + 1) * SQUARES);
        if let Some(mut both) = secret::secret(&values[from..to], &squares[from..to], &roots) {
            let rho = secret::matrix_seed(&digits[rank * DIGITS..(rank + 1) * DIGITS]);
            ranks.push(rank);
            seeds.push(rho);
            if !tails.is_empty() {
                add_key(&mut both, &rho, &tails[rank * TAIL..], &mut list);
            }
        }
    }
    (ranks, seeds, Zeroizing::new(list))
}

/// The key of each keyed view, from the opened list.
fn opened(
    setup: &Setup,
    run: &Digest,
    ranks: &[usize],
    seeds: &[[u8; 32]],
    list: &[u16],
) -> Vec<Option<Key>> {
    let mut keys = vec![None; setup.plan.count];
    for k in 0..ranks.len() {
        let (from, view) = (k * (VECTOR + TAIL), setup.plan.keyed(ranks[k]));
        let (vector, offset) = (&list[from..from + VECTOR], &list[from + VECTOR..from + VECTOR + TAIL]);
        keys[ranks[k]] = Some(Key::new(setup.sid, *run, view, vector, &seeds[k], offset));
    }
    keys
}

impl Member {
    /// Party me in the batch that carry names, once the chain has fixed the table. The parties left
    /// out and the corrupt ones must number f at most. It hands the carry back past batch f + 1, with more than f
    /// left out or me among them, with no keyed view, for a carry of another party, for a carry or table of another
    /// session or run, or if an active party did not join the session.
    #[allow(clippy::result_large_err)]
    pub fn new(setup: &Setup, me: u16, table: &Table, carry: Carry) -> Result<Member, Carry> {
        let _wipe = varve::wire::wipe_stack();
        if table.head.sid != setup.sid {
            return Err(carry);
        }
        Member::start(setup, me, &table.root(), &table.head.run, carry)
    }

    #[inline(never)]
    #[allow(clippy::result_large_err)]
    fn start(
        setup: &Setup,
        me: u16,
        table_root: &Digest,
        run: &Digest,
        carry: Carry,
    ) -> Result<Member, Carry> {
        let active = others(setup.n, carry.faulty());
        let sizes = active.len() + carry.faulty().len() == setup.n && carry.faulty().len() <= setup.f;
        if !sizes
            || carry.seed().owner() != me
            || *carry.sid() != setup.sid
            || *carry.run() != *run
            || !carry.keys().holds(&active)
            || place(&active, me).is_none()
            || carry.batch() < 1
            || carry.batch() > setup.f + 1
            || setup.plan.count == 0
        {
            return Err(carry);
        }
        let base = hash::batch(table_root, carry.batch(), &set_bytes(carry.faulty()));
        let signer = match count::signer(carry.seed()) {
            Some((signer, _)) => signer,
            None => return Err(carry),
        };
        Ok(Member {
            me,
            last: None,
            context: base,
            base,
            run: *run,
            table_root: *table_root,
            active,
            seed: Source::new(&carry.seed().under(&base).key(8, 0), me, &base),
            hedge: Source::new(&carry.seed().under(&base).key(3, 0), me, &base),
            frame: None,
            own: Vec::new(),
            held: Vec::new(),
            counted: base,
            values: Zeroizing::new(Vec::new()),
            squares: Vec::new(),
            ranks: Vec::new(),
            seeds: Vec::new(),
            carry,
            signer: Some(signer),
            record: Record::new(),
            keys: None,
        })
    }

    /// The step and the context of the last post. A member whose batch ended void says Show.
    pub fn posted(&self) -> (Option<Step>, Digest) {
        (self.last, self.context)
    }

    /// Whether the member holds no secret of the phase but the coins of signatures.
    pub fn erased(&self) -> bool {
        let points = self.own.is_empty() && self.held.is_empty() && self.values.is_empty();
        let seeds = self.seed.is_spent() && self.carry.seed().is_spent();
        points && seeds && self.carry.tails().is_empty() && self.signer.is_none()
    }

    fn post(
        &mut self,
        identity: &Identity,
        step: Step,
        context: Digest,
        body: &[u8],
        parts: &[Vec<u8>],
    ) -> Result<Vec<u8>, Abort> {
        self.last = Some(step);
        self.context = context;
        let rnd = self.hedge.key(9, step as u16);
        if step == Step::Show {
            return log::seal(identity.signing_key(), self.me, &context, step as u8, body, parts, &rnd);
        }
        match &self.signer {
            Some(key) => log::seal(key, self.me, &context, step as u8, body, parts, &rnd),
            None => Err(Abort::Order),
        }
    }

    fn void(&mut self, identity: &Identity) -> Result<Vec<u8>, Abort> {
        self.post(identity, Step::Decide, self.base, &[], &[])
    }

    /// Takes the posts of the batch so far, none at the start, and gives the next post. On a timely log, each call
    /// up to the one that reads the results takes the whole log up to a position that is the same for all. After
    /// TooFew the member has posted nothing, and the call may be made again with more posts.
    pub fn round(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let _wipe = varve::wire::wipe_stack();
        if self.early(setup, incoming) {
            return Err(Abort::TooFew);
        }
        self.step(setup, identity, incoming)
    }

    /// On a timely log a lack counts as a fault, so a call that is repeated on one delivery would void the batch
    /// and leave the member out. It waits for its own last post, unless T parties have signed void.
    fn early(&self, setup: &Setup, incoming: &[u8]) -> bool {
        let last = match self.last {
            Some(last) => last,
            None => return false,
        };
        if !setup.plan.timely || last == Step::Decide || last == Step::Reveal || last == Step::Show {
            return false;
        }
        match (
            self.read(setup, &self.context, last, incoming),
            self.read(setup, &self.base, Step::Decide, incoming),
        ) {
            (Ok(posts), Ok(voids)) => {
                log::by(&posts, self.me).is_none() && log::count(&voids, incoming, &[]) < setup.t
            }
            _ => false,
        }
    }

    #[inline(never)]
    fn step(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        if *self.carry.sid() != setup.sid {
            return Err(Abort::Order);
        }
        let last = match self.last {
            None => {
                let key = ext::kem_key(&count::kem_seed(&self.seed));
                return self.post(identity, Step::Join, self.base, &key, &[]);
            }
            Some(last) => last,
        };
        let posts = self.read(setup, &self.context, last, incoming)?;
        if (last as u8) <= Step::Decide as u8 {
            self.record.note(last, &posts, incoming);
        }
        if !setup.plan.timely && (last as u8) < Step::Gather as u8 && lacking(&self.active, last, &posts) {
            return self.wait(setup, identity, incoming);
        }
        match last {
            Step::Join => self.deal(setup, identity, &posts, incoming),
            Step::Deal => self.state(identity, &posts, incoming),
            Step::State => self.spread(setup, identity, &posts, incoming),
            Step::Spread => self.gather(setup, identity, &posts, incoming),
            Step::Gather => self.decide(setup, identity, &posts, incoming),
            Step::Decide => self.follow(setup, identity, &posts, incoming),
            Step::Digits => self.spread_keys(setup, identity, &posts, incoming),
            Step::SpreadKeys => self.gather_keys(setup, identity, &posts, incoming),
            Step::GatherKeys => self.show(setup, identity, &posts, incoming),
            Step::Reveal | Step::Show => Err(Abort::Order),
        }
    }

    /// With no deadline, a lack is no fault. The member waits, unless T parties have decided the batch.
    fn wait(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let decisions = self.read(setup, &self.base, Step::Decide, incoming)?;
        self.follow(setup, identity, &decisions, incoming)
    }

    fn note(&mut self, setup: &Setup, context: Digest, step: Step, incoming: &[u8]) -> Result<(), Abort> {
        let posts = self.read(setup, &context, step, incoming)?;
        if !setup.plan.timely || step as u8 >= Step::Gather as u8 || self.record.holds(step, &posts) {
            self.record.note(step, &posts, incoming);
        }
        Ok(())
    }

    /// Adds to the record what stands beside the seeds. All results and decisions count. On a timely log an
    /// earlier step gains only marks for second posts, and none if a post of a sender that missed it has come.
    fn catch_up(&mut self, setup: &Setup, incoming: &[u8]) -> Result<(), Abort> {
        self.note(setup, self.base, Step::Join, incoming)?;
        self.note(setup, self.base, Step::Decide, incoming)?;
        if self.frame.is_none() {
            let joins = self.read(setup, &self.base, Step::Join, incoming)?;
            let mut frame = count::frame(setup.n, &self.base, 0, &joins, incoming);
            if setup.plan.timely || frame.members != self.active {
                return Ok(());
            }
            sharings(setup, &mut frame);
            self.frame = Some(frame);
        }
        let run = need(self.frame.as_ref())?.run;
        self.note(setup, run, Step::Deal, incoming)?;
        self.note(setup, run, Step::State, incoming)?;
        let counted = self.record.counted(need(self.frame.as_ref())?);
        self.note(setup, counted, Step::Spread, incoming)?;
        self.note(setup, counted, Step::Gather, incoming)
    }

    /// The posts of active parties under their keys for this phase.
    fn read(&self, setup: &Setup, context: &Digest, step: Step, incoming: &[u8]) -> Result<Vec<Post>, Abort> {
        let all = log::read(setup.n, self.carry.keys(), context, step as u8, self.me, incoming)?;
        Ok(of_parties(&self.active, step, &all))
    }

    /// The keys, once the member has made them. The caller stores them before the signature on their root leaves.
    pub fn keys(&self) -> &Option<Keys> {
        &self.keys
    }

    /// Takes the posts of the batch so far, after the post Show or Reveal. On a timely log they are the whole log
    /// up to a position that is the same for all. After TooFew it may be called again.
    pub fn finish(&mut self, setup: &Setup, incoming: &[u8]) -> Result<End, Abort> {
        let _wipe = varve::wire::wipe_stack();
        if *self.carry.sid() != setup.sid {
            return Err(Abort::Order);
        }
        if self.last == Some(Step::Reveal) {
            if setup.plan.timely && !self.shown(setup, incoming) {
                return Err(Abort::TooFew);
            }
            return self.blame(setup, incoming);
        }
        let root = match &self.keys {
            Some(keys) => hash::shown(&self.table_root, &keys.root()),
            None => return Err(Abort::Order),
        };
        let posts = log::read(setup.n, &setup.keys, &setup.sid, Step::Show as u8, self.me, incoming)?;
        let proof = collect(setup, &root, &posts, incoming)?;
        Ok(End::Keys(need(self.keys.take())?, proof))
    }

    /// Whether the delivery holds the member's own seed. On an older reading all parties would count as silent.
    fn shown(&self, setup: &Setup, incoming: &[u8]) -> bool {
        match self.read(setup, &self.base, Step::Reveal, incoming) {
            Ok(posts) => log::by(&posts, self.me).is_some(),
            Err(_) => false,
        }
    }

    /// Replays the batch. With no deadline, it waits for the posts of all parties that are not named.
    #[inline(never)]
    fn blame(&mut self, setup: &Setup, incoming: &[u8]) -> Result<End, Abort> {
        self.catch_up(setup, incoming)?;
        let posts = self.read(setup, &self.base, Step::Reveal, incoming)?;
        let found =
            blame::replay(setup, &self.base, &self.active, &self.frame, &self.record, &posts, incoming);
        if !setup.plan.timely && found.open() {
            return Err(Abort::TooFew);
        }
        let mut carry = core::mem::replace(&mut self.carry, Carry::spent());
        let mut faulty = carry.faulty().to_vec();
        add_new(&mut faulty, &found.named);
        if setup.plan.timely {
            add_new(&mut faulty, &found.silent);
        }
        carry.next(faulty);
        self.last = Some(Step::Show);
        self.signer = None;
        self.seed = Source::spent();
        self.values = Zeroizing::new(Vec::new());
        self.own = Vec::new();
        self.held = Vec::new();
        Ok(End::Void { named: found.named, silent: found.silent, carry })
    }

    fn deal(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let mut frame = count::frame(setup.n, &self.base, 0, posts, incoming);
        if frame.members != self.active {
            return self.void(identity);
        }
        if !posted(posts, incoming, self.me, &ext::kem_key(&count::kem_seed(&self.seed))) {
            return Err(Abort::Order);
        }
        sharings(setup, &mut frame);
        let dealt = need(deal(&frame, self.me, &self.seed))?;
        let reply = self.post(identity, Step::Deal, frame.run, &dealt.body, &dealt.parts);
        self.frame = Some(frame);
        self.own = dealt.own;
        reply
    }

    fn state(&mut self, identity: &Identity, posts: &[Post], incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let own = core::mem::take(&mut self.own);
        let dk = ext::kem_expanded(&count::kem_seed(&self.seed));
        let (held, statement) =
            count::receive(need(self.frame.as_ref())?, self.me, &dk, own, posts, incoming);
        self.held = held;
        self.post(identity, Step::State, self.context, &statement, &[])
    }

    /// All active parties must say good on one post of each. That also serves as the echo.
    fn spread(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        count::tally(need(self.frame.as_ref())?, &mut self.held, posts, incoming);
        let mut counted = count::counted(core::mem::take(&mut self.held), self.active.len());
        let mut shares = points_of(&mut counted);
        if shares.len() < self.active.len() {
            return self.void(identity);
        }
        self.counted = count::digest(&self.context, &counted);
        let (values, parts) = squares(setup, need(self.frame.as_ref())?, &mut shares);
        self.values = values;
        self.post(identity, Step::Spread, self.counted, &[], &parts)
    }

    /// The digest of the posts that were read, and the values at 0 if the parts of all active parties lie on
    /// polynomials of degree 2f. If a part is lacking, the post is empty.
    fn gather(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let mut body = Vec::new();
        if blame::all_parts(&self.active, posts) {
            let points = Points::of_parts(posts, incoming, width(setup));
            body = blame::read_digest(posts).to_vec();
            if let Some(values) = points.open(2 * setup.f, self.active.len()) {
                field::pack(&values, &mut body);
            }
        }
        self.post(identity, Step::Gather, self.counted, &body, &[])
    }

    fn go(&self) -> Digest {
        hash::go(&self.counted, &packed(&self.squares))
    }

    fn decide(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        match Points::of_ends(posts, incoming, DIGEST, width(setup)).list(setup.f, setup.plan.count * SQUARES)
        {
            None => {
                if !setup.plan.timely && lacking(&self.active, Step::Gather, posts) {
                    return self.wait(setup, identity, incoming);
                }
                self.void(identity)
            }
            Some(squares) => {
                self.squares = squares;
                let go = self.go();
                self.post(identity, Step::Decide, self.base, &go, &[])
            }
        }
    }

    fn reveal(&mut self, identity: &Identity) -> Result<Vec<u8>, Abort> {
        let seed = Zeroizing::new(*self.seed.seed());
        self.post(identity, Step::Reveal, self.base, &seed[..], &[])
    }

    /// The squares from results that came late, beside the decisions.
    fn late_squares(&self, setup: &Setup, incoming: &[u8]) -> Result<Vec<u16>, Abort> {
        let results = self.read(setup, &self.counted, Step::Gather, incoming)?;
        need(
            Points::of_ends(&results, incoming, DIGEST, width(setup))
                .list(setup.f, setup.plan.count * SQUARES),
        )
    }

    /// The seed leaves only on T voids, and the digits only on T goes. No batch has both, and a member follows
    /// the side that has T signatures, whatever it signed.
    fn follow(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if log::count(posts, incoming, &[]) >= setup.t {
            return self.reveal(identity);
        }
        if self.values.is_empty() {
            return Err(Abort::TooFew);
        }
        if self.squares.is_empty() {
            self.squares = self.late_squares(setup, incoming)?;
        }
        if log::count(posts, incoming, &self.go()) < setup.t {
            return Err(Abort::TooFew);
        }
        let from = setup.plan.count * SQUARES;
        let body = packed(&self.values[from..from + setup.plan.count * DIGITS]);
        self.post(identity, Step::Digits, self.go(), &body, &[])
    }

    /// Makes the last use of the points, and erases them.
    fn spread_keys(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let points = Points::of_bodies(posts, incoming, setup.plan.count * DIGITS);
        let digits = need(points.open(setup.f, 2 * setup.f + 1))?;
        let tails = self.carry.take_tails();
        let (ranks, seeds, list) = keyed(setup.plan.count, &self.values, &self.squares, &digits, &tails);
        self.ranks = ranks;
        self.seeds = seeds;
        let mut parts = Vec::new();
        if !tails.is_empty() {
            parts = open::spread(setup.n, setup.f, &self.active, &list);
        }
        let reply = self.post(identity, Step::SpreadKeys, self.context, &[], &parts);
        self.values = Zeroizing::new(Vec::new());
        self.seed = Source::spent();
        self.carry.spend();
        reply
    }

    fn gather_keys(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let width = open::columns(setup.f, self.ranks.len() * (VECTOR + TAIL));
        let mut body = Vec::new();
        if let Some(values) = Points::of_parts(posts, incoming, width).open(setup.f, 2 * setup.f + 1) {
            body = packed(&values);
        } else if !setup.plan.timely {
            return Err(Abort::TooFew);
        }
        let reply = self.post(identity, Step::GatherKeys, self.context, &body, &[]);
        self.signer = None;
        reply
    }

    fn show(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let len = self.ranks.len() * (VECTOR + TAIL);
        let list = need(Points::of_bodies(posts, incoming, open::columns(setup.f, len)).list(setup.f, len))?;
        let keys = Keys::new(setup, self.run, opened(setup, &self.run, &self.ranks, &self.seeds, &list));
        let root = hash::shown(&self.table_root, &keys.root());
        self.keys = Some(keys);
        self.post(identity, Step::Show, setup.sid, &root, &[])
    }
}
