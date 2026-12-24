//! The session that prepares a table. A member is a machine that takes the delivery of one round and gives
//! its post for the next.
use crate::Abort;
use crate::count::{self, Held};
use crate::deal::{Dealt, Frame, Sharing};
use crate::ext;
use crate::field;
use crate::hash;
use crate::log::{self, Post};
use crate::open::{self, Points, packed};
use crate::setup::{COIN, Identity, Keyring, Setup, TAIL, WIDTH, others, place, set_bytes};
use crate::source::Source;
use crate::table::{self, Head, Row, Table};
use crate::wire::{CAPSULE, DIGEST, Digest, SIGNATURE, VERIFYING, same};
use zeroize::{Zeroize, Zeroizing};

/// The step of a post.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// A fresh key for this run.
    Join = 1,
    /// The dealing.
    Deal,
    /// Statements on the dealings.
    State,
    /// Answers to complaints.
    Answer,
    /// Files for the missing parties.
    File,
    /// The echo of all that counts.
    Echo,
    /// A point of the coin.
    Coin,
    /// The first round of the entries.
    Spread,
    /// The second round of the entries.
    Gather,
    /// The signature on the root.
    Show,
}

/// What a member takes on to make the keys of the keyed views. A tail pads one secret, so its use consumes it. A party
/// that runs a batch twice can sign both go and void. So only a member sets the name, run, seed, keys and tails, and
/// under a setup as Setup::new made it no batch comes twice. The fresh bytes of the process give the whole carry again
/// with the identity and the log, and `seed` gives the member's signing key and the seeds of its batches, so the
/// caller stores neither.
/// ```
/// let mut carry = varve::Carry::spent();
/// carry.next(vec![2]);
/// assert!(carry.seed().is_spent() && carry.batch() == 1 && carry.faulty() == [2]);
/// assert!(carry.sid() == carry.run() && carry.tails().is_empty() && carry.keys().holds(&[]));
/// ```
/// ```compile_fail
/// varve::Carry::spent().sid = [0; 48];
/// ```
/// ```compile_fail
/// varve::Carry::spent().run = [0; 48];
/// ```
/// ```compile_fail
/// varve::Carry::spent().seed = varve::source::Source::spent();
/// ```
/// ```compile_fail
/// varve::Carry::spent().batch = 1;
/// ```
/// ```compile_fail
/// varve::Carry::spent().faulty.clear();
/// ```
/// ```compile_fail
/// varve::Carry::spent().keys = varve::setup::Keyring::new();
/// ```
/// ```compile_fail
/// varve::Carry::spent().tails.clear();
/// ```
pub struct Carry {
    pub(crate) sid: Digest,
    pub(crate) run: Digest,
    seed: Source,
    pub(crate) batch: usize,
    pub(crate) faulty: Vec<u16>,
    keys: Keyring,
    pub(crate) tails: Zeroizing<Vec<u16>>,
}

impl Carry {
    /// What stands in the place of a carry that was handed on.
    pub fn spent() -> Carry {
        let (seed, keys, tails) = (Source::spent(), Keyring::new(), Zeroizing::new(Vec::new()));
        Carry { sid: [0; DIGEST], run: [0; DIGEST], seed, batch: 0, faulty: Vec::new(), keys, tails }
    }

    /// The name of the session.
    pub fn sid(&self) -> &Digest {
        &self.sid
    }

    /// The run. A carry serves the table of this run alone.
    pub fn run(&self) -> &Digest {
        &self.run
    }

    /// The seed of the phase that makes the keys.
    pub fn seed(&self) -> &Source {
        &self.seed
    }

    /// The number of the next batch, from 1.
    pub fn batch(&self) -> usize {
        self.batch
    }

    /// The parties that the next batch leaves out.
    pub fn faulty(&self) -> &[u16] {
        &self.faulty
    }

    /// The members' signature keys for the phase.
    pub fn keys(&self) -> &Keyring {
        &self.keys
    }

    /// The member's points of the tails of P_u(0), for all keyed views in turn, or none if it lacks them.
    pub fn tails(&self) -> &[u16] {
        &self.tails
    }

    /// Moves on to the next batch, which leaves out these parties. It serves the end of a batch that T parties made
    /// void, with the parties left out so far and those that the replay adds, and it tests none of this.
    pub fn next(&mut self, faulty: Vec<u16>) {
        self.batch += 1;
        self.faulty = faulty;
    }

    /// Takes the tails out for their one use.
    pub fn take_tails(&mut self) -> Zeroizing<Vec<u16>> {
        core::mem::replace(&mut self.tails, Zeroizing::new(Vec::new()))
    }

    /// Erases the seed.
    pub fn spend(&mut self) {
        self.seed = Source::spent();
    }
}

/// What a member holds at the end.
pub struct Done {
    /// The table.
    pub table: Table,
    /// T signatures on its root, each after its signer's number.
    pub proof: Vec<u8>,
    /// What the next phase needs, if the plan has keyed views.
    pub carry: Option<Carry>,
}

/// A member of a session.
pub struct Member {
    me: u16,
    /// The name of the session, which each call must bring.
    sid: Digest,
    /// The step of the last post, if any.
    last: Option<Step>,
    /// The digest under which the last post was signed.
    context: Digest,
    seed: Source,
    /// The same seed under the run's name, for the own part of the coin and the coins of dealing and files.
    bound: Source,
    /// The coins of signatures, which outlast the seed and do not give it.
    hedge: Source,
    /// The body of this process's join.
    join: Vec<u8>,
    /// The join list of the run.
    roster: Vec<u8>,
    /// The key that signs all posts between the join and the root, and those of the members.
    signer: Option<ext::SigningKey>,
    keys: Keyring,
    frame: Option<Frame>,
    dealt: Option<Dealt>,
    held: Vec<Held>,
    /// The member's points of the counted dealings, or none if it lacks one.
    shares: Vec<Vec<u16>>,
    head: Option<Head>,
    capsules: Vec<u8>,
    /// The listed files, by missing party and then by helper.
    files: Vec<Vec<u16>>,
    /// The shown tags at the helpers' points, by helper.
    shown: Vec<Vec<u16>>,
    carry: Option<Carry>,
    table: Option<Table>,
}

/// The coins of one process. They are hidden while either input is, and the lasting secret alone does not give them.
pub fn process_seed(identity: &Identity, me: u16, fresh: &[u8; 32], sid: &Digest) -> Source {
    Source::new(&Zeroizing::new(hash::process(me as u8, &identity.secret, fresh, sid)), me, sid)
}

/// The coins of the phase that makes the keys of the keyed views.
pub fn phase_seed(seed: &Source, me: u16, sid: &Digest) -> Source {
    Source::new(&seed.key(7, 0), me, sid)
}

/// The signature keys that the joins of the members hold at this place.
fn keyring(members: &[u16], at: usize, posts: &[Post], incoming: &[u8]) -> Keyring {
    let mut keys = Keyring::new();
    for i in 0..posts.len() {
        if place(members, posts[i].sender).is_some() {
            let from = posts[i].body.from + at;
            if let Some(key) = ext::phase_key(&incoming[from..from + VERIFYING]) {
                keys.add(posts[i].sender, key);
            }
        }
    }
    keys
}

/// Whether the post of party me has this body, and not that of an earlier process.
pub fn posted(posts: &[Post], incoming: &[u8], me: u16, body: &[u8]) -> bool {
    match log::by(posts, me) {
        Some(i) => same(&incoming[posts[i].body.from..posts[i].body.to], body),
        None => false,
    }
}

fn need<T>(value: Option<T>) -> Result<T, Abort> {
    match value {
        Some(value) => Ok(value),
        None => Err(Abort::TooFew),
    }
}

/// The values that are opened for all rows: the first part of each leaf.
fn entries_len(setup: &Setup, head: &Head) -> usize {
    let plan = setup.plan;
    WIDTH * head.dealers.len() * plan.rows() + plan.pad_at(plan.rows() + 1) * (head.dealers.len() - setup.t)
}

/// The tags of all rows on a vector of pads and masks.
fn tags(setup: &Setup, coin: &[u16], pairs: &[u16], out: &mut Vec<u16>) {
    for u in 1..setup.plan.rows() + 1 {
        out.extend_from_slice(&tag_at(setup, coin, pairs, u));
    }
}

fn tag_at(setup: &Setup, coin: &[u16], pairs: &[u16], u: usize) -> [u16; WIDTH] {
    let (pad, mask) = (setup.plan.pad_at(u), setup.plan.mask_at(u));
    table::tag(coin, &pairs[pad..pad + setup.plan.pad_len(u)], &pairs[mask..mask + WIDTH])
}

/// Whether a proof holds valid signatures of exactly T parties, in rising order, on a post with this step and root.
pub fn proved(setup: &Setup, step: u8, root: &Digest, proof: &[u8]) -> bool {
    if proof.len() != setup.t * (1 + SIGNATURE) {
        return false;
    }
    let mut last = 0;
    for k in 0..setup.t {
        let at = k * (1 + SIGNATURE);
        let j = proof[at] as u16;
        if j <= last
            || !log::signed(&setup.keys, &setup.sid, step, j, root, &proof[at + 1..at + 1 + SIGNATURE])
        {
            return false;
        }
        last = j;
    }
    true
}

/// Whether T parties signed the root of a table.
pub fn certified(setup: &Setup, root: &Digest, proof: &[u8]) -> bool {
    proved(setup, Step::Show as u8, root, proof)
}

fn shows(post: &Post, incoming: &[u8], root: &Digest) -> bool {
    let sized = post.parts.is_empty() && post.signature.to - post.signature.from == SIGNATURE;
    sized && same(&incoming[post.body.from..post.body.to], root)
}

/// The first T signatures on posts whose body is the root.
pub fn collect(setup: &Setup, root: &Digest, posts: &[Post], incoming: &[u8]) -> Result<Vec<u8>, Abort> {
    let mut proof = Vec::new();
    for i in 0..posts.len() {
        if shows(&posts[i], incoming, root) && proof.len() < setup.t * (1 + SIGNATURE) {
            proof.push(posts[i].sender as u8);
            proof.extend_from_slice(&incoming[posts[i].signature.from..posts[i].signature.to]);
        }
    }
    if proof.len() == setup.t * (1 + SIGNATURE) { Ok(proof) } else { Err(Abort::TooFew) }
}

impl Member {
    /// Party me, from 1, with 32 fresh bytes, if both keys of the identity stand at that place.
    pub fn at(setup: &Setup, identity: &Identity, me: u16, fresh: &[u8; 32]) -> Option<Member> {
        if setup.lists(identity, me) { Some(Member::new(setup, identity, me, fresh)) } else { None }
    }

    pub(crate) fn new(setup: &Setup, identity: &Identity, me: u16, fresh: &[u8; 32]) -> Member {
        let _wipe = crate::wire::wipe_stack();
        Member::start(setup, identity, me, fresh)
    }

    #[inline(never)]
    fn start(setup: &Setup, identity: &Identity, me: u16, fresh: &[u8; 32]) -> Member {
        let seed = process_seed(identity, me, fresh, &setup.sid);
        let hedge = Source::new(&seed.key(3, 0), me, &setup.sid);
        Member {
            me,
            sid: setup.sid,
            last: None,
            context: setup.sid,
            seed,
            hedge,
            join: Vec::new(),
            roster: Vec::new(),
            bound: Source::spent(),
            signer: None,
            keys: Keyring::new(),
            frame: None,
            dealt: None,
            held: Vec::new(),
            shares: Vec::new(),
            head: None,
            capsules: Vec::new(),
            files: Vec::new(),
            shown: Vec::new(),
            carry: None,
            table: None,
        }
    }

    /// The step and the context of the last post.
    pub fn posted(&self) -> (Option<Step>, Digest) {
        (self.last, self.context)
    }

    /// Whether the member holds no secret of the session but what the next phase needs.
    pub fn erased(&self) -> bool {
        let points = self.dealt.is_none() && self.held.is_empty() && self.shares.is_empty();
        points && self.seed.is_spent() && self.bound.is_spent() && self.signer.is_none()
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
        if step == Step::Join || step == Step::Show {
            return log::seal(&identity.signing, self.me, &context, step as u8, body, parts, &rnd);
        }
        match &self.signer {
            Some(key) => log::seal(key, self.me, &context, step as u8, body, parts, &rnd),
            None => Err(Abort::Order),
        }
    }

    /// The posts of a delivery, under the lasting keys after the join and under those of the run from then on.
    fn posts(&self, setup: &Setup, last: Step, incoming: &[u8]) -> Result<Vec<Post>, Abort> {
        if last == Step::Join {
            return log::read(setup.n, &setup.keys, &self.context, last as u8, self.me, incoming);
        }
        log::read(setup.n, &self.keys, &self.context, last as u8, self.me, incoming)
    }

    /// Takes the delivery of the last round, empty at the start, and gives the next post. After an abort the
    /// member hands out its carry and is dropped. It refuses an identity that is not listed at its place.
    pub fn round(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let _wipe = crate::wire::wipe_stack();
        if !setup.lists(identity, self.me) {
            return Err(Abort::Order);
        }
        match self.last {
            Some(Step::Deal) => self.guarded(setup, identity, incoming),
            _ => self.step(setup, identity, incoming),
        }
    }

    /// A guard against faults of the machine. A complaint on an honest dealer opens this member's point. So a
    /// statement with a complaint leaves only if the join list still gives run and members, the seed still gives the
    /// key of the join, each part that drew a complaint fails again when the delivery is read anew, and the statement
    /// says good on T dealers. Else the member erases the session and takes no more rounds. It keeps its carry only
    /// if the last test alone fails.
    #[inline(never)]
    fn guarded(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut reply = self.step(setup, identity, incoming)?;
        match self.check_again(setup, incoming, &reply) {
            Ok(()) => Ok(reply),
            Err(abort) => {
                reply.zeroize();
                self.erase();
                self.dealt = None;
                self.held = Vec::new();
                self.signer = None;
                self.seed = Source::spent();
                self.bound = Source::spent();
                self.last = Some(Step::Show);
                match abort {
                    Abort::TooFew => {}
                    _ => self.carry = None,
                }
                Err(abort)
            }
        }
    }

    fn check_again(&self, setup: &Setup, incoming: &[u8], reply: &[u8]) -> Result<(), Abort> {
        if count::says(reply, setup.n, count::COMPLAINT) == 0 {
            return Ok(());
        }
        let frame = need(self.frame.as_ref())?;
        if !count::names(&self.sid, &frame.run, &self.roster) {
            return Err(Abort::Signing);
        }
        if !count::lists(&self.roster, self.join.len(), &frame.members) {
            return Err(Abort::Signing);
        }
        let seed = count::kem_seed(&self.seed);
        if !same(&ext::kem_key(&seed), &self.join[..CAPSULE]) {
            return Err(Abort::Signing);
        }
        let posts = log::read(setup.n, &self.keys, &frame.run, Step::Deal as u8, self.me, incoming)?;
        if !count::fail_again(frame, self.me, &ext::kem_expanded(&seed), reply, &posts, incoming) {
            return Err(Abort::Signing);
        }
        if count::says(reply, setup.n, count::GOOD) < setup.t {
            return Err(Abort::TooFew);
        }
        Ok(())
    }

    /// Flips one bit of the seed, the join list or the members, as a fault of the machine would.
    #[cfg(feature = "lab")]
    pub(crate) fn spoil(&mut self, what: usize) {
        let mut seed = *self.seed.seed();
        seed[0] ^= u8::from(what == 0);
        self.seed = Source::new(&seed, self.me, &self.sid);
        self.roster[1] ^= u8::from(what == 1);
        if let Some(frame) = &mut self.frame {
            frame.members[1] ^= u16::from(what == 2) << 6;
        }
    }

    #[inline(never)]
    fn step(&mut self, setup: &Setup, identity: &Identity, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        if !same(&self.sid, &setup.sid) {
            return Err(Abort::Order);
        }
        let last = match self.last {
            None => return self.join(setup, identity),
            Some(last) => last,
        };
        let posts = self.posts(setup, last, incoming)?;
        match last {
            Step::Join => self.deal(setup, identity, &posts, incoming),
            Step::Deal => self.state(identity, &posts, incoming),
            Step::State => self.answer(setup, identity, &posts, incoming),
            Step::Answer => self.settle(setup, identity, &posts, incoming),
            Step::File => self.echo(setup, identity, &posts, incoming),
            Step::Echo => self.coin(setup, identity, &posts, incoming),
            Step::Coin => self.spread(setup, identity, &posts, incoming),
            Step::Spread => self.gather(setup, identity, &posts, incoming),
            Step::Gather => self.show(setup, identity, &posts, incoming),
            Step::Show => Err(Abort::Order),
        }
    }

    /// Takes the delivery of the signatures on the root. If too few came, it may be called again.
    pub fn finish(&mut self, setup: &Setup, incoming: &[u8]) -> Result<Done, Abort> {
        if !same(&self.sid, &setup.sid) {
            return Err(Abort::Order);
        }
        let root = match &self.table {
            Some(table) => table.root(),
            None => return Err(Abort::Order),
        };
        let posts = log::read(setup.n, &setup.keys, &setup.sid, Step::Show as u8, self.me, incoming)?;
        let proof = collect(setup, &root, &posts, incoming)?;
        Ok(Done { table: need(self.table.take())?, proof, carry: self.carry.take() })
    }

    /// The table, once the member has built it. The caller stores it before the signature on its root leaves.
    pub fn table(&self) -> &Option<Table> {
        &self.table
    }

    /// The join list that gives the run in which the member dealt. It is served with the table.
    pub fn joins(&self) -> Option<&[u8]> {
        if count::names(&self.sid, &self.frame.as_ref()?.run, &self.roster) {
            Some(&self.roster)
        } else {
            None
        }
    }

    /// What the next phase needs, also from a member that stopped while the others may still certify the table.
    /// It has tails only if the member passed the echo with a point of each dealer. It lives in memory alone.
    pub fn take_carry(&mut self) -> Option<Carry> {
        self.carry.take()
    }

    /// Posts the keys of this run, and the signature key of the next phase if there is one.
    fn join(&mut self, setup: &Setup, identity: &Identity) -> Result<Vec<u8>, Abort> {
        let mut body = ext::kem_key(&count::kem_seed(&self.seed));
        let (signer, key) = need(count::signer(&self.seed))?;
        body.extend_from_slice(&key);
        self.signer = Some(signer);
        if setup.plan.count > 0 {
            body.extend_from_slice(&need(count::signer(&phase_seed(&self.seed, self.me, &setup.sid)))?.1);
        }
        self.join = body.clone();
        self.post(identity, Step::Join, setup.sid, &body, &[])
    }

    /// Shares the pads and masks of all rows, and a part of the coin.
    fn deal(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let phases = if setup.plan.count > 0 { 2 } else { 1 };
        let mut frame = count::frame(setup.n, &setup.sid, phases * VERIFYING, posts, incoming);
        if frame.members.len() < setup.t {
            return Err(Abort::TooFew);
        }
        if !posted(posts, incoming, self.me, &self.join) {
            return Err(Abort::Order);
        }
        frame.sharings.push(Sharing { degree: setup.f, len: setup.plan.pairs_len() + COIN, zero: false });
        self.keys = keyring(&frame.members, CAPSULE, posts, incoming);
        if phases == 2 {
            let keys = keyring(&frame.members, CAPSULE + VERIFYING, posts, incoming);
            let seed = phase_seed(&self.seed, self.me, &setup.sid);
            let faulty = if setup.plan.timely { others(setup.n, &frame.members) } else { Vec::new() };
            self.carry = Some(Carry {
                sid: setup.sid,
                run: frame.run,
                seed,
                batch: 1,
                faulty,
                keys,
                tails: Zeroizing::new(Vec::new()),
            });
        }
        self.roster = count::joins(phases * VERIFYING, posts, incoming);
        self.bound = self.seed.under(&frame.run);
        let mut values = Zeroizing::new(Vec::with_capacity(setup.plan.pairs_len() + COIN));
        values.extend_from_slice(&table::pairs(setup, &frame.run, self.me, 0, &identity.own));
        values.extend_from_slice(&self.bound.values(4, 0, COIN));
        let dealt = need(frame.deal(self.me, &[values], &self.bound))?;
        let reply = self.post(identity, Step::Deal, frame.run, &dealt.body, &dealt.parts);
        self.frame = Some(frame);
        self.dealt = Some(dealt);
        reply
    }

    fn state(&mut self, identity: &Identity, posts: &[Post], incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut dealt = need(self.dealt.take())?;
        let own = core::mem::take(&mut dealt.own);
        self.dealt = Some(dealt);
        let dk = ext::kem_expanded(&count::kem_seed(&self.seed));
        let (held, statement) =
            count::receive(need(self.frame.as_ref())?, self.me, &dk, own, posts, incoming);
        self.held = held;
        self.post(identity, Step::State, self.context, &statement, &[])
    }

    fn answer(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if !count::tally(need(self.frame.as_ref())?, &mut self.held, posts, incoming) {
            return self.file(setup, identity);
        }
        let body = count::answer(setup.f, self.me, &self.held, need(self.dealt.as_ref())?, &self.bound);
        self.post(identity, Step::Answer, self.context, &body, &[])
    }

    fn settle(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        count::settle(need(self.frame.as_ref())?, &mut self.held, posts, incoming);
        self.file(setup, identity)
    }

    /// The member's point of the polynomials that share the pads and masks at j, by the weights of the base.
    fn column(&self, setup: &Setup, head: &Head, j: u16, len: usize) -> Zeroizing<Vec<u16>> {
        Zeroizing::new(field::through(&head.dealers[..setup.t], &self.shares, len, j))
    }

    /// Fixes the dealers, and posts a file if a party is missing.
    fn file(&mut self, setup: &Setup, identity: &Identity) -> Result<Vec<u8>, Abort> {
        self.dealt = None;
        let mut counted = count::counted(core::mem::take(&mut self.held), setup.t);
        if counted.len() < setup.t {
            return Err(Abort::TooFew);
        }
        let context = count::digest(&self.context, &counted);
        let dealers = dealers_of(&counted);
        self.shares = points_of(&mut counted);
        if self.shares.len() < dealers.len() {
            self.erase();
        }
        let missing = others(setup.n, &dealers);
        let (helpers, coin, capsules) = (Vec::new(), Vec::new(), table::capsules_digest(&[]));
        let head = Head { sid: setup.sid, run: self.context, dealers, missing, helpers, coin, capsules };
        if head.missing.is_empty() {
            self.head = Some(head);
            return self.post(identity, Step::Echo, context, &[], &[]);
        }
        let mut body = Vec::new();
        if !self.shares.is_empty() {
            body = self.help_all(setup, &head)?;
        }
        self.head = Some(head);
        self.post(identity, Step::File, context, &body, &[])
    }

    fn help_all(&self, setup: &Setup, head: &Head) -> Result<Vec<u8>, Abort> {
        let mut body = Vec::new();
        for k in 0..head.missing.len() {
            body.extend_from_slice(&self.help(setup, head, head.missing[k])?);
        }
        Ok(body)
    }

    /// A capsule to j, and this member's points of j's column less the pads and masks under the capsule's key.
    fn help(&self, setup: &Setup, head: &Head, j: u16) -> Result<Vec<u8>, Abort> {
        let coins = self.bound.key(5, j);
        let (mut out, key) = need(ext::encapsulate(&setup.encapsulation[j as usize - 1], &coins))?;
        let mut column = self.column(setup, head, j, setup.plan.pairs_len());
        field::sub_assign(&mut column, &table::pairs(setup, &head.run, j, self.me, &key));
        field::pack(&column, &mut out);
        Ok(out)
    }

    /// Lists the 2f + 1 lowest makers of well-formed files, and echoes all that counts.
    fn echo(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let missing = need(self.head.as_ref())?.missing.len();
        let members = &need(self.frame.as_ref())?.members;
        let (chosen, files) = whole_files(setup, members, missing, posts, incoming);
        if files.len() < 2 * setup.f + 1 {
            return Err(Abort::TooFew);
        }
        let mut head = need(self.head.take())?;
        self.capsules = capsules_of(setup, missing, &chosen, posts, incoming);
        self.files = by_missing(files, missing);
        let (helpers, mut listed) = makers(&chosen, posts);
        listed.extend_from_slice(&set_bytes(&helpers));
        head.helpers = helpers;
        head.capsules = table::capsules_digest(&self.capsules);
        self.head = Some(head);
        self.post(identity, Step::Echo, hash::listed(&self.context, &listed), &[], &[])
    }

    fn keep_tails(&mut self, setup: &Setup) -> Result<(), Abort> {
        let tails = self.tails(setup, need(self.head.as_ref())?);
        if let Some(mut carry) = self.carry.take() {
            carry.tails = tails;
            self.carry = Some(carry);
        }
        Ok(())
    }

    /// With T echoes under its own context, the member keeps its points of the tails and shows its point of the coin.
    fn coin(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        if log::count(posts, incoming, &[]) < setup.t {
            return Err(Abort::TooFew);
        }
        let mut body = Vec::new();
        if !self.shares.is_empty() {
            let (ones, all) = (vec![1; self.shares.len()], field::first(self.shares.len()));
            body = packed(&field::combine(&ones, &self.shares, &all, setup.plan.pairs_len(), COIN));
            self.keep_tails(setup)?;
        }
        self.post(identity, Step::Coin, self.context, &body, &[])
    }

    /// The member's points of the offsets of all rows, for each dealer outside the base.
    fn offsets(&self, setup: &Setup, head: &Head) -> Vec<Zeroizing<Vec<u16>>> {
        let pads = setup.plan.pad_at(setup.plan.rows() + 1);
        let mut offsets = Vec::new();
        for k in setup.t..head.dealers.len() {
            let mut column = self.column(setup, head, head.dealers[k], pads);
            field::sub_assign(&mut column, &self.shares[k]);
            offsets.push(column);
        }
        offsets
    }

    /// Appends the member's points of the dealers' tags and offsets in row u.
    fn entries_at(
        &self,
        setup: &Setup,
        head: &Head,
        offsets: &[Zeroizing<Vec<u16>>],
        u: usize,
        list: &mut Vec<u16>,
    ) {
        for k in 0..head.dealers.len() {
            list.extend_from_slice(&tag_at(setup, &head.coin, &self.shares[k], u));
        }
        for k in 0..offsets.len() {
            list.extend_from_slice(&offsets[k][setup.plan.pad_at(u)..setup.plan.pad_at(u + 1)]);
        }
    }

    /// The member's points of all tags and offsets of dealers, row by row.
    fn entries(&self, setup: &Setup, head: &Head) -> Zeroizing<Vec<u16>> {
        let offsets = self.offsets(setup, head);
        let mut list = Vec::with_capacity(entries_len(setup, head));
        for u in 1..setup.plan.rows() + 1 {
            self.entries_at(setup, head, &offsets, u, &mut list);
        }
        Zeroizing::new(list)
    }

    /// The member's points of the tags of all rows, for each missing party.
    fn missing_tags(&self, setup: &Setup, head: &Head) -> Vec<u16> {
        let mut shown = Vec::new();
        for k in 0..head.missing.len() {
            let column = self.column(setup, head, head.missing[k], setup.plan.pairs_len());
            tags(setup, &head.coin, &column, &mut shown);
        }
        shown
    }

    fn tails(&self, setup: &Setup, head: &Head) -> Zeroizing<Vec<u16>> {
        let column = self.column(setup, head, 0, setup.plan.pad_at(setup.plan.rows() + 1));
        let mut tails = Vec::with_capacity(TAIL * setup.plan.count);
        for rank in 0..setup.plan.count {
            let from = setup.plan.pad_at(setup.plan.keyed(rank)) + WIDTH;
            tails.extend_from_slice(&column[from..from + TAIL]);
        }
        Zeroizing::new(tails)
    }

    /// Decodes the coin, makes the last use of the points, and erases them.
    fn spread(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let coin = need(Points::of_bodies(posts, incoming, COIN).open(setup.f, 2 * setup.f + 1))?;
        let mut head = need(self.head.take())?;
        head.coin = coin;
        let (mut body, mut parts) = (Vec::new(), Vec::new());
        if !self.shares.is_empty() {
            let readers = &need(self.frame.as_ref())?.members;
            parts = open::spread(setup.n, setup.f, readers, &self.entries(setup, &head));
            body = packed(&self.missing_tags(setup, &head));
        }
        self.head = Some(head);
        let reply = self.post(identity, Step::Spread, self.context, &body, &parts);
        self.erase();
        self.seed = Source::spent();
        self.bound = Source::spent();
        reply
    }

    fn gather(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let head = need(self.head.as_ref())?;
        if !head.missing.is_empty() {
            let len = WIDTH * setup.plan.rows() * head.missing.len();
            self.shown = need(Points::of_bodies(posts, incoming, len).show(setup.f, &head.helpers))?;
        }
        let width = open::columns(setup.f, entries_len(setup, head));
        let mut body = Vec::new();
        if let Some(values) = Points::of_parts(posts, incoming, width).open(setup.f, 2 * setup.f + 1) {
            body = packed(&values);
        }
        let reply = self.post(identity, Step::Gather, self.context, &body, &[]);
        self.signer = None;
        reply
    }

    /// The entries of all helpers in one row: the offset of the file, and the shown tag less the file's tag.
    fn helped(&self, setup: &Setup, head: &Head, u: usize, leaf: &mut Vec<u16>) {
        for at in 0..self.files.len() {
            let (j, helper) = (at / head.helpers.len(), at % head.helpers.len());
            let from = WIDTH * (j * setup.plan.rows() + u - 1);
            let mut entry = self.shown[helper][from..from + WIDTH].to_vec();
            field::sub_assign(&mut entry, &tag_at(setup, &head.coin, &self.files[at], u));
            leaf.extend_from_slice(&self.files[at][setup.plan.pad_at(u)..setup.plan.pad_at(u + 1)]);
            leaf.extend_from_slice(&entry);
        }
    }

    /// The rows of the table, from the opened entries of the dealers.
    fn rows(&self, setup: &Setup, head: &Head, list: &[u16]) -> Option<Vec<Row>> {
        let (mut rows, mut at) = (Vec::new(), 0);
        for u in 1..setup.plan.rows() + 1 {
            let next = at + head.own_len(setup, u);
            let mut leaf = list[at..next].to_vec();
            self.helped(setup, head, u, &mut leaf);
            rows.push(Row::new(setup, head, u, leaf)?);
            at = next;
        }
        Some(rows)
    }

    fn show(
        &mut self,
        setup: &Setup,
        identity: &Identity,
        posts: &[Post],
        incoming: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let len = entries_len(setup, need(self.head.as_ref())?);
        let list = need(Points::of_bodies(posts, incoming, open::columns(setup.f, len)).list(setup.f, len))?;
        let head = need(self.head.take())?;
        let rows = need(self.rows(setup, &head, &list))?;
        let table = Table::new(head, core::mem::take(&mut self.capsules), rows);
        let root = table.root();
        self.table = Some(table);
        self.files = Vec::new();
        self.shown = Vec::new();
        self.post(identity, Step::Show, setup.sid, &root, &[])
    }

    fn erase(&mut self) {
        crate::deal::wipe(&mut self.shares);
        self.shares = Vec::new();
    }
}

impl Drop for Member {
    fn drop(&mut self) {
        self.erase();
    }
}

fn dealers_of(counted: &[Held]) -> Vec<u16> {
    let mut dealers = Vec::new();
    for k in 0..counted.len() {
        dealers.push(counted[k].dealer);
    }
    dealers
}

/// Takes the member's points out of the posts that hold some.
fn points_of(counted: &mut [Held]) -> Vec<Vec<u16>> {
    let mut points = Vec::new();
    for k in 0..counted.len() {
        if let Some(mut shares) = counted[k].shares.take() {
            points.push(core::mem::take(&mut *shares[0]));
        }
    }
    points
}

/// Whether a member made the post, and it has no parts.
fn plain(members: &[u16], post: &Post) -> bool {
    post.parts.is_empty() && place(members, post.sender).is_some()
}

/// The places of the first 2f + 1 posts of members that hold a well-formed file, and these files.
fn whole_files(
    setup: &Setup,
    members: &[u16],
    missing: usize,
    posts: &[Post],
    incoming: &[u8],
) -> (Vec<usize>, Vec<Vec<Vec<u16>>>) {
    let (mut chosen, mut files) = (Vec::new(), Vec::new());
    for i in 0..posts.len() {
        let body = posts[i].body;
        let plain = plain(members, &posts[i]);
        if files.len() < 2 * setup.f + 1 && plain {
            if let Some(file) = read_file(setup, missing, &incoming[body.from..body.to]) {
                chosen.push(i);
                files.push(file);
            }
        }
    }
    (chosen, files)
}

/// The senders of the chosen posts, and the digests that they signed.
fn makers(chosen: &[usize], posts: &[Post]) -> (Vec<u16>, Vec<u8>) {
    let (mut senders, mut ids) = (Vec::new(), Vec::new());
    for k in 0..chosen.len() {
        senders.push(posts[chosen[k]].sender);
        ids.extend_from_slice(&posts[chosen[k]].id);
    }
    (senders, ids)
}

/// The capsules in the chosen files, by missing party and then by helper.
fn capsules_of(setup: &Setup, missing: usize, chosen: &[usize], posts: &[Post], incoming: &[u8]) -> Vec<u8> {
    let each = CAPSULE + field::packed_len(setup.plan.pairs_len());
    let mut out = Vec::new();
    for at in 0..missing * chosen.len() {
        let from = posts[chosen[at % chosen.len()]].body.from + each * (at / chosen.len());
        out.extend_from_slice(&incoming[from..from + CAPSULE]);
    }
    out
}

/// The values of the files, by missing party and then by helper.
fn by_missing(mut files: Vec<Vec<Vec<u16>>>, missing: usize) -> Vec<Vec<u16>> {
    let helpers = files.len();
    let mut out = Vec::new();
    for at in 0..missing * helpers {
        out.push(core::mem::take(&mut files[at % helpers][at / helpers]));
    }
    out
}

/// The values of a file for each missing party, if it is well formed.
fn read_file(setup: &Setup, missing: usize, body: &[u8]) -> Option<Vec<Vec<u16>>> {
    let len = setup.plan.pairs_len();
    let each = CAPSULE + field::packed_len(len);
    if body.len() != each * missing {
        return None;
    }
    let mut out = Vec::new();
    for j in 0..missing {
        out.push(field::unpack(&body[each * j + CAPSULE..each * (j + 1)], len)?);
    }
    Some(out)
}

#[cfg(feature = "lab")]
impl Member {
    /// The guard's tests on a statement that the caller may have changed.
    pub(crate) fn again(&self, setup: &Setup, incoming: &[u8], reply: &[u8]) -> Result<(), Abort> {
        self.check_again(setup, incoming, reply)
    }
}
