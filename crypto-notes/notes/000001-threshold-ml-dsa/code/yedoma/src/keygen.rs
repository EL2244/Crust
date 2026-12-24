//! Key generation: one batch of all holders on the engine. A party stores nothing before its own pass.
use crate::Abort;
use crate::deal::Dealing;
use crate::deal::Late;
use crate::deal::Lines;
use crate::deal::Pool;
use crate::deal::Secret;
use crate::gates::Builder;
use crate::gates::Gates;
use crate::key::Group;
use crate::key::Share;
use crate::key::recorded;
use crate::layout::give_pieces;
use crate::layout::latest;
use crate::layout::number;
use crate::layout::opened;
use crate::layout::pieces;
use crate::layout::product;
use crate::lines;
use crate::profile::Code;
use crate::profile::KEY;
use crate::profile::LOW;
use crate::profile::Profile;
use crate::profile::panel;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fp;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Picks;
use seed_engine::program::Plan;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::roots;
use seed_engine::run::Run;
use zeroize::Zeroize;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;

/// The wires and public vectors of one slot.
pub struct Slot {
    /// The coefficients of the key that it gives.
    pub count: usize,
    /// The lines modulo q, one for five candidates, and the lines modulo p, one for each.
    pub lines: [Lines; 2],
    /// The residues a, their kept squares and their opened cubes.
    pub trits: (Wire, Wire, Public),
    /// W less the line, in pieces.
    pub opened: Vec<(Wire, Public)>,
    /// The kept lines modulo p.
    pub picks: Picks,
    /// The low six digits of kept lines, and the top four of all.
    pub digits: Vec<Public>,
    /// With two or more slots, the coefficients modulo q in this slot and in slot 0.
    pub long: Option<(Wire, Wire)>,
    /// The same modulo p, in this slot and then slot by slot.
    pub short: Option<(Wire, Vec<Wire>)>,
}

/// The names of all that a party reads or gives.
pub struct Layout {
    /// The code.
    pub code: Code,
    /// The dealers' numbers.
    pub dealing: Dealing,
    /// The slots.
    pub slots: Vec<Slot>,
    /// The round after which the tops of all digits stand.
    pub tops: usize,
    /// rho.
    pub rho: Public,
    /// A s_1 + s_2 and t, in pieces.
    pub t: Vec<(Wire, Public)>,
}

/// The lines modulo q for count coefficients. Fewer than count of their candidates are kept with chance under 2^-27.
fn groups_of_five(count: usize) -> usize {
    (count + count / 16 + 3 * count.isqrt() / 2 + 8).div_ceil(5)
}

/// Bit b of the five candidates of each line, candidate by candidate.
fn five(c: &mut Builder, bits: &[Wire], b: usize, count: usize) -> Wire {
    let mut parts = Vec::new();
    for i in 0..5 {
        parts.push((bits[4 * i + b], 0, count));
    }
    c.concat(&parts)
}

/// Step 3 in one slot. It gives the low digits and the tops.
fn folds(c: &mut Builder, d: &Dealing, code: &Code, long: &Lines, short: &Lines) -> (Vec<Wire>, Vec<Public>) {
    let words = d.words(c, long);
    let (bits, count, mut four) = (lines::key_bits(c, code, &words), long.count(), Vec::new());
    for b in 0..4 {
        four.push(five(c, &bits, b, count));
    }
    let words = d.words(c, short);
    let made = lines::digit(c, code, &words, &[(four, 15)]);
    (made.digits, made.top.to_vec())
}

/// The wire of slot t among those that keep_in gives in slot s.
fn by_slot(kept: &[Wire], s: usize) -> Vec<Wire> {
    let mut out = kept[1..s + 1].to_vec();
    out.push(kept[0]);
    out.extend_from_slice(&kept[s + 1..]);
    out
}

/// What step 1 makes in a slot.
struct First {
    count: usize,
    lines: [Lines; 2],
    trits: (Wire, Wire, Public),
    opened: Vec<(Wire, Public)>,
}

/// Step 1 in slot s.
fn first(c: &mut Builder, d: &mut Dealing, p: &Profile, s: usize) -> First {
    let (all, parts) = (c.preparers, if p.slots > 1 { 1 } else { p.n });
    let count = KEY * (s + 1) / p.slots - KEY * s / p.slots;
    let pool = Pool { lines: groups_of_five(count), slot: s, turn: None };
    let long = d.lines(c, s, true, &[pool], Late::First);
    let pool = Pool { lines: 5 * long.count(), slot: s, turn: None };
    let short = d.lines(c, s, false, &[pool], Late::No);
    c.turn_to(s);
    let a = c.program.source(Family::All, Ring::Residue, 2 * short.count() + roots::SPARES);
    let squares = c.program.keep(product(a, a), all, 0);
    let cubes = c.program.open(product(a, squares), all, 0);
    let size = c.narrow;
    let opened = pieces(c, parts, size, long.count(), 2);
    First { count, lines: [long, short], trits: (a, squares, cubes), opened }
}

/// Step 3. It gives the digits and tops of each slot, and the last round of all tops.
#[allow(clippy::type_complexity)]
fn all_folds(
    c: &mut Builder,
    d: &Dealing,
    code: &Code,
    all: &[First],
) -> (Vec<(Vec<Wire>, Vec<Public>)>, usize) {
    let (mut made, mut tops) = (Vec::new(), 0);
    for s in 0..all.len() {
        c.turn_to(s);
        let (digits, top) = folds(c, d, code, &all[s].lines[0], &all[s].lines[1]);
        let ready = latest(c, &top);
        if ready > tops {
            tops = ready;
        }
        made.push((digits, top));
    }
    (made, tops)
}

/// The low digits of the kept lines, opened after round tops.
fn low_digits(c: &mut Builder, digits: &[Wire], picks: Picks, tops: usize) -> Vec<Public> {
    let mut out = Vec::new();
    for i in 0..6 {
        let digit = c.program.pick(&[digits[i]], picks);
        out.push(c.open(digit, tops));
    }
    out
}

/// A given vector that is kept once more, with its mask also in these slots.
fn again(c: &mut Builder, ring: Ring, count: usize, ready: usize, slots: u32) -> (Wire, Vec<Wire>) {
    let here = c.program.given(ring, count, ready, 0);
    (here, c.program.keep_in(Form::linear(here), c.preparers, 0, slots))
}

/// Step 4 in slot s.
fn fourth(
    c: &mut Builder,
    p: &Profile,
    s: usize,
    first: First,
    made: &(Vec<Wire>, Vec<Public>),
    tops: usize,
) -> Slot {
    let (First { count, lines, trits, opened }, mut long, mut short) = (first, None, None);
    c.turn_to(s);
    let picks = c.program.picks(count, tops);
    let mut digits = low_digits(c, &made.0, picks, tops);
    digits.extend_from_slice(&made.1);
    if p.slots > 1 {
        let (here, kept) = again(c, Ring::Residue, count, tops, (s > 0) as u32);
        long = Some((here, kept[kept.len() - 1]));
        let (here, kept) = again(c, Ring::Short, count, tops + 1, ((1 << p.slots) - 1) ^ (1 << s));
        short = Some((here, by_slot(&kept, s)));
    }
    Slot { count, lines, trits, opened, picks, digits, long, short }
}

/// Whether the tops open after the late numbers, and all digits by the round after the tops.
fn steady(c: &Builder, slots: &[Slot], tops: usize) -> bool {
    let mut out = tops > 3;
    for s in 0..slots.len() {
        out &= latest(c, &slots[s].digits) <= tops + 1;
    }
    out
}

/// The calls of all steps.
fn calls(p: &Profile, terms: &Terms, code: Code) -> Result<(Plan, Layout), Abort> {
    let all: Set = (1 << p.n) - 1;
    let narrow = panel(all, 0, p.f + 1);
    let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow, folds: !p.flat };
    #[cfg(feature = "sealed")]
    let parties = p.guarded(parties, all);
    let (mut c, mut d, mut made) = (Builder::new(terms, parties), Dealing::new(code, all), Vec::new());
    #[cfg(feature = "sealed")]
    p.guard(&mut c, all);
    for s in 0..p.slots {
        made.push(first(&mut c, &mut d, p, s));
    }
    d.open(&mut c, false, 1);
    d.open(&mut c, true, 4);
    let ((folded, tops), mut slots) = (all_folds(&mut c, &d, &code, &made), Vec::new());
    for s in 0..p.slots {
        let next = made.remove(0);
        slots.push(fourth(&mut c, p, s, next, &folded[s], tops));
    }
    if !steady(&c, &slots, tops) {
        return Err(Abort::Order);
    }
    c.turn_to(0);
    let bits = c.program.source(Family::All, Ring::Bit, 256);
    let rho = c.program.open(Form::linear(bits), narrow, tops + 1);
    let t = pieces(&mut c, p.n, p.f + 1, LOW, tops + 2);
    Ok((c.program.finish()?, Layout { code, dealing: d, slots, tops, rho, t }))
}

/// The program. Order unless the profile is valid and fits the terms.
fn program(p: &Profile, terms: &Terms) -> Result<(Plan, Layout), Abort> {
    if !p.valid() || !p.fits(terms) {
        return Err(Abort::Order);
    }
    match Code::of(p.f, p.n) {
        Some(code) => calls(p, terms, code),
        None => Err(Abort::Order),
    }
}

/// The candidates from the trits.
fn joined(trits: &[u32], n: usize) -> Secret<u32> {
    let mut out = Secret::new(vec![0; n]);
    for i in 0..n {
        out[i] = ring::add(trits[i], ring::mul(3, trits[n + i]));
    }
    out
}

/// The forms of D: a constant less the line, plus the five candidates of the line.
fn spread(form: &mut [u32], constant: u32, all: &[u32]) {
    let count = form.len();
    for i in 0..count {
        form[i] = ring::sub(constant, form[i]);
    }
    for i in 0..all.len() {
        form[i % count] = ring::add(form[i % count], ring::mul(all[i], 1 << (4 * (i / count))));
    }
}

/// The first lanes whose top is not zero, up to the count of the slot.
fn kept_lanes(run: &Run, l: &Slot) -> Vec<u32> {
    let mut out = Vec::with_capacity(l.count);
    for lane in 0..l.lines[1].count() {
        if out.len() < l.count && number(run, &l.digits[6..], lane) != 0 {
            out.push(lane as u32);
        }
    }
    out
}

/// The entries at these lanes.
fn at_lanes(drawn: &[u32], kept: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(kept.len());
    for i in 0..kept.len() {
        out.push(drawn[kept[i] as usize]);
    }
    out
}

/// The points of s modulo p: the opened fold less the line and a constant.
fn short_points(run: &Run, l: &Slot, kept: &[u32], sums: &[u32], constant: u32) -> Vec<u32> {
    let mut out = Vec::with_capacity(l.count);
    for i in 0..l.count {
        let lane = kept[i] as usize;
        let fold = number(run, &l.digits[..6], i) + 64 * number(run, &l.digits[6..], lane);
        out.push(fp::sub(fp::sub(fp::reduce(fold), constant), sums[lane]));
    }
    out
}

/// Appends the points modulo p that each slot has moved to slot r.
fn moved_to(run: &Run, slots: &[Slot], r: usize, out: &mut Vec<u32>) {
    for s in 0..slots.len() {
        if let Some((_, moved)) = &slots[s].short {
            out.extend_from_slice(run.residues(moved[r]));
        }
    }
}

/// The salts, unless one has another length.
fn salts_of(messages: &[Vec<u8>]) -> Option<Vec<Digest>> {
    let (mut salts, mut good) = (vec![[0; 64]; messages.len()], true);
    for j in 0..messages.len() {
        good &= messages[j].len() == 64;
        if good {
            salts[j].copy_from_slice(&messages[j]);
        }
    }
    if good { Some(salts) } else { None }
}

/// What stands for kid in the salts and the request of a key generation.
fn stand_in(profile: &Profile, terms: &Terms) -> Digest {
    hash::digest("yedoma/profile", &[&profile.encode(), &terms.encode()])
}

fn seed_of(words: &[u64]) -> [u8; 32] {
    let mut out = [0; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

/// The group that a finished run gives.
fn group(profile: &Profile, terms: &Terms, last: &Digest, rho: &[u64], t: &[u32]) -> Option<Group> {
    let (kid, mut polys) = (seed_engine::name::key_name(last), [[0; 256]; 6]);
    for i in 0..6 {
        polys[i].copy_from_slice(&t[256 * i..256 * (i + 1)]);
    }
    Group::new(profile, &terms.holders, &kid, &seed_of(rho), &polys)
}

/// A holder's state in a key generation. Each error ends it for good.
pub struct Keygen {
    profile: Profile,
    terms: Terms,
    /// The digest of the own keys.
    setup: Secret<u8>,
    me: usize,
    layout: Layout,
    /// The salt and the plan, until the request comes.
    waiting: Option<(Salt, Plan)>,
    run: Option<Run>,
    /// The points modulo q of the candidates of each slot.
    drawn: Vec<Secret<u32>>,
    /// The kept lanes of each slot.
    kept: Vec<Vec<u32>>,
    /// The points of the key modulo q, and modulo p if there is one slot.
    long: Secret<u32>,
    short: Secret<u32>,
    #[cfg(feature = "lab")]
    without: u64,
}

impl Keygen {
    /// Starts on the caller's profile and a stored set-up, and gives the salt. From its own record the caller gives the
    /// public key of the dealer that it trusts, or none for a run, and the holders' ML-KEM keys. Order on keys of
    /// another origin or of other holders.
    pub fn new(
        profile: &Profile,
        (keys, dealer, kems): (&Keys, Option<&[u8]>, &[Vec<u8>]),
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            #[cfg(feature = "sealed")]
            if profile.sealed() {
                return Err(Abort::Order);
            }
            let good = recorded(keys, dealer, kems) & !keys.sealed() & keys.family().is_empty();
            if good { Keygen::begin(profile, keys, fresh) } else { Err(Abort::Order) }
        })
    }

    /// The same for a sealed profile on sealed keys, which count the draw. Order on plain ones.
    #[cfg(feature = "sealed")]
    pub fn sealed(
        profile: &Profile,
        (keys, dealer, kems): (&mut Keys, Option<&[u8]>, &[Vec<u8>]),
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            if !recorded(keys, dealer, kems) || !profile.sealed() || !keys.sealed() {
                return Err(Abort::Order);
            }
            let (mut party, kid) = (Keygen::begin(profile, keys, fresh)?.0, stand_in(profile, &keys.terms));
            let salt = Salt::sealed(keys, &kid, &kid, fresh)?;
            let out = salt.bytes().to_vec();
            if let Some((_, plan)) = party.waiting.take() {
                party.waiting = Some((salt, plan));
            }
            Ok((party, out))
        })
    }

    fn begin(profile: &Profile, keys: &Keys, fresh: &[u8; 64]) -> Result<(Keygen, Vec<u8>), Abort> {
        let (plan, layout) = program(profile, &keys.terms)?;
        let salt = Salt::draw(keys, &stand_in(profile, &keys.terms), fresh);
        let out = salt.bytes().to_vec();
        let party = Keygen {
            profile: *profile,
            terms: keys.terms,
            setup: Secret::new(keys.digest().to_vec()),
            me: keys.me,
            layout,
            waiting: Some((salt, plan)),
            run: None,
            drawn: Vec::new(),
            kept: Vec::new(),
            long: Secret::new(Vec::with_capacity(KEY)),
            short: Secret::new(Vec::with_capacity(KEY)),
            #[cfg(feature = "lab")]
            without: 0,
        };
        Ok((party, out))
    }

    /// Takes the request, and then each reply but the last, and gives the next message. Order on other keys than those
    /// of new.
    pub fn step(&mut self, keys: &Keys, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = self.next(keys, incoming);
            if out.is_err() {
                (self.run, self.drawn) = (None, Vec::new());
                self.long.zeroize();
                self.short.zeroize();
            }
            out
        })
    }

    fn next(&mut self, keys: &Keys, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let waiting = self.waiting.take();
        if !hash::same(&keys.digest()[..], &self.setup) {
            return Err(Abort::Order);
        }
        match waiting {
            Some((salt, plan)) => self.join(keys, salt, plan, incoming),
            None => self.round(keys, incoming),
        }
    }

    fn join(&mut self, keys: &Keys, salt: Salt, plan: Plan, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        let request = Request::decode(incoming)?;
        if !request.body.is_empty() {
            return Err(Abort::Order);
        }
        #[cfg(feature = "lab")]
        let (run, out) = Run::start_without(keys, salt, &request, &[], plan, self.without)?;
        #[cfg(not(feature = "lab"))]
        let (run, out) = Run::start(keys, salt, &request, &[], plan)?;
        self.run = Some(run);
        Ok(out)
    }

    fn round(&mut self, keys: &Keys, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut run = self.run.take().ok_or(Abort::Order)?;
        run.take(keys, reply)?;
        self.work(&mut run)?;
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }

    /// What the next round needs.
    fn work(&mut self, run: &mut Run) -> Result<(), Abort> {
        let (done, tops) = (run.done(), self.layout.tops);
        if done == 0 {
            self.layout.dealing.enter(run, self.me, false, &[]);
        } else if done == 2 {
            self.candidates(run)?;
        } else if done == 3 {
            self.absorb(run);
        } else if done == tops {
            self.pick(run)?;
        } else if done == tops + 1 {
            self.residues(run);
        } else if done == tops + 2 {
            self.side(run)?;
        }
        Ok(())
    }

    /// The candidates of slot s.
    fn candidates_in(&mut self, run: &mut Run, s: usize) -> Result<(), Abort> {
        let l = &self.layout.slots[s];
        let ((a, squares, cubes), n) = (l.trits, l.lines[1].count());
        let trits = roots::trits(run.residues(a), run.residues(squares), run.public_residues(cubes), 2 * n)?;
        let (all, mut form) = (joined(&trits, n), self.layout.dealing.mixed(run, &l.lines[0]));
        spread(&mut form, ring::sub(0x44444, lines::key_constant(&self.layout.code)), &all);
        give_pieces(run, &l.opened, &form);
        self.drawn.push(all);
        Ok(())
    }

    /// After the cubes: candidate i of n is trit i plus three times trit n + i, and line l holds the candidates
    /// l, n / 5 + l and so on.
    fn candidates(&mut self, run: &mut Run) -> Result<(), Abort> {
        let mut out = Ok(());
        for s in 0..self.layout.slots.len() {
            if !out.is_err() {
                out = self.candidates_in(run, s);
            }
        }
        out
    }

    /// The lines modulo q absorb what has opened.
    fn absorb(&self, run: &mut Run) {
        let mut numbers = self.layout.dealing.blank();
        for s in 0..self.layout.slots.len() {
            let l = &self.layout.slots[s];
            let shift = opened(run, &l.opened);
            self.layout.dealing.absorb(run, self.me, &l.lines[0], &shift, &mut numbers);
        }
        self.layout.dealing.enter(run, self.me, true, &numbers);
    }

    /// The kept candidates of slot s. False if they do not suffice.
    fn pick_in(&mut self, run: &mut Run, s: usize) -> bool {
        let l = &self.layout.slots[s];
        let kept = kept_lanes(run, l);
        if kept.len() < l.count {
            return false;
        }
        let mut points = at_lanes(&self.drawn[s], &kept);
        run.give_picks(l.picks, kept.clone());
        if let Some((here, _)) = l.long {
            run.give_residues(here, points);
        } else {
            self.long.extend_from_slice(&points);
            points.zeroize();
        }
        self.kept.push(kept);
        true
    }

    /// After the tops: the first candidates of each slot whose top is not zero. Test if they do not suffice.
    fn pick(&mut self, run: &mut Run) -> Result<(), Abort> {
        let mut good = true;
        for s in 0..self.layout.slots.len() {
            if good {
                good = self.pick_in(run, s);
            }
        }
        if !good {
            return Err(Abort::Test);
        }
        self.drawn.clear();
        Ok(())
    }

    /// The points modulo p of slot s.
    fn residues_in(&mut self, run: &mut Run, s: usize) {
        let (l, constant) = (&self.layout.slots[s], fp::add(lines::short_constant(&self.layout.code), 4));
        let sums = self.layout.dealing.mixed(run, &l.lines[1]);
        let mut points = short_points(run, l, &self.kept[s], &sums, constant);
        if let (Some((_, moved)), Some((here, _))) = (l.long, &l.short) {
            self.long.extend_from_slice(run.residues(moved));
            run.give_residues(*here, points);
        } else {
            self.short.extend_from_slice(&points);
            points.zeroize();
        }
    }

    /// After the low digits: s is the opened fold less the line and a constant, modulo p.
    fn residues(&mut self, run: &mut Run) {
        for s in 0..self.layout.slots.len() {
            self.residues_in(run, s);
        }
    }

    /// After rho: the points of A s_1 + s_2. Test if ExpandA runs out of bytes.
    fn side(&self, run: &mut Run) -> Result<(), Abort> {
        let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &seed_of(run.public_bits(self.layout.rho)));
        if !whole {
            return Err(Abort::Test);
        }
        let (mut s1, mut t, mut form) = ([[0; 256]; 5], [[0; 256]; 6], Secret::new(vec![0; LOW]));
        for i in 0..5 {
            s1[i].copy_from_slice(&self.long[256 * i..256 * (i + 1)]);
        }
        a.times(&s1, &mut t);
        for i in 0..LOW {
            form[i] = ring::add(t[i / 256][i % 256], self.long[KEY - LOW + i]);
        }
        s1.zeroize();
        t.zeroize();
        give_pieces(run, &self.layout.t, &form);
        Ok(())
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        match &self.run {
            Some(run) => run.waits_for_verdict(),
            None => false,
        }
    }

    /// Takes the reply to Verdict, and gives the share if this holder passes.
    pub fn finish(mut self, reply: &[u8]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let mut run = self.run.take().ok_or(Abort::Order)?;
            let (last, l) = (run.finish(reply)?, &self.layout);
            let t = opened(&run, &l.t);
            let group =
                group(&self.profile, &self.terms, &last, run.public_bits(l.rho), &t).ok_or(Abort::Test)?;
            let (me, long, setup) = (self.me, self.long.to_vec(), Box::new([0; 64]));
            let mut share = Share { group, me, long, short: Vec::new(), origin: Origin::Run, setup };
            for r in 0..l.slots.len() {
                let mut points = Vec::with_capacity(KEY);
                points.extend_from_slice(&self.short);
                moved_to(&run, &l.slots, r, &mut points);
                share.short.push(points);
            }
            share.bind(Origin::Run, &self.setup);
            Ok(share)
        })
    }
}

#[cfg(feature = "lab")]
impl Keygen {
    /// Leaves out rules of the engine.
    pub fn leave_out(&mut self, rules: u64) {
        self.without = rules;
    }

    /// step on a reply, with a cheater's move on its run before it sends.
    pub fn step_with(
        &mut self,
        keys: &Keys,
        reply: &[u8],
        hook: &mut dyn FnMut(&Layout, &mut Run),
    ) -> Result<Vec<u8>, Abort> {
        let mut run = self.run.take().ok_or(Abort::Order)?;
        run.take(keys, reply)?;
        self.work(&mut run)?;
        hook(&self.layout, &mut run);
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }
}

/// The coordinator's part. Messages come and go in the order of the holders.
pub struct Host {
    profile: Profile,
    terms: Terms,
    setup: Digest,
    #[cfg(feature = "lab")]
    layout: Layout,
    plan: Option<Plan>,
    relay: Option<Relay>,
}

impl Host {
    /// For a profile, and the terms and name of a set-up.
    pub fn new(profile: &Profile, terms: &Terms, setup: &Digest) -> Result<Host, Abort> {
        let (plan, _layout) = program(profile, terms)?;
        Ok(Host {
            profile: *profile,
            terms: *terms,
            setup: *setup,
            #[cfg(feature = "lab")]
            layout: _layout,
            plan: Some(plan),
            relay: None,
        })
    }

    /// Takes the salts and gives the request for each holder, and then takes messages and gives replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        if let Some(relay) = &mut self.relay {
            let out = relay.round(messages);
            if out.is_err() {
                self.relay = None;
            }
            return out;
        }
        let (plan, n) = (self.plan.take().ok_or(Abort::Order)?, self.terms.n);
        if messages.len() != n {
            return Err(Abort::Order);
        }
        let salts = salts_of(messages).ok_or(Abort::Malformed)?;
        let (kid, setup) = (stand_in(&self.profile, &self.terms), self.setup);
        let request = Request { kid, setup, preparers: (1 << n) - 1, outsiders: 0, body: Vec::new(), salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); n])
    }

    /// The plan and its layout, once the request is made.
    #[cfg(feature = "lab")]
    pub fn layout(&self) -> (&Plan, &Layout) {
        (self.relay.as_ref().expect("a request").plan(), &self.layout)
    }
}
