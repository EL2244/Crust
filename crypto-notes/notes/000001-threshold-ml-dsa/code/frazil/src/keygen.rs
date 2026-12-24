//! Key generation: one batch of all holders on the engine. A party stores nothing before its own pass.
#[cfg(feature = "parts")]
pub mod moved;
#[cfg(not(feature = "parts"))]
mod moved;
mod roots;
mod tree;

use crate::Abort;
use crate::key::CAPS;
use crate::key::Group;
use crate::key::Share;
use crate::profile::BOTH;
use crate::profile::GAMMA;
use crate::profile::PLACES;
use crate::profile::Profile;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use moved::Masks;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::keys::Keys;
use seed_engine::keys::Origin;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::name::Request;
use seed_engine::name::Salt;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::setup;
use tree::Tree;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of stack that a step overwrites when it ends, as a best effort.
const STACK: usize = 1 << 17;
/// The candidates for the top nine bits of a mask, and their bound.
const CANDIDATES: usize = 6;
const TOP: u64 = 460;
/// The bits: nine for each candidate, and forty for each of two masks.
const BITS: usize = 9 * CANDIDATES + 80;

/// The left factors, the right factors and the linear parts of a vector of products.
pub type Factors = [Wire; 3];

/// The names of all that a party reads or gives.
pub struct Layout {
    /// By piece, the residues a under the trits, their kept squares and their opened cubes.
    pub trits: Vec<(Wire, Wire, Public)>,
    /// The residues under the bits, and their opened squares.
    pub bits: (Wire, Public),
    /// By piece, the key plus its mask.
    pub moved: Vec<(Wire, Public)>,
    /// The weighted key, the key and zeros, with the kept Gamma.
    pub gamma: (Factors, Wire),
    /// Gamma with no first entry and one zero, with the kept Y_2.
    pub spread: ([Wire; 2], Wire),
    /// The kept levels of the comparisons of the candidates.
    pub picks: Vec<(Factors, Wire)>,
    /// Their last level, which opens.
    pub picked: (Factors, Public),
    /// D_1 and D_2.
    pub masked: (Wire, Public),
    /// The levels of the comparisons of the masks.
    pub tests: Vec<(Factors, Wire)>,
    /// b_1, b_2 and their product.
    pub verdict: ([Wire; 2], Public),
    /// rho.
    pub rho: Public,
    /// By piece, t.
    pub t: Vec<(Wire, Public)>,
}

fn given(c: &mut Program, counts: [usize; 3], ready: usize) -> Factors {
    let (a, b) = (c.given(Ring::Large, counts[0], ready, 0), c.given(Ring::Large, counts[1], ready, 0));
    [a, b, c.given(Ring::Large, counts[2], ready, 0)]
}

/// Values that open in N pieces, each from a panel of f + 1 in turn.
fn pieces(c: &mut Program, p: &Profile, ring: Ring, count: usize, ready: usize) -> Vec<(Wire, Public)> {
    let mut out = Vec::with_capacity(p.n);
    for k in 0..p.n {
        let form = c.given(ring, count * (k + 1) / p.n - count * k / p.n, ready, 0);
        out.push((form, c.open(Form::linear(form), p.arc(k, p.f + 1), 0)));
    }
    out
}

/// Kept levels of count comparisons, from width nodes down to last, from the round after ready on.
fn levels(
    c: &mut Program,
    p: &Profile,
    (first, last): (usize, usize),
    count: usize,
    ready: usize,
) -> Vec<(Factors, Wire)> {
    let (mut out, mut width, mut round) = (Vec::new(), first, ready);
    while width > last {
        let at = given(c, [count * tree::products(width); 3], round);
        #[cfg(not(feature = "sealed"))]
        out.push((at, c.keep(Form::product(at[0], at[1], Some(at[2])), p.arc(5 * round, 2 * p.f + 1), 0)));
        #[cfg(feature = "sealed")]
        out.push((at, c.keep(Form::product(at[0], at[1], Some(at[2])), level_panel(p, round), 0)));
        (width, round) = (width.div_ceil(2), round + 1);
    }
    out
}

/// The panel of a kept level, or all holders under a sealed profile.
#[cfg(feature = "sealed")]
fn level_panel(p: &Profile, round: usize) -> Set {
    crate::sealed::widened(p, p.arc(round * 5, 2 * p.f + 1), 0)
}

/// By piece, the residues under the trits with their squares and cubes.
fn cubes(c: &mut Program, p: &Profile) -> Vec<(Wire, Wire, Public)> {
    let mut out = Vec::with_capacity(p.n);
    for k in 0..p.n {
        let (count, panel) = (2 * BOTH * (k + 1) / p.n - 2 * BOTH * k / p.n, p.arc(k, 2 * p.f + 1));
        let a = c.source(Family::All, Ring::Large, count);
        let squares = c.keep(Form::product(a, a, None), panel, 0);
        out.push((a, squares, c.open(Form::product(a, squares, None), panel, 0)));
    }
    out
}

/// The kept star of x on s, plus a linear part.
fn star(c: &mut Program, (x, s, linear): (Wire, Wire, Wire), panel: Set) -> Wire {
    c.keep(Form { products: Vec::new(), linear: Some(linear), star: Some((x, s)) }, panel, 0)
}

/// The calls, in the order of the specification.
fn calls(c: &mut Program, p: &Profile, wide: Set, narrow: Set) -> Layout {
    let trits = cubes(c, p);
    let under = c.source(Family::All, Ring::Large, BITS);
    let bits = (under, c.open(Form::product(under, under, None), wide, 0));
    let moved = pieces(c, p, Ring::Large, BOTH, 2);
    let at = given(c, [BOTH, BOTH, GAMMA], 2);
    let gamma = (at, star(c, (at[0], at[1], at[2]), p.arc(2 * p.f + 1, 2 * p.f + 1)));
    let at = [c.given(Ring::Large, 256, 3, 0), c.given(Ring::Large, 1, 3, 0)];
    let spread = (at, star(c, (at[0], at[0], at[1]), wide));
    let (picks, at) = (levels(c, p, (9, 2), CANDIDATES, 1), given(c, [CANDIDATES; 3], 4));
    let picked = (at, c.open(Form::product(at[0], at[1], Some(at[2])), wide, 0));
    let sums = c.given(Ring::Large, 2, 5, 0);
    let (masked, tests) = ((sums, c.open(Form::linear(sums), narrow, 0)), levels(c, p, (49, 1), 4, 6));
    let at = [c.given(Ring::Large, 1, 12, 0), c.given(Ring::Large, 1, 12, 0)];
    let verdict = (at, c.open(Form::product(at[0], at[1], None), wide, 0));
    let drawn = c.source(Family::All, Ring::Bit, 256);
    let rho = c.open(Form::linear(drawn), narrow, 13);
    let t = pieces(c, p, Ring::Residue, PLACES[1], 14);
    Layout { trits, bits, moved, gamma, spread, picks, picked, masked, tests, verdict, rho, t }
}

/// The program. Order unless the profile is valid and fits the terms.
fn program(p: &Profile, terms: &Terms) -> Result<(Plan, Layout), Abort> {
    if !p.valid() || !p.fits(terms) {
        return Err(Abort::Order);
    }
    let (wide, narrow) = (p.arc(0, 2 * p.f + 1), p.arc(0, p.f + 1));
    #[cfg(feature = "sealed")]
    let (wide, narrow) = (crate::sealed::widened(p, wide, 0), crate::sealed::widened(p, narrow, 0));
    let parties = Parties { preparers: p.all(), outsiders: 0, wide, narrow, folds: p.folds() };
    let mut c = p.program(terms, parties);
    #[cfg(feature = "sealed")]
    if p.sealed() {
        c.guard(p.all(), false);
        c.pack(false);
    }
    let layout = calls(&mut c, p, wide, narrow);
    Ok((c.finish()?, layout))
}

/// What stands for kid in the salts and the request of a key generation.
fn stand_in(p: &Profile, terms: &Terms) -> Digest {
    hash::digest("frazil/profile", &[&p.encode(), &terms.encode()])
}

/// The digest of the stored keys, which each call tests. Two stores can share a name.
fn stored(keys: &Keys) -> Zeroizing<Vec<u8>> {
    ct::wiped!(1 << 13, {
        #[cfg(feature = "sealed")]
        if keys.sealed() {
            return Zeroizing::new(keys.digest().to_vec());
        }
        Zeroizing::new(hash::digest("frazil/stored", &[&keys.encode()]).to_vec())
    })
}

fn seed_of(words: &[u64]) -> [u8; 32] {
    let mut out = [0; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

/// The group that a finished run gives.
fn group(p: &Profile, names: [&Digest; 2], last: &Digest, rho: &[u64], t: &[u32]) -> Option<Group> {
    let (kid, mut polys) = (seed_engine::name::key_name(last), [[0; 256]; 6]);
    polys.as_flattened_mut().copy_from_slice(t);
    Group::new(p, [names[0], names[1], &kid], &seed_of(rho), &polys)
}

fn give(run: &mut Run, to: &Factors, tree: &Tree) {
    let forms = tree.forms();
    run.give_large(to[0], forms.left);
    run.give_large(to[1], forms.right);
    run.give_large(to[2], forms.linear);
}

/// Whether the digest of the holders is that of these ML-KEM keys, one for each holder.
fn listed(keys: &Keys, kems: &[Vec<u8>]) -> bool {
    if kems.len() != keys.terms.n {
        return false;
    }
    match setup::holders(kems) {
        Some(digest) => digest == keys.terms.holders,
        None => false,
    }
}

/// What a holder computes between the rounds.
struct Work {
    masks: Masks,
    /// The points of the bits, and then of the 49 bits of each mask.
    bits: Zeroizing<Vec<u64>>,
    tree: Tree,
}

/// A holder's state. Each error ends it for good.
pub struct Keygen {
    profile: Profile,
    layout: Layout,
    caps: [u64; 2],
    keys: Zeroizing<Vec<u8>>,
    /// The salt and the plan, until the request comes.
    waiting: Option<(Salt, Plan)>,
    run: Option<Run>,
    work: Option<Work>,
    #[cfg(feature = "lab")]
    without: u64,
}

impl Keygen {
    /// Gives the salt. Order unless the profile fits the keys, these come from a run, and their digest of the holders is
    /// setup::holders of kems, the authentic ML-KEM keys of the caller's record. So it refuses Setup::firm, off a collision.
    pub fn new(
        p: &Profile,
        keys: &Keys,
        kems: &[Vec<u8>],
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        if !listed(keys, kems) {
            return Err(Abort::Order);
        }
        Keygen::started(p, keys, fresh)
    }

    fn started(p: &Profile, keys: &Keys, fresh: &[u8; 64]) -> Result<(Keygen, Vec<u8>), Abort> {
        if p.firm {
            return Err(Abort::Order);
        }
        #[cfg(feature = "sealed")]
        if p.sealed() {
            return Err(Abort::Order);
        }
        let (plan, layout) = program(p, &keys.terms)?;
        if !p.fits_keys(keys) || keys.origin() != Origin::Run || keys.sealed() {
            return Err(Abort::Order);
        }
        let salt = Salt::draw(keys, &stand_in(p, &keys.terms), fresh);
        let out = salt.bytes().to_vec();
        let party = Keygen {
            profile: *p,
            layout,
            caps: CAPS,
            keys: stored(keys),
            waiting: Some((salt, plan)),
            run: None,
            work: None,
            #[cfg(feature = "lab")]
            without: 0,
        };
        Ok((party, out))
    }

    /// The same for a sealed profile on sealed keys, from bytes that need not be secret. The keys count the salt.
    #[cfg(feature = "sealed")]
    pub fn sealed(
        p: &Profile,
        keys: &mut Keys,
        kems: &[Vec<u8>],
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        if !listed(keys, kems) {
            return Err(Abort::Order);
        }
        if !p.sealed() || p.named() != 0 || !p.fits_keys(keys) || Origin::Run != keys.origin() {
            return Err(Abort::Order);
        }
        let ((plan, layout), name) = (program(p, &keys.terms)?, stand_in(p, &keys.terms));
        let salt = Salt::sealed(keys, &name, &name, fresh)?;
        let out = salt.bytes().to_vec();
        let party = Keygen {
            profile: *p,
            layout,
            caps: CAPS,
            keys: stored(keys),
            waiting: Some((salt, plan)),
            run: None,
            work: None,
            #[cfg(feature = "lab")]
            without: 0,
        };
        Ok((party, out))
    }

    public_under! {
        "inner",
        /// The same for the robust form, whose crate has tested the digest of the holders. Order on keys from a
        /// dealer.
        fn firm(keys: &Keys, fresh: &[u8; 64]) -> Result<(Keygen, Vec<u8>), Abort> {
            let Some(profile) = Profile::robust(keys.terms.f) else { return Err(Abort::Order) };
            let (plan, layout) = program(&profile, &keys.terms)?;
            if !profile.fits_keys(keys) || keys.origin() != Origin::Run || keys.sealed() {
                return Err(Abort::Order);
            }
            let salt = Salt::draw(keys, &stand_in(&profile, &keys.terms), fresh);
            let out = salt.bytes().to_vec();
            let party = Keygen {
                profile,
                layout,
                caps: CAPS,
                keys: stored(keys),
                waiting: Some((salt, plan)),
                run: None,
                work: None,
                #[cfg(feature = "lab")]
                without: 0,
            };
            Ok((party, out))
        }
    }

    /// As new under a name of the caller's in place of kid, which must hash profile and terms under a label of its own
    /// and be no kid of a key. The caller tests that the digest of the holders is setup::holders of its list, since this
    /// call takes a set-up of Setup::firm. Order on whitened streams, since such a caller draws its own pieces.
    #[cfg(feature = "parts")]
    pub fn named(
        p: &Profile,
        keys: &Keys,
        kid: &Digest,
        fresh: &[u8; 64],
    ) -> Result<(Keygen, Vec<u8>), Abort> {
        #[cfg(feature = "whitened")]
        if keys.terms.long == seed_engine::keys::Long::Whitened {
            return Err(Abort::Order);
        }
        let (mut party, salt) = (Keygen::started(p, keys, fresh)?.0, Salt::draw(keys, kid, fresh));
        let out = salt.bytes().to_vec();
        if let Some((_, plan)) = party.waiting.take() {
            party.waiting = Some((salt, plan));
        }
        Ok((party, out))
    }

    /// Takes the request, and then each reply but the last, and gives the next message. Order on other keys than those
    /// of new.
    pub fn step(&mut self, keys: &Keys, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let out = self.next(keys, message);
            if out.is_err() {
                (self.run, self.work) = (None, None);
            }
            out
        })
    }

    fn next(&mut self, keys: &Keys, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let waiting = self.waiting.take();
        if !hash::same(&stored(keys), &self.keys) {
            return Err(Abort::Order);
        }
        match waiting {
            Some((salt, plan)) => self.join(keys, salt, plan, message),
            None => self.round(keys, message),
        }
    }

    fn join(&mut self, keys: &Keys, salt: Salt, plan: Plan, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let request = Request::decode(message)?;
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
        let Some(mut run) = self.run.take() else { return Err(Abort::Order) };
        run.take(keys, reply)?;
        self.between(keys, &mut run)?;
        let out = run.send(keys)?;
        self.run = Some(run);
        Ok(out)
    }

    /// What the next round needs.
    fn between(&mut self, keys: &Keys, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 0 {
            let (masks, bits) = (moved::draw(&self.profile, keys, &run.rid()), Vec::with_capacity(BITS + 98));
            self.work = Some(Work { masks, bits: Zeroizing::new(bits), tree: Tree::new(9, CANDIDATES) });
        }
        let Some(mut w) = self.work.take() else { return Err(Abort::Order) };
        values(&self.profile, &self.layout, &self.caps, &mut w, run)?;
        level(&self.layout, &mut w.tree, run);
        self.work = Some(w);
        Ok(())
    }

    /// Whether the next reply is the last one.
    pub fn waits_for_verdict(&self) -> bool {
        if let Some(run) = &self.run { run.waits_for_verdict() } else { false }
    }

    /// Takes the reply to Verdict, and gives the share if this holder passes. Order on other keys than those of new. A
    /// sealed profile does not read the fresh bytes.
    pub fn finish(mut self, keys: &Keys, reply: &[u8], fresh: &[u8; 32]) -> Result<Share, Abort> {
        ct::wiped!(STACK, {
            let Some(mut run) = self.run.take() else { return Err(Abort::Order) };
            let Some(mut w) = self.work.take() else { return Err(Abort::Order) };
            if !hash::same(&stored(keys), &self.keys) {
                return Err(Abort::Order);
            }
            let (last, l) = (run.finish(reply)?, &self.layout);
            let (names, t) = ([&keys.terms.holders, &keys.name], opened_t(&l.t, &run));
            let Some(group) = group(&self.profile, names, &last, run.public_bits(l.rho), &t) else {
                return Err(Abort::Test);
            };
            let gamma = scaled(run.wide(l.gamma.1), self.profile.factor());
            let (mut lanes, ring) = (core::mem::take(&mut w.masks.long), core::mem::take(&mut w.masks.ring));
            let first = Zeroizing::new(lanes.remove(0));
            if self.profile.fixed() {
                lanes.push(first[..PLACES[0]].to_vec());
            }
            Ok(Share::new(group, keys, (lanes, ring, gamma), fresh))
        })
    }
}

/// The opened pieces of t, end to end.
fn opened_t(pieces: &[(Wire, Public)], run: &Run) -> Vec<u32> {
    let mut out = Vec::with_capacity(PLACES[1]);
    for k in 0..pieces.len() {
        out.extend_from_slice(run.public_residues(pieces[k].1));
    }
    out
}

/// g_0 Gamma.
fn scaled(gamma: &[u64], factor: u64) -> Vec<u64> {
    let mut out = gamma.to_vec();
    for i in 0..GAMMA {
        out[i] = large::mul(out[i], factor);
    }
    out
}

/// The values and tests after a round.
fn values(p: &Profile, l: &Layout, caps: &[u64; 2], w: &mut Work, run: &mut Run) -> Result<(), Abort> {
    match run.done() {
        1 => return candidates(l, w, run),
        2 => return parts(l, w, run),
        3 => spread(p, l, w, run),
        5 => return pick(l, w, run),
        6 => w.tree = comparisons(&w.bits, run.public_wide(l.masked.1), caps),
        12 => verdict(l, caps, run),
        13 => return passed(run.public_wide(l.verdict.1)),
        14 => return public_key(l, w, run),
        _ => {}
    }
    Ok(())
}

/// Takes the level that a round has kept, and gives the forms of the next one.
fn level(l: &Layout, tree: &mut Tree, run: &mut Run) {
    let done = run.done();
    match done {
        2..=4 => tree.take(run.wide(l.picks[done - 2].1)),
        7..=11 => tree.take(run.wide(l.tests[done - 7].1)),
        _ => {}
    }
    match done {
        1..=3 => give(run, &l.picks[done - 1].0, tree),
        4 => give(run, &l.picked.0, tree),
        6..=11 => give(run, &l.tests[done - 6].0, tree),
        _ => {}
    }
}

/// After the squares: the bits, and the comparisons of the candidates.
fn candidates(l: &Layout, w: &mut Work, run: &Run) -> Result<(), Abort> {
    roots::bits(run.wide(l.bits.0), run.public_wide(l.bits.1), &mut w.bits)?;
    for i in 0..CANDIDATES {
        w.tree.add(&w.bits[9 * i..], TOP);
    }
    Ok(())
}

/// All trits, piece by piece.
fn all_trits(l: &Layout, run: &Run, out: &mut Vec<u64>) -> Result<(), Abort> {
    let mut good = true;
    for k in 0..l.trits.len() {
        let (a, squares, cubes) = l.trits[k];
        good &= roots::trits(run.wide(a), run.wide(squares), run.public_wide(cubes), out).is_ok();
    }
    if good { Ok(()) } else { Err(Abort::Test) }
}

/// Coefficient i is three times trit i plus trit 2,816 + i. The weighted key has twelve times the second part.
fn coefficients(trits: &[u64]) -> (Vec<u64>, Vec<u64>) {
    let (mut s, mut weighted) = (vec![0; BOTH], vec![0; BOTH]);
    for i in 0..BOTH {
        s[i] = large::add(large::mul(3, trits[i]), trits[BOTH + i]);
        weighted[i] = large::mul(s[i], if i < PLACES[0] { 1 } else { 12 });
    }
    (s, weighted)
}

/// The first count sums modulo P.
fn covered(s: &[u64], masks: &[u64], count: usize) -> Vec<u64> {
    let mut out = vec![0; count];
    for i in 0..count {
        out[i] = large::add(s[i], masks[i]);
    }
    out
}

/// After the cubes: the key under its masks, and the factors of Gamma.
fn parts(l: &Layout, w: &mut Work, run: &mut Run) -> Result<(), Abort> {
    let (mut trits, mut at) = (Zeroizing::new(Vec::with_capacity(2 * BOTH)), 0);
    all_trits(l, run, &mut trits)?;
    let (s, weighted) = coefficients(&trits);
    for k in 0..l.moved.len() {
        let count = run.plan().count(l.moved[k].0);
        run.give_large(l.moved[k].0, covered(&s[at..], &w.masks.large[at..], count));
        at += count;
    }
    w.masks.large.zeroize();
    run.give_large(l.gamma.0[0], weighted);
    run.give_large(l.gamma.0[1], s);
    run.give_large(l.gamma.0[2], vec![0; GAMMA]);
    Ok(())
}

/// After Gamma: the factors of Y_2, and the forms of the key from the opened sums.
fn spread(p: &Profile, l: &Layout, w: &mut Work, run: &mut Run) {
    let (mut rest, mut opened) = (vec![0; 256], Vec::with_capacity(BOTH));
    rest[1..GAMMA].copy_from_slice(&run.wide(l.gamma.1)[1..]);
    run.give_large(l.spread.0[0], rest);
    run.give_large(l.spread.0[1], vec![0]);
    for k in 0..l.moved.len() {
        opened.extend_from_slice(run.public_wide(l.moved[k].1));
    }
    w.masks.take_from(p, &opened);
}

/// The comparisons of R_i with D_i + 1 and with D_i - y_i.
fn comparisons(bits: &[u64], d: &[u64], caps: &[u64; 2]) -> Tree {
    let mut tree = Tree::new(49, 4);
    for i in 0..2 {
        tree.add(&bits[BITS + 49 * i..], d[i] + 1);
        tree.add(&bits[BITS + 49 * i..], large::sub(d[i], caps[i]));
    }
    tree
}

/// After the comparisons: b_1 and b_2.
fn verdict(l: &Layout, caps: &[u64; 2], run: &mut Run) {
    for i in 0..2 {
        let (d, roots) = (run.public_wide(l.masked.1)[i], run.wide(l.tests[5].1));
        let b = large::add(large::sub(roots[2 * i], roots[2 * i + 1]), (d < caps[i]) as u64);
        run.give_large(l.verdict.0[i], vec![b]);
    }
}

/// Test unless the product is 1.
fn passed(product: &[u64]) -> Result<(), Abort> {
    if product.len() == 1 && product[0] == 1 { Ok(()) } else { Err(Abort::Test) }
}

/// Appends the 49 bits of mask number taken, topped by candidate i, and gives sum plus the mask.
fn mask(bits: &mut Vec<u64>, i: usize, taken: usize, mut sum: u64) -> u64 {
    for b in 0..49 {
        let at = if b < 40 { 9 * CANDIDATES + 40 * taken + b } else { 9 * i + b - 40 };
        let bit = bits[at];
        bits.push(bit);
        sum = large::add(sum, large::mul(bit, 1 << b));
    }
    sum
}

/// The first two candidates under the bound top the masks. It gives their count, or 3 on a reply above 1.
fn masks(under: &[u64], bits: &mut Vec<u64>, sums: &mut [u64]) -> usize {
    let mut taken = 0;
    for i in 0..CANDIDATES {
        if under[i] == 1 && taken < 2 {
            sums[taken] = mask(bits, i, taken, sums[taken]);
            taken += 1;
        } else if under[i] > 1 {
            taken = 3;
        }
    }
    taken
}

/// After the candidates: D_1 and D_2. Test if fewer than two lie under the bound, or on a reply above 1.
fn pick(l: &Layout, w: &mut Work, run: &mut Run) -> Result<(), Abort> {
    let mut sums = vec![run.wide(l.gamma.1)[0], run.wide(l.spread.1)[0]];
    let taken = masks(run.public_wide(l.picked.1), &mut w.bits, &mut sums);
    run.give_large(l.masked.0, sums);
    if taken == 2 { Ok(()) } else { Err(Abort::Test) }
}

/// The first count sums modulo q.
fn added(a: &[u32], b: &[u32], count: usize) -> Vec<u32> {
    let mut out = vec![0; count];
    for i in 0..count {
        out[i] = ring::add(a[i], b[i]);
    }
    out
}

/// After rho: the points of A s_1 + s_2. Test if ExpandA runs out of bytes.
fn public_key(l: &Layout, w: &Work, run: &mut Run) -> Result<(), Abort> {
    let (a, whole) = mldsa::sample::try_expand_a(MlDsa65, &seed_of(run.public_bits(l.rho)));
    if !whole {
        return Err(Abort::Test);
    }
    let (mut s1, mut t, key, mut at) = ([[0; 256]; 5], [[0; 256]; 6], &w.masks.long[0], 0);
    s1.as_flattened_mut().copy_from_slice(&key[..PLACES[0]]);
    a.times(&s1, &mut t);
    for k in 0..l.t.len() {
        let count = run.plan().count(l.t[k].0);
        run.give_residues(l.t[k].0, added(&t.as_flattened()[at..], &key[PLACES[0] + at..], count));
        at += count;
    }
    s1.zeroize();
    t.zeroize();
    Ok(())
}

#[cfg(feature = "lab")]
impl Keygen {
    /// Leaves out rules of the engine, and tests the key against other caps.
    pub fn leave_out(&mut self, rules: u64, caps: [u64; 2]) {
        (self.without, self.caps) = (rules, caps);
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
        self.between(keys, &mut run)?;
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
    layout: Layout,
    plan: Option<Plan>,
    relay: Option<Relay>,
}

/// The pieces of t that the coordinator has seen.
fn relayed_t(pieces: &[(Wire, Public)], relay: &Relay) -> Vec<u32> {
    let mut out = Vec::with_capacity(PLACES[1]);
    for k in 0..pieces.len() {
        out.extend_from_slice(relay.public_residues(pieces[k].1));
    }
    out
}

/// The salts, unless one has another length.
pub(crate) fn salts(messages: &[Vec<u8>]) -> Result<Vec<Digest>, Abort> {
    let (mut out, mut good) = (vec![[0; 64]; messages.len()], true);
    for j in 0..messages.len() {
        if messages[j].len() == 64 {
            out[j].copy_from_slice(&messages[j]);
        } else {
            good = false;
        }
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

impl Host {
    /// For a profile, and the terms and name of a set-up.
    pub fn new(p: &Profile, terms: &Terms, setup: &Digest) -> Result<Host, Abort> {
        let (plan, layout) = program(p, terms)?;
        Ok(Host { profile: *p, terms: *terms, setup: *setup, layout, plan: Some(plan), relay: None })
    }

    /// Takes the salts and gives the request for each holder, and then takes messages and gives replies.
    pub fn round(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(mut relay) = self.relay.take() else { return self.request(messages) };
        let out = relay.round(messages)?;
        self.relay = Some(relay);
        Ok(out)
    }

    fn request(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(plan) = self.plan.take() else { return Err(Abort::Order) };
        if messages.len() != self.terms.n {
            return Err(Abort::Order);
        }
        let salts = salts(messages)?;
        let (kid, setup, preparers) = (stand_in(&self.profile, &self.terms), self.setup, self.profile.all());
        let request = Request { kid, setup, preparers, outsiders: 0, body: Vec::new(), salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); self.terms.n])
    }

    /// The request for Keygen::named, in place of the first round.
    #[cfg(feature = "parts")]
    pub fn named(&mut self, kid: &Digest, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
        let Some(plan) = self.plan.take() else { return Err(Abort::Order) };
        if messages.len() != self.terms.n {
            return Err(Abort::Order);
        }
        let (setup, preparers, salts) = (self.setup, self.profile.all(), salts(messages)?);
        let request = Request { kid: *kid, setup, preparers, outsiders: 0, body: Vec::new(), salts };
        self.relay = Some(Relay::new(plan, &request.name(&[])));
        Ok(vec![request.encode(); self.terms.n])
    }

    /// After the replies to Verdict, the group as the coordinator saw it. Only a holder's share vouches for a key.
    pub fn group(&self) -> Option<Group> {
        let Some(relay) = &self.relay else { return None };
        if !relay.ended() {
            return None;
        }
        let (names, t) = ([&self.terms.holders, &self.setup], relayed_t(&self.layout.t, relay));
        group(&self.profile, names, &relay.digest(), relay.public_bits(self.layout.rho), &t)
    }

    /// The relay, once the request is made.
    #[cfg(feature = "lab")]
    pub fn relay(&mut self) -> &mut Relay {
        self.relay.as_mut().expect("a request")
    }

    /// The plan and its layout, once the request is made.
    #[cfg(feature = "lab")]
    pub fn layout(&self) -> (&Plan, &Layout) {
        (self.relay.as_ref().expect("a request").plan(), &self.layout)
    }
}
