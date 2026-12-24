//! Key generation at the parties and the coordinator, as in section 6 of specs/moulin-majority.md.
//!
//! The dealers' program makes the key s from 5,632 trits, with coefficients uniform on -4 to 4 as in FIPS 204.
//! It also makes the Gram values Γ and the quotient mask qm, and ties them all to output masks, so
//! that each party holds its shares of them. Six mask candidates give the numbers that hide Γ'_0 and the sum
//! of the squares of Γ'_1 to Γ'_127 when these are compared with their caps. After the commit point s1 moves
//! to F_q. The last lists then open the late seed, t tilde = A s1 + s2 + q qm, the two bits of the key test
//! and the rows of the tie test.
use core::hint::black_box;
use core::ops::Range;

use crate::circuit::{Comparisons, Signs, check_bits, key_of, pairs};
use crate::coordinator::{Finished, Relay};
use crate::dealt::{Points, Sizes};
use crate::dist::CANDIDATE_BITS;
use crate::engine::gauss::wide;
use crate::engine::widths::WIDE_MASK;
use crate::engine::{DrawKey, check};
use crate::field::{Fp, Fq, P, Q, Scalar};
use crate::fips::{LEN_K, LEN_L, Matrix, PublicKey, inverse_ntt};
use crate::hash::{Digest, FOR_WIDE};
use crate::key_share::{Committee, KeyShare};
use crate::link::{Line, Link, PAIR_KEY, Received, same};
use crate::moved::{self, CHECKS, Moved, OMEGA, WIDE, Weights};
use crate::ntt;
use crate::open::{self, Opener, Symbols};
use crate::params::{self, KEY_TRITS, PART_1, Params};
use crate::prep::{self, Running};
use crate::program::{By, Dealt, Mapping, Masked, Program, Wire, Wires};
use crate::quorum::{Quorum, Side};
use crate::rounds::{self, CIPHERTEXT};
use crate::secret::Secret;
use crate::shamir::Fit;
use crate::task::Task;
use crate::wire::{Field, Name, Route, Vector, write_values};
use crate::{End, Test, check, guard};

pub mod kem_exchange;

pub use kem_exchange::{exchange_keys, host};

const S: usize = LEN_L + LEN_K;
const GRAM: usize = 128;
/// Each number of the quotient mask qm has 20 bits, and the key test has six mask candidates.
const QM_BITS: usize = 20;
const CANDIDATES: usize = 6;

/// Entries of the ledger of a key generation or resharing. `CHECKED` is the check, `COINS` the fit of the
/// opened coin, `LISTS` the fit of the last lists, `RANGE` the key test and the range of t tilde, and `TIES`
/// the test that ties the values in both fields or on both committees.
pub const CHECKED: u32 = 0;
pub const COINS: u32 = 1;
pub const LISTS: u32 = 2;
pub const RANGE: u32 = 3;
pub const TIES: u32 = 4;

/// The fields of round 1: the nonces, and an ML-KEM ciphertext sent directly to each party.
fn first() -> Vec<Field> {
    vec![rounds::nonces(), Field::new(Route::Direct, [Vector::bytes(CIPHERTEXT)])]
}

/// Runs key generation at a party on the run's link, and returns the bytes of the report.
pub async fn generate_on(link: &mut Link, task: &Task, committee: Committee) -> Result<Vec<u8>, End> {
    let (made, wide) = keyed_early(link, task, &committee).await?;
    keyed_late(link, made, wide, committee).await
}

/// Key generation at a party up to the commit point: pairwise keys, the deal, the program and the check. It
/// returns the party's shares of the output values and its wide values.
async fn keyed_early(
    link: &mut Link,
    task: &Task,
    committee: &Committee,
) -> Result<(Made, Secret<Vec<i128>>), End> {
    let params = params::named(committee.params()).ok_or(End::NoRun)?;
    let keys = Secret::new(vec![0; PAIR_KEY * link.quorum.len()]);
    exchange_keys(link, task, ([committee; 2], &committee.hash()), first(), keys).await?;
    degree_holds((committee, &task.committee), link.quorum.f);
    let (points, mut program, _) = prep::deal(link, &Sizes::KEY, Vec::new(), Vec::new()).await?;
    let made = run_on(link, &mut program, &params).await?.keep(&points, &program);
    let checked = check::run(link, program, points).await;
    link.note(CHECKED, checked)?;
    let wide = commit_wide(link).await?;
    Ok((made, wide))
}

/// Passes the commit point, and only then draws the wide values that mask the conversion of s1 to F_q, under
/// a fresh key that serves them alone.
async fn commit_wide(link: &mut Link) -> Result<Secret<Vec<i128>>, End> {
    link.commit().await?;
    let fresh = link.line.fresh(FOR_WIDE)?;
    let draws = link.line.filled(DrawKey::fresh(fresh))?;
    let wide = clearing!(wide(&draws, "wide", 0, *black_box(&WIDE_MASK), WIDE));
    drop(draws);
    Ok(wide)
}

/// The conversion of s1 to F_q on the wide values, the opening of the public key, and then the stored share,
/// its echo and the report.
async fn keyed_late(
    link: &mut Link,
    made: Made,
    wide: Secret<Vec<i128>>,
    committee: Committee,
) -> Result<Vec<u8>, End> {
    let entry = moved::hidden(link, &made.tied[..LEN_L], &made.mb, &made.mq, wide);
    let (key, moved) = open_key(link, entry, Some(&made)).await?;
    keyed_store(link, made, key, moved, committee).await
}

/// Writes the stored share once every ledger entry has passed. The share is on disk before the echo stored
/// leaves, and the report waits for the tags of all other parties.
async fn keyed_store(
    link: &mut Link,
    made: Made,
    key: PublicKey,
    moved: Moved,
    committee: Committee,
) -> Result<Vec<u8>, End> {
    let share = clearing!(joined(&made.tied[..S], &made.gm));
    let (name, party, share_q, keys) = (link.digest, link.party(), moved.share(&made.mq), link.keys.clone());
    drop(made);
    let key_share = KeyShare { name, committee, party, key, origin: Vec::new(), share, share_q, keys };
    link.owes(&[CHECKED, COINS, LISTS, RANGE, TIES])?;
    store(&mut link.line, &key_share)?;
    link.exchange(rounds::empty(Name::Stored), vec![Vec::new()]).await?;
    Ok(key_share.reported())
}

/// A secret copy of `first` followed by `then`.
fn joined<F: Scalar>(first: &[F], then: &[F]) -> Secret<Vec<F>> {
    let mut joined = Secret::new(Vec::with_capacity(first.len() + then.len()));
    joined.extend_from_slice(first);
    joined.extend_from_slice(then);
    joined
}

/// Requires that the committee is the one the task names and that the degree of the sharing is the
/// committee's f, since a lower degree would let fewer parties recover the key.
pub fn degree_holds((committee, named): (&Committee, &Digest), degree: usize) {
    let hash = anew!(committee.hash());
    guard::hold(hash == *named && committee.f() == degree);
}

/// The coordinator's side of key generation. It returns the name of the stored share.
pub async fn carry(relay: &mut Relay, task: Task, committee: Committee) -> Result<Finished, End> {
    let params = params::named(committee.params()).ok_or(End::NoRun)?;
    relay.open(&task, first()).await?;
    let (_, mut program, _) = prep::deal(relay, &Sizes::KEY, Vec::new(), Vec::new()).await?;
    run_on(relay, &mut program, &params).await?;
    check::follow(relay, program).await?;
    relay.commit().await?;
    open_key(relay, Vec::new(), None).await?;
    let name = relay.digest;
    relay.exchange(rounds::empty(Name::Stored)).await?;
    Ok(Finished::Key(name))
}

/// What the program opens less the output masks: s with qm, the 128 slots of Γ, and the two bits of the key
/// test.
pub struct Outputs {
    tied: Masked,
    half: Masked,
    bits: Masked,
}

/// A party's shares of the values that it keeps past the commit point: s with qm, the 128 coefficients of Γ,
/// the two bits of the key test, the blinds of the tie test, the late seed, and the mask of s1 modulo q
/// followed by its blinds.
pub struct Made {
    tied: Secret<Vec<Fp>>,
    gm: Secret<Vec<Fp>>,
    bits: Secret<Vec<Fp>>,
    mb: Secret<Vec<Fp>>,
    omega: Secret<Vec<Fp>>,
    mq: Secret<Vec<Fq>>,
}

impl Outputs {
    /// Adds to each output mask the value opened under it. Γ comes back from its 128 opened slots, mirrored
    /// to 256, by an inverse NTT.
    pub fn keep(self, points: &Points, program: &Program) -> Made {
        clearing!(self.kept(points, program))
    }

    fn kept(self, points: &Points, program: &Program) -> Made {
        let tied = points.unmasked(program, &self.tied);
        let half = points.unmasked(program, &self.half);
        let bits = points.unmasked(program, &self.bits);
        let count = half.len();
        let mut gm: Secret<Vec<Fp>> = Secret::new(Vec::with_capacity(2 * count));
        gm.extend_from_slice(&half);
        for i in 0..count {
            gm.push(half[count - 1 - i]);
        }
        ntt::inverse(&mut gm);
        Made {
            tied,
            gm: copied(&gm[..GRAM]),
            bits,
            mb: copied(&points.kept[..CHECKS]),
            omega: copied(&points.kept[CHECKS..][..OMEGA]),
            mq: copied(&points.kept_q[..WIDE]),
        }
    }
}

/// A secret copy of these values.
fn copied<F: Scalar>(values: &[F]) -> Secret<Vec<F>> {
    let mut copy = Secret::new(Vec::with_capacity(values.len()));
    copy.extend_from_slice(values);
    copy
}

/// Numbers of `width` bits each, low bit first, as one wire per number.
fn numbers(program: &mut Program, bits: Wires, width: usize) -> Wires {
    let mut columns = Vec::with_capacity(width);
    for j in 0..width {
        columns.push((bits.slice(j..bits.len()).every(width), By::number(Fp::from_i64(1 << j))));
    }
    program.lanes(&columns)
}

/// The bits of each mask candidate of the key test.
fn candidates(rest: Wires) -> Vec<Wires> {
    let mut candidates = Vec::with_capacity(CANDIDATES);
    for c in 0..CANDIDATES {
        candidates.push(rest.slice(CANDIDATE_BITS * c..CANDIDATE_BITS * (c + 1)));
    }
    candidates
}

/// The square of the scale g of each coefficient of s.
fn squares(params: &Params) -> Vec<Fp> {
    let mut squares = Vec::with_capacity(S);
    for i in 0..S {
        squares.push(Fp::from_i64(params.scale(i / 256).pow(2)));
    }
    squares
}

/// Slot k of each polynomial for k below `GRAM`, or slot 255 - k if `mirrored`, with the polynomials grouped
/// within each k.
fn by_slot(program: &mut Program, wires: Wires, mirrored: bool) -> Wires {
    let mut all = Vec::with_capacity(GRAM * (S / 256));
    for k in 0..GRAM {
        let slot = if mirrored { 255 - k } else { k };
        for b in 0..S / 256 {
            all.push(program.at(wires, 256 * b + slot));
        }
    }
    program.list(&all)
}

/// Round 6's slots of Γ. Slots k and 255 - k of s_b s_b* are equal, so 128 inner products under output masks
/// give them all.
fn gram(program: &mut Program, s: Wires, params: &Params) -> Masked {
    let slots = program.map(s, Mapping::Slots);
    let squares = program.keep(&squares(params));
    let scaled = program.lanes(&[(slots, By::kept(Fp::ONE, squares))]);
    let xs = by_slot(program, scaled, false);
    let ys = by_slot(program, slots, true);
    program.masked(Dealt::Kept, GRAM, [xs, ys], None)
}

/// The first two good candidates, whose bit r < P round 10 opens as 1. With fewer than two the run ends.
fn two_good(good: &[Fp]) -> Result<[usize; 2], End> {
    let (mut found, mut count) = ([0; 2], 0);
    for c in 0..CANDIDATES {
        if count < 2 && good[c] == Fp::ONE {
            found[count] = c;
            count += 1;
        }
    }
    if count == 2 { Ok(found) } else { Err(End::FewCandidates) }
}

/// Whether each opened value is 0 or 1.
fn all_bits(values: &[Fp]) -> bool {
    let mut bits = true;
    for i in 0..values.len() {
        bits = bits && (values[i] == Fp::ZERO || values[i] == Fp::ONE);
    }
    bits
}

/// Round 16's bits x <= cap for both opened values o, from the two segments of each of the four comparisons,
/// under output masks.
fn capped(program: &mut Program, tests: &Comparisons, o: &[Fp], params: &Params) -> Masked {
    let (mut xs, mut ys, mut rest) = (Vec::new(), Vec::new(), Vec::<Wire>::new());
    for i in 0..o.len() {
        let (low, high) = (tests.segments(2 * i), tests.segments(2 * i + 1));
        let ((lt, eq), (last, _)) = (low[0], low[1]);
        let ((lt2, eq2), (last2, _)) = (high[0], high[1]);
        let under = Fp::from_i64((o[i].value() < params.caps[i]) as i64);
        xs.push(eq);
        xs.push(program.sum(&[-eq2]));
        ys.push(last);
        ys.push(last2);
        rest.push(program.sum(&[lt.into(), -lt2, program.one() * under]));
    }
    let xs = program.list(&xs);
    let ys = program.list(&ys);
    let rest = program.list(&rest);
    program.masked(Dealt::Kept, 2, [xs, ys], Some(rest))
}

/// The dealt program in rounds 3 to 16, with the test of the mask candidates. Rounds 4 to 7, 10, 11 and 16
/// are formed by functions of their own. The loop in levels forms the rounds that only advance the
/// comparisons. This function opens the rounds in turn.
pub async fn run_on<R: Running>(
    role: &mut R,
    program: &mut Program,
    params: &Params,
) -> Result<Outputs, End> {
    // The blinds of the tie test and the late seed are the first output values, and the program does not read
    // them.
    program.take(Dealt::Kept, CHECKS + OMEGA);
    prep::reveal_beside(role, program, rounds::empty(Name::Dealt), vec![Vec::new()]).await?;
    program.test_squares()?;
    let fourth = round4(program);
    afresh();
    prep::reveal(role, program).await?;
    // Rounds 5 to 9 each take one level of the comparisons with P, after the values of the key.
    let (cubes, mut bounds) = round5(program, &fourth);
    afresh();
    prep::reveal(role, program).await?;
    let cubes = program.revealed(cubes).to_vec();
    check_bits(none_zero(&cubes))?;
    let (tied, half) = round6(program, &fourth, &cubes, params, &mut bounds);
    afresh();
    prep::reveal(role, program).await?;
    let (primed, sum_of_squares) = round7(program, &half, params);
    afresh();
    levels(role, program, &mut bounds, 0, true).await?;
    // A candidate is good if round 10 opens its bit r < P as 1, and the run ends with fewer than two good
    // ones.
    let revealed = results(program, &bounds);
    prep::reveal(role, program).await?;
    let good = program.revealed(revealed).to_vec();
    check_bits(all_bits(&good))?;
    let good = two_good(&good)?;
    let revealed = round11(program, primed, sum_of_squares, &fourth.candidates, good);
    prep::reveal(role, program).await?;
    let o = program.revealed(revealed).to_vec();
    // Rounds 12 to 15 take the four comparisons down to two segments each, and round 16 joins these into the
    // bits x <= cap, so that no result of a single comparison needs a mask.
    let mut tests = pushes(program, &fourth, good, &o, params);
    levels(role, program, &mut tests, 1, false).await?;
    let bits = capped(program, &tests, &o, params);
    afresh();
    prep::reveal(role, program).await?;
    Ok(Outputs { tied, half, bits })
}

/// What round 4's program leaves for the later rounds.
struct Fourth {
    sources: Wires,
    squares: Wires,
    qm_bits: Wires,
    candidates: Vec<Wires>,
    paired: Vec<Wires>,
}

/// Round 4: the squares of the sources of the key's trits, which are output values, and each candidate's pairs
/// of bits for the comparisons.
fn round4(program: &mut Program) -> Fourth {
    let sources = program.take(Dealt::Kept, KEY_TRITS);
    let bits = Signs::new(program, Wires::dealt(0..Sizes::KEY.signs)).bits(program);
    let (qm_bits, rest) = (bits.slice(0..QM_BITS * LEN_K), bits.slice(QM_BITS * LEN_K..bits.len()));
    let candidates = candidates(rest);
    let squares = program.times(sources, sources);
    let mut paired = Vec::with_capacity(CANDIDATES);
    for c in 0..CANDIDATES {
        paired.push(pairs(program, candidates[c]));
    }
    Fourth { sources, squares, qm_bits, candidates, paired }
}

/// Round 5: the cubes of the sources, with no mask, and the first level of each candidate's comparison with P.
/// It returns the places of the cubes and the comparisons.
fn round5(program: &mut Program, fourth: &Fourth) -> (Range<usize>, Comparisons) {
    let cubes = program.reveal_products([fourth.sources, fourth.squares], None, KEY_TRITS);
    let mut bounds = Comparisons::default();
    for c in 0..CANDIDATES {
        bounds.push(program, fourth.candidates[c], fourth.paired[c], P);
    }
    bounds.level(program);
    (cubes, bounds)
}

/// Whether no value is 0.
fn none_zero(values: &[Fp]) -> bool {
    let mut none = true;
    for i in 0..values.len() {
        none = none && values[i] != Fp::ZERO;
    }
    none
}

/// Round 6: s and qm tied to output masks, the slots of Γ, and the second level of the comparisons.
fn round6(
    program: &mut Program,
    fourth: &Fourth,
    cubes: &[Fp],
    params: &Params,
    bounds: &mut Comparisons,
) -> (Masked, Masked) {
    let s = key_of(program, fourth.sources, fourth.squares, cubes);
    let qm = numbers(program, fourth.qm_bits, QM_BITS);
    let tied = program.concat(&[s, qm]);
    let tied = program.tie(tied);
    let half = gram(program, s, params);
    bounds.level(program);
    (tied, half)
}

/// Round 7: the sum of the squares of Γ'_1 to Γ'_127. It returns Γ' and this sum.
fn round7(program: &mut Program, half: &Masked, params: &Params) -> (Wires, Wires) {
    let mut both = Vec::with_capacity(256);
    for k in 0..256 {
        both.push(program.at(half.values, k.min(255 - k)));
    }
    let both = program.list(&both);
    let gm = program.map(both, Mapping::Coefficients).slice(0..GRAM);
    let primed = program.lanes(&[(gm, By::number(Fp::from_i64(params.scales[0].pow(2)).inv()))]);
    let tail = primed.slice(1..GRAM);
    (primed, program.masked(Dealt::Plain, 1, [tail, tail], None).values)
}

/// Round 10: each candidate's bit r < P. It returns the places of the opened bits.
fn results(program: &mut Program, bounds: &Comparisons) -> Range<usize> {
    let mut below = Vec::with_capacity(CANDIDATES);
    for c in 0..CANDIDATES {
        below.push(bounds.result(c));
    }
    let below = program.list(&below);
    program.reveal(below)
}

/// Round 11: o = x + r, with x = Γ'_0 on the first good candidate and the sum of squares on the second. It
/// returns the places of o.
fn round11(
    program: &mut Program,
    primed: Wires,
    sum_of_squares: Wires,
    candidates: &[Wires],
    good: [usize; 2],
) -> Range<usize> {
    let x = program.list(&[primed.at_wire(), sum_of_squares.at_wire()]);
    let first = numbers(program, candidates[good[0]], CANDIDATE_BITS);
    let second = numbers(program, candidates[good[1]], CANDIDATE_BITS);
    let grs = program.concat(&[first, second]);
    let o = program.combine(x, Fp::ONE, grs, Fp::ONE);
    program.reveal(o)
}

/// The four comparisons of rounds 12 to 15: o + 1 and o less its cap, on each good candidate.
fn pushes(
    program: &mut Program,
    fourth: &Fourth,
    good: [usize; 2],
    o: &[Fp],
    params: &Params,
) -> Comparisons {
    let mut tests = Comparisons::default();
    for i in 0..2 {
        let c = good[i];
        tests.push(program, fourth.candidates[c], fourth.paired[c], o[i].value() + 1);
        tests.push(
            program,
            fourth.candidates[c],
            fourth.paired[c],
            (o[i] - Fp::from_i64(params.caps[i] as i64)).value(),
        );
    }
    tests
}

/// Levels of these comparisons, one round each, until `left` levels remain. With `fresh`, each level clears
/// the stack before its round. The loop has a function of its own so that it translates to Lean.
async fn levels<R: Running>(
    role: &mut R,
    program: &mut Program,
    comparisons: &mut Comparisons,
    left: usize,
    fresh: bool,
) -> Result<(), End> {
    while comparisons.levels() > left {
        comparisons.level(program);
        if fresh {
            afresh();
        }
        prep::reveal(role, program).await?;
    }
    Ok(())
}

/// Clears the stack. A round is built on the stack and moved into the run's frame, so work on shares must
/// leave nothing there.
pub fn afresh() {
    clearing!(());
}

/// The values at 0 of one vector of the entries in field `i` of the parties on this side, and whether their
/// shares fit.
pub fn at_zero<F: Scalar>(received: &Received, i: usize, side: Side, vector: usize) -> (Vec<F>, bool) {
    let quorum = received.quorum();
    let rows = open::rows_at(received, quorum, i, vector, quorum.places(side));
    let (values, misfit) = Fit::at_zero(&quorum.points(side), quorum.degree(side)).read(&rows);
    (values, misfit.is_none())
}

/// The same for a coin of S, which weighs secrets. The value is computed twice, and the run ends with
/// `End::Source` if the two differ.
pub fn coin<F: Scalar>(received: &Received, i: usize, vector: usize) -> Result<(Vec<F>, bool), End> {
    let (value, fits) = at_zero(received, i, Side::Old, vector);
    if value == at_zero(black_box(received), i, Side::Old, vector).0 {
        Ok((value, fits))
    } else {
        Err(End::Source)
    }
}

/// Opens the public key in rounds 24 to 27, together with the conversion of s1 to F_q, on the party's entry
/// of round 24. The coordinator has no shares.
async fn open_key<R: Opener>(
    role: &mut R,
    entry: Vec<u8>,
    made: Option<&Made>,
) -> Result<(PublicKey, Moved), End> {
    let moved = Moved::new(moved::sums(role, [WIDE; 2], entry).await?);
    // With round 24's reply in the transcript hash, the late seed gives the tie weights and rho.
    let entry = match made {
        Some(made) => clearing!(write_values(&made.omega)),
        None => Vec::new(),
    };
    let received = role.carry(omega_fields(), vec![entry]).await?;
    let (omega, fits) = coin(&received, 0, 0)?;
    role.noted(COINS, check(Test::OpenedDegree, fits))?;
    let (weights, matrix) = (moved::weights(&role.rid(), &omega), Matrix::expand(&moved::rho(&omega)));
    open_tz(role, made, moved, weights, matrix).await
}

/// Rounds 26 and 27: t tilde opened from the parties' shares, the two bits of the key test, and the rows of
/// the tie test.
async fn open_tz<R: Opener>(
    role: &mut R,
    made: Option<&Made>,
    moved: Moved,
    weights: Weights,
    matrix: Matrix,
) -> Result<(PublicKey, Moved), End> {
    let points = match made {
        Some(made) => clearing!(twice!(tz_points(&matrix, &made.tied))),
        None => Secret::default(),
    };
    let symbols = open::spread(role, Name::Tz, points, LEN_K).await?;
    let entry = match made {
        Some(made) => clearing!(said(&symbols, made, &weights)),
        None => Vec::new(),
    };
    let fields = t_fields(role.quorum());
    let received = role.carry(fields, vec![entry]).await?;
    let tz = symbols.open_at(role, &received, 0, 0);
    let (bits, bits_fit) = at_zero(&received, 0, Side::Old, 1);
    let (y, y_fits) = at_zero(&received, 0, Side::Old, 2);
    let (yq, yq_fits) = at_zero(&received, 0, Side::Old, 3);
    role.noted(LISTS, listed(&tz, bits_fit & y_fits & yq_fits))?;
    let tz = tz?;
    role.noted(RANGE, check_key_size(&bits, &tz))?;
    role.noted(TIES, moved.test(&weights, &y, &yq))?;
    Ok((PublicKey::new(matrix, reduced(&tz)), moved))
}

/// `Test::OpenedDegree` on the last lists: the end of the opening of t tilde if it failed, or else whether
/// the other vectors fit.
fn listed(tz: &Result<Vec<Fp>, End>, fits: bool) -> Result<(), End> {
    match tz {
        Ok(_) => check(Test::OpenedDegree, fits),
        Err(end) => Err(*end),
    }
}

/// The field of round 25: the late seed, one vector of twelve values.
fn omega_fields() -> Vec<Field> {
    vec![Field::new(Route::Echo(Name::Omega), [Vector::values(OMEGA)])]
}

/// The field of round 27: a party's symbols of t tilde, its shares of the two bits, and its rows y and yq of
/// the tie test.
fn t_fields(quorum: &Quorum) -> Vec<Field> {
    let mut form = Vec::with_capacity(4);
    form.push(open::symbol_form::<Fp>(quorum, LEN_K));
    form.push(Vector::values(2));
    form.push(Vector::values(CHECKS));
    form.push(Vector::values_q(CHECKS));
    vec![Field::of(Route::Echo(Name::T), form)]
}

/// The entry of round 27: a party's symbols of t tilde, its shares of the two bits as it holds them, and its
/// rows y and yq, which it computes twice on the same weights.
fn said(symbols: &Symbols<Fp>, made: &Made, weights: &Weights) -> Vec<u8> {
    let y = twice!(moved::rows(weights, &made.tied, &made.mb));
    let yq = twice!(moved::rows(weights, &made.mq, &made.mq[LEN_L..]));
    let mut entry = Secret::new(symbols.entry());
    entry.extend_from_slice(&Secret::new(write_values(&made.bits)));
    entry.extend_from_slice(&Secret::new(write_values(&y)));
    entry.extend_from_slice(&Secret::new(write_values(&yq)));
    core::mem::take(&mut *entry)
}

/// t = t tilde mod q, on values read in [0, P).
fn reduced(tz: &[Fp]) -> Vec<Fq> {
    let mut t = Vec::with_capacity(tz.len());
    for i in 0..tz.len() {
        t.push(Fq::reduce(tz[i].value()));
    }
    t
}

/// `Test::KeySize`: both bits of the key test are 1, and each coefficient of t tilde, read in [0, P), is
/// below 2^20 q.
pub fn check_key_size(bits: &[Fp], tz: &[Fp]) -> Result<(), End> {
    let mut holds = bits.len() == 2 && bits[0] == Fp::ONE && bits[1] == Fp::ONE;
    for i in 0..tz.len() {
        holds = holds && tz[i].value() < (Q as u64) << QM_BITS;
    }
    check(Test::KeySize, holds)
}

/// The integer of least absolute value with this public residue mod q.
fn centred(x: Fq) -> i64 {
    x.value() as i64 - if x.value() > Q / 2 { Q as i64 } else { 0 }
}

/// The 256 coefficients of entry (j, c) of A, centred.
fn coefficients(matrix: &Matrix, j: usize, c: usize) -> Vec<i64> {
    let mut entry = Vec::with_capacity(256);
    for i in 0..256 {
        entry.push(matrix.entry(256 * j + i, c));
    }
    inverse_ntt(&mut entry);
    let mut centred_entry = Vec::with_capacity(256);
    for i in 0..256 {
        centred_entry.push(centred(entry[i]));
    }
    centred_entry
}

/// Entry (j, c) of A in the NTT domain modulo P: its 256 slots.
fn column(matrix: &Matrix, j: usize, c: usize) -> Vec<Fp> {
    let entry = coefficients(matrix, j, c);
    let mut slots = Vec::with_capacity(256);
    for i in 0..256 {
        slots.push(Fp::from_i64(entry[i]));
    }
    ntt::forward(&mut slots);
    slots
}

/// The number of polynomials of s1 that a row of A meets.
const TERMS: usize = if PART_1 < LEN_L / 256 { PART_1 } else { LEN_L / 256 };

/// A party's shares of t tilde = A s1 + s2 + q qm mod P, from its shares of s and then qm.
fn tz_points(matrix: &Matrix, tied: &[Fp]) -> Secret<Vec<Fp>> {
    let mut s1: Secret<Vec<Fp>> = Secret::new(Vec::with_capacity(LEN_L));
    s1.extend_from_slice(&tied[..LEN_L]);
    ntt::forward_each(&mut s1);
    let mut tz = Secret::new(vec![Fp::ZERO; LEN_K]);
    for j in 0..LEN_K / 256 {
        for c in 0..TERMS {
            let entry = column(matrix, j, c);
            for i in 0..256 {
                tz[256 * j + i] = tz[256 * j + i] + entry[i] * s1[256 * c + i];
            }
        }
    }
    // Each row's sums read no other row, so all rows leave the NTT domain at once.
    ntt::inverse_each(&mut tz);
    let (s2, qm, q) = (&tied[LEN_L..S], &tied[S..], Fp::from_i64(Q.into()));
    let count = LEN_K.min(s2.len()).min(qm.len());
    for i in 0..count {
        tz[i] = tz[i] + s2[i] + q * qm[i];
    }
    tz
}

/// Writes the stored share. It lies under the hash of its committee, so `Test::FreeName` allows one stored
/// share for each committee.
pub fn store(line: &mut Line, key_share: &KeyShare) -> Result<(), End> {
    let committee = key_share.committee.hash();
    check(Test::FreeName, line.lacks(&committee))?;
    clearing!(write(line, &committee, key_share))
}

/// Computes the bytes of the stored share twice, and writes them to disk only if both agree and the guards
/// pass.
fn write(line: &mut Line, committee: &Digest, key_share: &KeyShare) -> Result<(), End> {
    let bytes = key_share.write();
    guard::hold(same(&bytes, &anew!(black_box(key_share).write())));
    guard::clear()?;
    crate::hash::unspent()?;
    if line.create(committee, &bytes) { Ok(()) } else { Err(End::Disk) }
}
