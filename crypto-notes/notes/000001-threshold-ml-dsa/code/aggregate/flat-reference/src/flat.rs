//! Verify on held keys: the refusals of flat 3, the verifier of flat 5 and that of flat 7.
use crate::binary::{E, E2, E4, K, eq_table, lam, ring_switch, switched_weight};
use crate::boolean::{Claim, boolean_half};
use crate::class::{Category, Class, Form, category3_set, grinding, nonce_bits, outer_levels};
use crate::hash::{OUTER, family};
use crate::keys::{Held, Key};
use crate::leaves::{Part, digits, h1, h2, half_segments, whole_segments};
use crate::mldsa::{Poly, h, sample_in_ball};
use crate::opening::Table;
use crate::prime::{F6, F9, Field, G4, G5};
use crate::ring::{self, Ring, Row, ring_rounds};
use crate::rounds::Run;
use crate::tables::Tables;
use crate::transcript::Transcript;
use crate::{
    Check, Checked, Checks, Refusal, bytes_of, opening, outer_opening, repeats, set_indices, words_of,
};

/// The strings M'.
#[derive(Clone, Copy)]
pub enum Messages<'a> {
    /// One for all indices.
    One(&'a [u8]),
    /// One for each index.
    Each(&'a [&'a [u8]]),
}

/// Verify(form, held, messages, object). It returns the bitmap as the list of its set indices.
pub fn verify(
    form: Form,
    held: &Held,
    tables: &Tables,
    messages: Messages,
    object: &[u8],
) -> Checked<Vec<usize>> {
    run(form, held, tables, messages, object, &mut Checks::default())
}

/// The tests of the proof that fail, in the order of the text, when Verify goes on past them. Verify accepts if
/// there is none, and else refuses with the first. End, Challenge and a nonce past its block stop the run.
pub fn failed_checks(
    form: Form,
    held: &Held,
    tables: &Tables,
    messages: Messages,
    object: &[u8],
) -> Checked<Vec<Check>> {
    crate::failed(|checks| run(form, held, tables, messages, object, checks))
}

/// The statement, and the parts of the object (flat 4).
struct Statement<'a> {
    half: bool,
    class: Class,
    /// nk, the bitmap and s, as message 0 holds them.
    counts: Vec<u64>,
    kd: &'a [u64],
    /// The key and mu of each slot below s.
    keys: Vec<&'a Key>,
    mu: Vec<Vec<u64>>,
    w1: Vec<&'a [u64]>,
    ct: &'a [u64],
    proof: &'a [u64],
}

/// The refusals in the order of flat 3, then the verifier of the form.
fn run(
    form: Form,
    held: &Held,
    tables: &Tables,
    messages: Messages,
    object: &[u8],
    checks: &mut Checks,
) -> Checked<Vec<usize>> {
    let nk = held.keys.len();
    let (words, set) = set_indices(object, nk)?;
    if set.is_empty() || matches!(messages, Messages::Each(list) if list.len() != nk) {
        return Err(Refusal::Unsupported);
    }
    let (class, half) = (Class::held(form, set.len()), form == Form::Half3);
    let keys: Vec<&Key> = set.iter().map(|&i| &held.keys[i]).collect();
    let addresses = keys.iter().map(|k| k.address()).collect();
    if class.digest.is_some() && (repeats(addresses) || keys.iter().any(|k| k.matrix.is_none())) {
        return Err(Refusal::Address);
    }
    let (bitmap, rest) = words.split_at(nk.div_ceil(64));
    let short = Refusal::Proof(Check::End);
    let (w1, rest) = rest.split_at_checked(if half { 96 * set.len() } else { 0 }).ok_or(short)?;
    let (ct, proof) = rest.split_at_checked(class.digest.map_or(0, |d| d.words())).ok_or(short)?;
    let message = |i: usize| match messages {
        Messages::One(m) => m,
        Messages::Each(list) => list[i],
    };
    let mu = set.iter().map(|&i| words_of(&h::<64>(&[&held.keys[i].tr, message(i)]))).collect();
    let counts = [&[nk as u64], bitmap, &[set.len() as u64]].concat();
    let w1 = w1.chunks(96).collect();
    let statement = Statement { half, class, counts, kd: &held.kd, keys, mu, w1, ct, proof };
    match form {
        Form::Whole1 { small, .. } => category1(&statement, small, tables, checks)?,
        _ => category3(&statement, tables, checks)?,
    }
    Ok(set)
}

/// The verifier of flat 5, for the whole and the half form at category 3.
fn category3(st: &Statement, tables: &Tables, checks: &mut Checks) -> Checked<()> {
    let (n, s) = (st.class.n, st.keys.len());
    let (r, lj) = (2 + n / 2, if st.half { 10 } else { 13 });
    // Message 0.
    let (mut known, mut c) = ([&st.counts[..], st.kd, &st.mu.concat()].concat(), Vec::new());
    for (mu, w1) in st.mu.iter().zip(&st.w1) {
        let seed = h::<48>(&[&bytes_of(mu), &bytes_of(w1)]);
        c.push(sample_in_ball(&seed, 1032).ok_or(Refusal::Proof(Check::Challenge))?);
        known.extend([&words_of(&seed), *w1].concat());
    }
    known.extend(st.ct);
    let mut t = Transcript::new(&family(Category::Three).0, st.class.system, &known, st.proof, checks);
    t.read_k(4)?;
    let root = t.read_root()?;
    // Steps 1 to 6.
    let (slot, word) = (t.chals(n), t.chals(lj));
    let sample = Claim { slot, word, bit: None, value: t.read()? };
    let [g2, g6, _] = grinding(Category::Three);
    t.grind(g2, Check::FirstNonce)?;
    let ring: Ring<F9, G5> = ring_rounds(&mut t, n, st.class.digest.as_ref().zip(Some(st.ct)), false)?;
    let (segments, rows) = rows(&mut t, st, &ring, r, &c)?;
    t.grind(g6, Check::EtaNonce)?;
    let (eta, tau): (Vec<E4>, Vec<E4>) = (t.chals(14), t.chals(r));
    // Steps 7 to 11.
    let mut run = Run::wide(t, ring::root_claim(&eta, &tau, &rows));
    let link0 = link(&mut run, st, &ring, &segments, &eta, &tau)?;
    let claims = if st.half {
        vec![sample, link0]
    } else {
        let link1 = link1(&mut run, n, &st.mu)?;
        vec![boolean_half(&mut run, tables, &[link0, link1], Some(&sample), s, None)?]
    };
    let ([lo, kw, nc, rate, queries], levels) = category3_set(st.half, n);
    let columns = (0..st.class.blocks(lo)).flat_map(|j1| (0..nc).map(move |i1| i1 + (j1 << kw))).collect();
    let tree1 = Table { shape: [lo, lj, kw], columns, rate, queries, root, claims };
    opening::open(&mut run, &[tree1], levels)?;
    run.t.end(0)
}

/// The verifier of flat 7, for the whole forms at category 1.
fn category1(st: &Statement, small: bool, tables: &Tables, checks: &mut Checks) -> Checked<()> {
    let (n, digest) = (st.class.n, st.class.digest.as_ref());
    let r = if st.class.system == 235 { 6 } else { 2 + n / 2 };
    let nb = nonce_bits(n, digest.is_some(), small);
    // Steps 1 and 2.
    let known = [st.kd, &st.counts, &st.mu.concat(), st.ct].concat();
    let mut t = Transcript::new(&OUTER, st.class.system, &known, st.proof, checks);
    t.take_nonce_block(nb)?;
    t.read_k(1)?;
    let root = t.read_root()?;
    let samples = outer_opening::points_and_halves(&mut t)?;
    // Steps 3 to 6.
    let ring: Ring<F6, G4> = ring_rounds(&mut t, n, digest.zip(Some(st.ct)), true)?;
    let (segments, rows) = rows(&mut t, st, &ring, r, &[])?;
    t.nonce(18, Check::EtaNonce)?;
    let eta: Vec<E4> = t.chals(rows[0].len());
    let mut run = Run::narrow(t, E::ZERO);
    let tau = run.chals(r)?;
    // Steps 7 to 10.
    run.claim = ring::root_claim(&eta, &tau, &rows);
    let link0 = link(&mut run, st, &ring, &segments, &eta, &tau)?;
    run.t.nonce(18, Check::LinkNonce)?;
    let link1 = link1(&mut run, n, &st.mu)?;
    let left = boolean_half(&mut run, tables, &[link0, link1], None, st.keys.len(), None)?;
    // Steps 11 and 12. The claim that leaves lies in E2.
    let back = |point: &[E4]| point.iter().map(|&e| lam(E::ZERO, e)).collect::<Vec<E2>>();
    let (zo, bit, lo) = (back(&left.slot), left.bit.as_deref().map(back), n - 6);
    let rp = [&zo[..lo], &back(&left.word), &zo[lo..]].concat();
    let claim = Claim { slot: zo, word: vec![], bit, value: lam(E::ZERO, left.value) };
    let mut t = run.t;
    let slices = t.read_list(64)?;
    t.require(claim.sliced(&slices) == claim.value, Check::Slices)?;
    t.pow(6)?;
    let delta = eq_table(&t.chals(6));
    let (switched, w0) = (ring_switch(&delta, &slices), |y: &[E2]| switched_weight(&delta, &rp, y));
    let shape = (n + 13, st.class.blocks(lo));
    outer_opening::open(&mut t, outer_levels(n, small), shape, switched, w0, root, samples)?;
    t.end(nb)
}

/// Steps 4 and 5, and step 6 up to its nonce. It returns the segments and the rows V_y.
fn rows<F: Field, G: Field>(
    t: &mut Transcript,
    st: &Statement,
    ring: &Ring<F, G>,
    r: usize,
    c: &[Poly],
) -> Checked<(Vec<Part<F>>, Vec<Row>)> {
    let (s, jr, om) = (st.keys.len(), r - 4, ring::om(&ring.rho, &ring.xu));
    let (om_star, selector) = (om.iter().copied().sum(), ring::selector(&ring.xs, s));
    let a = ring::key_sums(&ring.xs, &om, &st.keys);
    let (public, segments) = match st.half {
        true => (ring::half_pub(ring, om_star, a[5], c, &st.w1), half_segments(&a, om_star)),
        false => (ring::whole_pub(om_star, selector), whole_segments(&a, om_star)),
    };
    let rows = ring::read_rows(t, r, F::DEGREE + st.class.digest.map_or(0, |_| G::DEGREE))?;
    let sum = ring::row_sum(&[&ring.xu[4..], &ring.xs[..jr]].concat(), &rows, 0);
    let offset = (selector * a[..5].iter().copied().sum()).scale(524_091);
    t.require(ring.cl == sum - offset + public, Check::RowsF)?;
    if let Some(digest) = &st.class.digest {
        let big_s = ring::matrix_sum(ring, &st.keys) - ring::error_part(ring, digest, s);
        let sum = ring::row_sum(&[&ring.yu[4..], &ring.ys[..jr]].concat(), &rows, F::DEGREE);
        t.require(ring.cl_prime == big_s * sum, Check::RowsFPrime)?;
    }
    Ok((segments, rows))
}

/// Steps 7 to 9, from the claim on the roots. It returns link 0.
fn link<F: Field, G: Field>(
    run: &mut Run<4>,
    st: &Statement,
    ring: &Ring<F, G>,
    segments: &[Part<F>],
    eta: &[E4],
    tau: &[E4],
) -> Checked<Claim<4>> {
    let jr = tau.len() - 4;
    let (hb, ne) = (st.class.n - jr, 16 * st.class.blocks(jr));
    let (row, pos) = run.dense(hb + 10, tau, &[])?;
    let b = run.bottom(hb + 6, &row, &pos)?;
    let mut pt = run.table_claim(&b)?;
    let leaves = match &st.class.digest {
        None => h1(&pt, segments, ring, jr, ne, eta),
        Some(digest) => {
            let m = run.split_leaves(&mut pt)?;
            let second = h2(&pt, &digits(&ring.yg, digest, st.half), ring, jr, ne, eta);
            run.mapped(m, h1(&pt, segments, ring, jr, ne, eta) * second)
        }
    };
    run.t.require(leaves == run.claim, Check::Leaves)?;
    let (slot, word) = ([&b.row[4..], &b.word[..hb]].concat(), [&b.row[..4], &b.word[hb..]].concat());
    Ok(Claim { slot, word, bit: Some(b.bit), value: b.value })
}

/// Link 1 of step 10, on the words that hold mu.
fn link1(run: &mut Run<4>, n: usize, mu: &[Vec<u64>]) -> Checked<Claim<4>> {
    let (slot, word) = (run.chals(n)?, run.chals(4)?);
    let words = eq_table(&word);
    let one = |mu: &Vec<u64>| mu.iter().zip(&words).map(|(&m, e)| e.scale(K(m))).sum();
    let value = mu.iter().zip(eq_table(&slot)).map(|(mu, e)| e * one(mu)).sum();
    Ok(Claim { slot, word, bit: None, value })
}
