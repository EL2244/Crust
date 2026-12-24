//! Verify of the registered form (flat 8), with steps 4 to 13 of the appendix.
use crate::binary::{E, eq_at as binary_eq_at, eq_table as binary_eq_table};
use crate::boolean::{Claim, boolean_half, message_words};
use crate::class::{Category, Class, Digest, RegisteredSet, grinding, registered_n, registered_set};
use crate::derive::points;
use crate::hash::{Node, Output, Trees, family, identifier};
use crate::leaves::{digits, h1, h2, registered_segments};
use crate::opening::{Table, open};
use crate::powers::{self, Places};
use crate::prime::{F9, Field, G5, P, Q, dot, eq, eq_at, eq_table, extend, power_weight};
use crate::ring::{self, next_claim, read_pair, ring_rounds};
use crate::rounds::Run;
use crate::tables::Tables;
use crate::transcript::{Transcript, distinct};
use crate::{Check, Checked, Checks, Refusal, bytes_of, field, repeats, set_indices, words_of};

type Ring = ring::Ring<F9, G5>;
/// A value over F, and its companion over F'.
type Both = (F9, G5);

/// Verify(id, cb, M', object). It returns the bitmap as the list of its set indices.
pub fn verify(
    category: Category,
    (id, cb): (&[u8], &[u8]),
    tables: &Tables,
    message: &[u8],
    object: &[u8],
) -> Checked<Vec<usize>> {
    run(category, (id, cb), tables, message, object, &mut Checks::default())
}

/// The tests of the proof that fail, as in [the forms on held keys](crate::flat::failed_checks).
pub fn failed_checks(
    category: Category,
    (id, cb): (&[u8], &[u8]),
    tables: &Tables,
    message: &[u8],
    object: &[u8],
) -> Checked<Vec<Check>> {
    crate::failed(|checks| run(category, (id, cb), tables, message, object, checks))
}

/// The parts of a header.
struct Header {
    nk: usize,
    name: Output,
    rg: Vec<u64>,
    /// The words of the labels, if fl = 1.
    labels: Option<Vec<u64>>,
}

/// The tests on the header (appendix 1).
fn header(category: Category, id: &[u8], cb: &[u8]) -> Checked<Header> {
    let (words, hw) = (words_of(cb), family(category).0.digest_words);
    let first = *words.first().ok_or(Refusal::Header)?;
    let (nk, fl) = ((first % (1 << 32)) as usize, (first >> 32) as usize);
    if !(1..=16_384).contains(&nk) || fl > 1 {
        return Err(Refusal::Header);
    }
    let length = 72 + 8 * hw + 8 * fl * (registered_n(nk) * nk).div_ceil(64);
    if cb.len() != length || bytes_of(&identifier(&words)) != id {
        return Err(Refusal::Header);
    }
    let name = core::array::from_fn(|i| words[1 + i]);
    Ok(Header {
        nk,
        name,
        rg: words[9..9 + hw].to_vec(),
        labels: (fl == 1).then(|| words[9 + hw..].to_vec()),
    })
}

/// What the steps share.
struct Statement<'a> {
    category: Category,
    class: Class,
    digest: Digest,
    set: RegisteredSet,
    indices: &'a [usize],
    message: [u64; 27],
    ct: &'a [u64],
    /// The calls of tree 0, and its root rg.
    tree0: Trees,
    rg: Node,
}

/// The refusals in their order, message 0, and then the steps over the field of the category.
fn run(
    category: Category,
    (id, cb): (&[u8], &[u8]),
    tables: &Tables,
    message: &[u8],
    object: &[u8],
    checks: &mut Checks,
) -> Checked<Vec<usize>> {
    let head = header(category, id, cb)?;
    if message.len() > 207 {
        return Err(Refusal::Unsupported);
    }
    let (words, indices) = set_indices(object, head.nk)?;
    if indices.is_empty() {
        return Err(Refusal::Unsupported);
    }
    let (class, s) = (Class::registered(category, head.nk, indices.len()), indices.len());
    let (n, digest) = (class.n, Digest::new(class.n, s));
    let labels = |all: &Vec<u64>| indices.iter().map(|i| field(all, n * i, n)).collect();
    if head.labels.as_ref().is_some_and(|all| repeats(labels(all))) {
        return Err(Refusal::Address);
    }
    let (bitmap, rest) = words.split_at(head.nk.div_ceil(64));
    let (ct, proof) = rest.split_at_checked(digest.words()).ok_or(Refusal::Proof(Check::End))?;
    let message = message_words(message);
    let known = [&[head.nk as u64], bitmap, &[s as u64], &head.name, &head.rg, &message, ct].concat();
    let (labels, list) = family(category);
    let t = Transcript::new(&labels, class.system, &known, proof, checks);
    let tree0 = Trees::new(list, &head.name, labels.digest_words);
    let (set, rg) = (registered_set(category, n), tree0.digest(&head.rg));
    let statement = Statement { category, class, digest, set, indices: &indices, message, ct, tree0, rg };
    match category {
        Category::One => steps::<3>(t, &statement, tables)?,
        Category::Three => steps::<4>(t, &statement, tables)?,
    }
    Ok(indices)
}

/// Steps 1 to 13.
fn steps<const D: usize>(mut t: Transcript, st: &Statement, tables: &Tables) -> Checked<()> {
    let (n, s, r, [g2, _, less]) = (st.class.n, st.indices.len(), st.set.r, grinding(st.category));
    let e = n + 6 - r;
    t.read_k(4)?;
    let root = t.read_root()?;
    let (slot, word) = (t.chals(n), t.chals(13));
    let sample = Claim { slot, word, bit: None, value: t.read()? };
    t.grind(g2, Check::FirstNonce)?;
    let ring: Ring = ring_rounds(&mut t, n, Some((&st.digest, st.ct)), false)?;
    let om = ring::om(&ring.rho, &ring.xu);
    let om_star = om.iter().copied().sum();
    let sums = step4(&mut t, st, &ring, om_star)?;
    let mut cr = sums.cr;
    let (ph, fw) = step5(&mut t, &mut cr, &sums.phi)?;
    // Step 6, and v2 of step 7.
    let root2 = t.read_root()?;
    let (slot, word) = (t.chals(n + 6), t.chals(3));
    let sample2 = Claim { slot, word, bit: None, value: t.read()? };
    let (queries, last_coin) = step7(&mut t, st, &mut cr, &fw, sums.cv)?;
    let z = step8(&mut t, &mut cr, n + 6)?;
    let rows = step9_rows(&mut t, &st.set, cr, (&z.0[e..], &z.1[e..]))?;
    t.grind(st.set.top - less, Check::EtaNonce)?;
    let (eta, tau): (Vec<E<D>>, Vec<E<D>>) = (t.chals(14), t.chals(r));
    let be0 = be0(st, &ring, &om, &ph, &z, &queries);
    let be1 = be1(&ring, &z, last_coin, sums.big_s);
    // Steps 10 to 12.
    let mut run = Run::wide(t, ring::root_claim(&eta, &tau, &rows));
    let (bottom, [link0, keys, records]) = step11(&mut run, n, e - 4, &tau)?;
    let mut pt = run.table_claim(&bottom)?;
    run.split_leaves(&mut pt)?;
    let (jr, ne) = (n - 2, 16 * st.class.blocks(n - 2));
    let a1 = h1(&pt[..14], &registered_segments(&sums.a, om_star), &ring, jr, ne, &eta);
    let a2 = h2(&pt[..14], &digits(&ring.yg, &st.digest, false), &ring, jr, ne, &eta);
    let ya = powers::leaves(&mut run, &pt, [a1, a2], &eta)?;
    let places = Places { entries: (be0, &z.0[..e], &z.1[..e]), records: (be1, &z.0[4..e], &z.1[4..e]) };
    powers::tree_of_powers(&mut run, &pt, &ya, &places, &eta)?;
    // Step 13.
    let left = boolean_half(&mut run, tables, &[link0], Some(&sample), s, Some(&st.message))?;
    let ([lo, rate, queries], [m1, rate2, queries2]) = (st.set.c1, st.set.c2);
    let columns = (0..st.class.blocks(lo)).collect();
    let c1 = Table { shape: [lo, 13, 0], columns, rate, queries, root, claims: vec![left] };
    let (columns, claims) = ((0..8 << (n + 6 - m1)).collect(), vec![sample2, keys, records]);
    let c2 = Table { shape: [m1, 3, 3], columns, rate: rate2, queries: queries2, root: root2, claims };
    open(&mut run, &[c1, c2], st.set.levels)?;
    run.t.end(0)
}

/// What step 4 leaves.
struct Sums {
    a: Vec<F9>,
    phi: Vec<F9>,
    cr: Both,
    cv: Both,
    big_s: G5,
}

/// Step 4: the prover's sums over keys.
fn step4(t: &mut Transcript, st: &Statement, ring: &Ring, om_star: F9) -> Checked<Sums> {
    let a: Vec<F9> = (0..7).map(|_| t.read_f()).collect::<Checked<_>>()?;
    let sk: G5 = t.read_f()?;
    let phi: Vec<F9> = t.chal_fs(7);
    let s = st.indices.len();
    let xc = if st.digest.nt == 1 { G5::ONE } else { G5::ONE - ring.yg[4] + ring.yg[4] * G5::x(2) };
    let big_s = xc * sk - ring::error_part(ring, &st.digest, s);
    let selector = ring::selector(&ring.xs, s);
    let public = ring::whole_pub(om_star, selector) + F9::x(6) * eq_at(&ring.xu, 0) * a[6];
    let cv = ring.cl + (selector * a[..5].iter().copied().sum()).scale(524_091) - public;
    let cr = phi.iter().zip(&a).map(|(&p, &a)| p * a).sum();
    Ok(Sums { a, phi, cr: (cr, sk), cv: (cv, ring.cl_prime), big_s })
}

/// Points over F and over F'.
type Points = (Vec<F9>, Vec<G5>);

/// k rounds on cr', of which the last ones, as many as shared, also run on cr. The highest bit comes first.
fn rounds_on_both(t: &mut Transcript, cr: &mut Both, k: usize, shared: usize) -> Checked<Points> {
    let (mut x, mut y) = (vec![F9::ZERO; shared], vec![G5::ZERO; k]);
    for b in (0..k).rev() {
        let pair = if b < shared { Some(read_pair(t)?) } else { None };
        let pair_prime = read_pair(t)?;
        if let Some(pair) = pair {
            x[b] = t.chal_f();
            cr.0 = next_claim(cr.0, pair, x[b]);
        }
        y[b] = t.chal_f();
        cr.1 = next_claim(cr.1, pair_prime, y[b]);
    }
    Ok((x, y))
}

/// Step 5. It returns (ph, ph') and the weights (fw, fw') of the columns.
fn step5(t: &mut Transcript, cr: &mut Both, phi: &[F9]) -> Checked<(Points, Points)> {
    let ph = rounds_on_both(t, cr, 6, 2)?;
    let u = |c: usize| match c {
        0..30 => phi[c % 5] * F9::x(c / 5),
        30..36 => phi[5] * F9::x(c - 30),
        _ => phi[6],
    };
    let fw = (0..148).map(|i| u(i / 4) * eq_at(&ph.0, i % 4)).collect();
    let fw_prime = (0..128).map(|i| G5::x(i / 64) * eq_at(&ph.1, i % 64)).collect();
    Ok((ph, (fw, fw_prime)))
}

/// Step 7 after v2: the queries to tree 0. It returns each position with its coins, and the coins of cv and cv'.
fn step7(
    t: &mut Transcript,
    st: &Statement,
    cr: &mut Both,
    fw: &Points,
    cv: Both,
) -> Checked<(Vec<(u64, Both)>, Both)> {
    t.grind(st.set.gr, Check::KeyNonce)?;
    let wd = t.chal_ws(st.set.tq);
    let ga: Both = (t.chal_f(), t.chal_f());
    let positions: Vec<u64> = wd.iter().map(|w| 8192 * ((w >> 13) % 1023) + w % 8192).collect();
    let (places, mut rows, mut values) = (distinct(&positions), Vec::new(), Vec::new());
    for &at in &places {
        let row = t.hint(136)?;
        let over_q: Vec<u64> = (0..148).map(|c| field(row, 23 * c, 23) as u64 % Q).collect();
        let over_p: Vec<u64> = (0..128).map(|c| field(row, 23 * 148 + 41 * c, 41) as u64 % P).collect();
        values.push((dot(&fw.0, &over_q), dot(&fw.1, &over_p)));
        rows.push((at, st.tree0.row(0, at, row)));
    }
    let top = t.climb(&st.tree0, 0, 23, rows)?;
    t.require(top == st.rg, Check::KeyRoot)?;
    let (mut coin, mut queries) = (ga, Vec::new());
    for at in positions {
        let value = values[places.partition_point(|&p| p < at)];
        *cr = (cr.0 + coin.0 * value.0, cr.1 + coin.1 * value.1);
        queries.push((at, coin));
        coin = (coin.0 * ga.0, coin.1 * ga.1);
    }
    *cr = (cr.0 + coin.0 * cv.0, cr.1 + coin.1 * cv.1);
    Ok((queries, coin))
}

/// Step 8. It returns (xz, yz).
fn step8(t: &mut Transcript, cr: &mut Both, bits: usize) -> Checked<Points> {
    rounds_on_both(t, cr, bits, bits)
}

/// Step 9 up to its nonce: the rows Vc_y and their two tests.
fn step9_rows(
    t: &mut Transcript,
    set: &RegisteredSet,
    cr: Both,
    (xz, yz): (&[F9], &[G5]),
) -> Checked<Vec<ring::Row>> {
    let (mut rows, width) = (ring::read_rows(t, set.r, 14)?, set.top - 64);
    let tops = t.read_k((5 << set.r) * width / 64)?;
    for i in 0..5 << set.r {
        rows[i / 5][9 + i % 5] |= field(tops, i * width, width) << 64;
    }
    t.require(cr.0 == ring::row_sum(xz, &rows, 0), Check::RowsF)?;
    t.require(cr.1 == ring::row_sum(yz, &rows, 9), Check::RowsFPrime)?;
    Ok(rows)
}

/// be0 and be0' of step 9.
fn be0(st: &Statement, ring: &Ring, om: &[F9], ph: &Points, z: &Points, queries: &[(u64, Both)]) -> Both {
    fn keys<F: Field>(om: &[F], ph: &[F], slots: &[F], z: &[F], indices: &[usize]) -> F {
        let (slot, index) = (eq_table(slots), eq_table(&z[6..]));
        let sum = indices.iter().enumerate().map(|(j, &i)| slot[j] * index[i]).sum();
        extend(om, &[&z[..6], ph].concat()) * sum
    }
    let mut be0 = keys(om, &ph.0, &ring.xs, &z.0, st.indices);
    let mut be0_prime = keys(&ring::om_prime(ring), &ph.1, &ring.ys, &z.1, st.indices);
    for &(at, coin) in queries {
        let [x, x_prime] = points(at);
        be0 += coin.0 * power_weight(&z.0, F9::new(&[x]));
        be0_prime += coin.1 * power_weight(&z.1, G5::new(&[x_prime]));
    }
    (be0, be0_prime)
}

/// be1 and be1' of step 9, with pq and pp of step 4.
fn be1(ring: &Ring, z: &Points, coin: Both, big_s: G5) -> Both {
    fn weight<F: Field>(u: &[F], slots: &[F], z: &[F]) -> F {
        eq(&[&u[4..], &slots[..slots.len() - 2]].concat(), &z[4..]) * eq_at(&z[..4], 0)
    }
    (coin.0 * weight(&ring.xu, &ring.xs, &z.0), coin.1 * big_s * weight(&ring.yu, &ring.ys, &z.1))
}

/// Step 11, from the claim on the roots. It returns Bottom's claims, then link 0 and the claims V_K and V_P on C2.
fn step11<const D: usize>(
    run: &mut Run<D>,
    n: usize,
    hx: usize,
    tau: &[E<D>],
) -> Checked<(crate::rounds::Bottom<D>, [Claim<D>; 3])> {
    let (row, pos) = run.dense(hx, tau, &[])?;
    let va = run.read()?;
    let sg = run.chals(2)?;
    let side = binary_eq_table(&sg);
    run.claim = (side[0] + side[2]) * va + side[1] * run.claim + side[3];
    let (row, pos) = run.dense(12, &row, &[pos, sg].concat())?;
    let b = run.bottom(hx + 10, &row, &pos)?;
    let v = run.reads(3)?;
    let (word, side) = (&b.word, binary_eq_table(&b.word[hx + 8..]));
    let parts = [v[0], (E::ONE + word[7]) * v[1], binary_eq_at(&word[4..8], 0) * v[2]];
    run.t.require(b.value == crate::binary::inner(&side, &parts), Check::Sides)?;
    let ry = [&word[8..hx + 8], &b.row].concat();
    let claim = |slot, word, value| Claim { slot, word, bit: Some(b.bit.clone()), value };
    let link0 = claim([&ry[4..n + 2], &word[..2]].concat(), [&ry[..4], &word[2..8]].concat(), v[0]);
    let zp = [&word[..4], &ry].concat();
    let claims = [link0, claim(zp.clone(), word[4..7].to_vec(), v[1]), claim(zp, vec![E::ONE; 3], v[2])];
    Ok((b, claims))
}
