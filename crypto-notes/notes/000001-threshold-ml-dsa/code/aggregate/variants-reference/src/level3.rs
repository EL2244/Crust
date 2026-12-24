//! The form near category 3: its outer proof and Verify (variants 2).
use crate::header::{Header, Need, Version};
use crate::keccak::keccak;
use crate::message::is_message;
use crate::outer::{row_rounds, start};
use crate::system::{System, system};
use crate::tables::{Tied, held};
use crate::{ACCUMULATOR, ACCUMULATOR_WORDS, Accumulator, Checked, MATRIX_CLAIM, ROWS, Refusal, SYSTEM_BYTE};
use crate::{ensure, filled, set_bits, statement};
use shared::binary::{
    E, E3, E4, K, cantor_basis, cm, eq, eq_at, eq_table, extend, inner, powers, row_weight, squares,
};
use shared::boolean::message_words;
use shared::hash::Node;
use shared::outer_opening::basis;
use shared::rounds::Run;
use shared::transcript::{Transcript, distinct, passes, position, pow_value};
use shared::{Check, Checks, words_of};

/// Grind: one proof word as the nonce, tested as a nonce of tools 3.
fn grind(t: &mut Transcript, value: usize) -> Checked<()> {
    t.read_k(1)?;
    let word = t.chal_w();
    Ok(t.require(passes(word, value), Check::OpeningNonce)?)
}

/// T_bits of step 4, for the weights eq(delta, .).
fn t_bits(delta: &[E4], slices: &[E3]) -> E4 {
    let (mut f, mut total) = (slices.to_vec(), E::ZERO);
    for i in 0..64 {
        let packed: E3 = (0..64).map(|z| f[z].scale(K(1 << z))).sum();
        total += (0..3).map(|l| delta[i + 64 * l].scale(packed.0[l])).sum();
        f = f.iter().map(|x| x.square()).collect();
    }
    total
}

/// The first sum of w0 in step 7, with products modulo Z^3 + Z + 1.
fn bits_weight(delta: &[E4], rp: &[E3], p: &[E4]) -> E4 {
    let (mut f, mut total) = (rp.to_vec(), E::ZERO);
    for i in 0..64 {
        let mut a = [E::ONE, E::ZERO, E::ZERO];
        for (x, &pb) in f.iter().zip(p) {
            let mut c = [E::ZERO; 5];
            for j in 0..3 {
                c[j] += a[j] * (E::ONE + pb);
                (0..3).for_each(|l| c[j + l] += a[j].scale(x.0[l]));
            }
            a = [c[0] + c[3], c[1] + c[3] + c[4], c[2] + c[4]];
        }
        total += (0..3).map(|l| delta[i + 64 * l] * a[l]).sum();
        f = f.iter().map(|x| x.square()).collect();
    }
    total
}

/// prod_b (1 + p_b + z_b).
fn sample_weight(p: &[E4], z: impl Iterator<Item = E4>) -> E4 {
    p.iter().zip(z).map(|(&pb, zb)| E::ONE + pb + zb).product()
}

/// The opening. It returns the final point p, the terms of the levels in w, and gp.
fn open(run: &mut Run<4>, s: &System, mut root: Node) -> Checked<(Vec<E4>, E4, E4)> {
    let (cb, trees, mut n) = (cantor_basis(), run.t.trees.clone(), s.layout.mu);
    let (mut p, mut g, mut kept) = (vec![E::ZERO; n], Vec::new(), Vec::new());
    for (i, &(k, rate, value, count)) in s.levels.iter().enumerate() {
        let last = i + 1 == s.levels.len();
        let cf = run.falling(2, k)?;
        n -= k;
        p[n..n + k].copy_from_slice(&cf);
        let (mut next, mut z, mut v) = (root, E::ZERO, E::ZERO);
        match last {
            false => (next, z, v) = (run.t.read_root()?, run.chal()?, run.read()?),
            true => g = run.read_list(1 << n)?,
        }
        grind(&mut run.t, value)?;
        let drawn = run.t.chal_ws(count.div_ceil(2));
        let gamma = if last { E::ZERO } else { run.chal()? };
        let x: Vec<u64> = (0..count).map(|q| position(&drawn, q, n + rate)).collect();
        run.t.require(!last || !cf.contains(&E::ONE), Check::FoldAtOne)?;
        let (tree, places, weights) = (if i == 0 { 1 } else { 15 + i as u8 }, distinct(&x), eq_table(&cf));
        let (mut rows, mut values) = (Vec::new(), Vec::new());
        for &at in &places {
            let omitted = if last { 4 } else { 0 };
            let mut words = vec![0; omitted];
            words.extend(run.t.hint(if i == 0 { s.layout.top() >> n } else { (4 << k) - omitted })?);
            let value: E4 = match i {
                0 => words.iter().zip(&weights).map(|(&word, w)| w.scale(K(word))).sum(),
                _ => words.chunks(4).zip(&weights).map(|(e, &w)| w * E::from_words(e)).sum(),
            };
            if last {
                let code: Vec<E4> = (0..n).map(|b| E::of(cm(&cb, at >> b))).collect();
                words[..4]
                    .copy_from_slice(&((value + inner(&g, &basis(&code))) * weights[0].inverse()).words());
            }
            rows.push((at, trees.row(tree, at, &words)));
            values.push(value);
        }
        let top = run.t.climb(&trees, tree, n + rate, rows)?;
        run.t.require(top == root, Check::Root)?;
        // gamma^1 weighs v, and the next powers weigh the queries from the last one down.
        let coins = powers(gamma, count + 2);
        let folded = x.iter().rev().map(|at| values[places.partition_point(|p| p < at)]);
        run.claim += inner(&coins[1..], &[v].into_iter().chain(folded).collect::<Vec<_>>());
        kept.push((n, coins, z, x));
        root = next;
    }
    let rest = run.falling(2, n)?;
    p[..n].copy_from_slice(&rest);
    let gp = extend(&g, &rest);
    run.t.require(!p[..kept[0].0].contains(&E::ZERO) && gp != E::ZERO, Check::ZeroFactor)?;
    let mut terms = E::ZERO;
    for (n, coins, z, x) in &kept {
        terms += coins[1] * sample_weight(&p[..*n], squares(*z, *n).into_iter().rev());
        terms += x.iter().rev().zip(&coins[2..]).map(|(&at, &c)| c * row_weight(&cb, &p[..*n], at)).sum();
    }
    Ok((p, terms, gp))
}

/// Steps 1 to 7, and the test that no word is left. It returns the fresh point P and vM.
fn outer_proof(
    s: &System,
    statement: (&[u64], &[u64]),
    proof: &[u64],
    checks: &mut Checks,
) -> Checked<(Vec<E4>, E4)> {
    let l = &s.layout;
    let mut t = start(6, s, statement, proof, checks)?;
    t.read_k(1)?;
    let root = t.read_root()?;
    let (z_s, v_s): (E4, E4) = (t.chal(), t.read()?);
    let [rp, slices] = keccak::<3>(&mut t, l, |t, degree| grind(t, pow_value(degree)))?;
    let delta = eq_table(&t.chals(8));
    // Step 5.
    let tau = squares(t.chal(), l.m);
    let (rx, claim, wl) = row_rounds(&mut t, &tau, false)?;
    let v: Vec<E4> = t.reads(3)?;
    t.require(wl * (v[0] * v[1] + v[2]) == claim, ROWS)?;
    let rs = t.chals(2);
    // Step 6. Word 8 j + i of the statement weighs low_i eq(ts[2..], j).
    let (ts, m) = (squares(t.chal(), l.sl - 1), t.chals(3));
    let y = powers(E::generator(), 4);
    let (low, high) =
        ([&y[..], &y.iter().map(|&x| x * ts[0]).collect::<Vec<_>>()].concat(), eq_table(&ts[2..]));
    let t_st: E4 = statement.1.iter().enumerate().map(|(i, &w)| (low[i % 8] * high[i / 8]).scale(K(w))).sum();
    let claim = t_bits(&delta, &slices) + m[0] * extend(&v, &rs) + m[1] * t_st + m[2] * v_s;
    // Step 7.
    let mut run = Run::wide(t, claim);
    let (p, terms, gp) = open(&mut run, s, root)?;
    let (vm, q) = (run.read()?, l.logical(&p));
    let place = extend(&low, &q[..3]) * eq(&ts[2..], &q[3..l.sl]) * eq_at(&q[l.sl..], (l.top() >> l.sl) - 1);
    let sample = sample_weight(&p, squares(z_s, l.mu).into_iter());
    let w = bits_weight(&delta, &rp, &p) + m[0] * vm + m[1] * place + m[2] * sample + terms;
    run.t.require(w * gp == run.claim, Check::Last)?;
    run.t.end(0)?;
    Ok((s.fresh_point(&q, &rx, &rs, E::ZERO), vm))
}

/// Verify(header, M', bytes, need). It returns the set indices.
pub fn verify(
    header: &Header,
    lists: &[Tied],
    (message, need): (&[u8], Need),
    bytes: &[u8],
    checks: &mut Checks,
) -> Checked<Vec<usize>> {
    ensure(header.version == Version::Level3 && is_message(message) && need.is_need(), Refusal::Unsupported)?;
    let n = header.weights.len();
    let [nu, ..] = Version::Level3.class(n);
    let (front, rest) = bytes.split_at_checked(1 + n.div_ceil(8)).ok_or(Refusal::Length)?;
    let most = if nu == 8 { 17_919 } else { 18_149 };
    ensure(rest.len().is_multiple_of(8) && rest.len() <= 8 * most, Refusal::Length)?;
    let indices = set_bits(&front[1..], n)?;
    need.test(header, &indices)?;
    let s = system(0x6b, Some(front[0]), Some(nu)).ok_or(Refusal::Proof(SYSTEM_BYTE))?;
    let words = words_of(rest);
    let (sent, proof) = words.split_at_checked(2064 + 172).ok_or(Refusal::Proof(ACCUMULATOR_WORDS))?;
    let terms = held(lists, &s)?;
    let accumulator = Accumulator::with_fixed(&sent[2064..], [s.stack[0], s.stack[1]], 19);
    let mut stmt = statement(&s.key(), &header.top, &header.salt, &accumulator);
    stmt.extend([&filled(&front[1..], nu)[..], &message_words(message), &sent[..2064]].concat());
    let (point, vm) = outer_proof(&s, (&header.id, &stmt), proof, checks)?;
    checks.require(terms.tab(&point) == vm, MATRIX_CLAIM)?;
    checks.require(terms.tab(&accumulator.point) == accumulator.value, ACCUMULATOR)?;
    Ok(indices)
}
