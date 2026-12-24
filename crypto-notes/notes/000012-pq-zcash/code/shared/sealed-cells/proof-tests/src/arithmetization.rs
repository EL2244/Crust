//! Tests of the narrow block and of the glue.
use crate::copy;
use prover::{block::*, circuit::*, field::*, hash::*, prove::*, verify::verify};
use proving::bridge::Second;
use rayon::prelude::*;
use reference::block as model;

/// The number of constraints, and of those in which the prover's matrices differ from the model's.
pub fn block_differences() -> [usize; 2] {
    let m = mats();
    let differ = model::constraints().iter().enumerate().filter(|(r, forms)| (0..3).any(|k| {
        !m.col[k][m.ptr[k][*r] as usize..m.ptr[k][r + 1] as usize].iter().eq(forms[k].iter())
    }));
    [model::constraints().iter().filter(|f| f.iter().any(|x| !x.is_empty())).count(), differ.count()]
}
/// From the inputs of a call alone, propagation through the model fixes every other bit that a constraint reads,
/// and gives the output of the blake3 crate's compression and the adder's sum.
pub fn propagates(seed: u64) -> bool {
    let r = prg(&[seed, 2, 0, 0], 0, 24);
    let (mut z, mut known) = ([0; 256], [0; 256]);
    let upper = seed % 2;
    z[J_T] = r[0];
    z[J_LF] = r[1] & 0xff_0000_00ff | (1 | upper << 7) << CTL;
    z[J_M..J_CUR].copy_from_slice(&r[2..14]);
    (z[J_X], z[J_Y], z[J_CO]) = (r[14], r[15], r[16] & 2);
    for j in (J_T..J_CUR).chain([J_X, J_Y]) { known[j] = !0; }
    known[J_CO] = 2;
    let (z, known) = model::propagate(&z, &known);
    let o = compress64(z[J_K..J_K + 4].try_into().unwrap(), z[J_M..J_M + 8].try_into().unwrap(), z[J_T], z[J_LF] & 0xff_0000_00ff);
    let half = |w: &[u64]| -> Vec<u32> { w.iter().flat_map(|x| [*x as u32, (x >> 32) as u32]).collect() };
    let portable = reference::blake::compress(half(&z[J_K..J_K + 4])[..].try_into().unwrap(), half(&z[J_M..J_M + 8])[..].try_into().unwrap(),
        z[J_T], z[J_LF] as u8 as u32, (z[J_LF] >> 32) as u8 as u32);
    let sum = z[J_X] as u128 + z[J_Y] as u128 + (r[16] >> 1 & 1) as u128;
    let fixed = (0..J_T).chain(J_OUT..J_AUX).chain((J_CUR..J_OUT).filter(|_| upper == 1)).all(|j| known[j] == !0);
    fixed && model::broken(&z).is_empty() && z[J_OUT..J_OUT + 4] == o[0] && (upper == 0 || z[J_CUR..J_OUT] == o[1]) && half(&o.concat()) == portable
        && z[J_X] ^ z[J_Y] ^ z[J_C] == sum as u64 && z[J_CO] & 1 == (sum >> 64) as u64 && z[J_AND] == z[J_X] & z[J_Y]
}

/// The rows of the glue, and the public words, that a table breaks, by the second verifier's matrices.
pub fn violated(c: &Circuit, second: &Second, w: &Witness) -> usize {
    use reference::field::F as G;
    let (sh, n) = (&c.sh, 1 << c.sh.ng());
    let word = |column: u32| w.w[column as usize / 256 * sh.stride() + column as usize % 256];
    let mut v = vec![vec![G::ZERO; n]; NS];
    for e in second.matrices.entries() { v[e.matrix as usize][e.row as usize] += e.coefficient.scale(word(e.column)); }
    let glue = (0..n).filter(|&r| {
        (0..sh.lanes).any(|l| v[4 * l][r] * v[4 * l + 1][r] != v[4 * l + 2][r] || !v[4 * l + 3][r].is_zero())
            || (0..8).map(|i| v[S_DA + i][r] * v[S_DB + i][r]).sum::<G>() != v[S_DC][r]
    });
    let public = (0..8).filter(|i| word(sh.one() + *i as u32) != w.x[*i]);
    glue.count() + public.count()
}
/// The factors that the prover sends for the glue's products, recomputed from the table's words.
fn refactor(c: &Circuit, second: &Second, w: &mut Witness) {
    let (st, ln) = (c.sh.stride(), c.sh.lanes);
    w.ab.iter_mut().flatten().for_each(|e| *e = (F::ZERO, F::ZERO));
    for e in second.matrices.entries() {
        let (m, r, v) = (e.matrix as usize, e.row as usize, F(e.coefficient.0).mulk(w.w[e.column as usize / 256 * st + e.column as usize % 256]));
        let (lane, at, side) = if m >= S_DA { (ln, 8 * r + m % 8, (m >= S_DB) as usize) } else { (m / 4, r, m % 4) };
        if (m >= S_DA || m < S_DC) && side < 2 { let x = &mut w.ab[lane][at]; if side == 0 { x.0 += v } else { x.1 += v } }
    }
}
/// Changes one bit of a word that the glue or a block reads, lets the prover fill in the blocks and the factors anew, and
/// proves. Returns the number of changes, of those that break a constraint, of those among them that a verifier accepts,
/// and of the changes that give another valid table. A change to a word that a block computes is undone and not counted.
pub fn false_tables(c: &Circuit, second: &Second, w: &Witness, n: usize, seed: u64) -> [usize; 4] {
    let fill = |u: &mut Witness| for z in u.w.chunks_mut(c.sh.stride()).take(u.used).skip(c.sh.zb()) { trace(z, &mut [0; RW], &mut [0; RW]); };
    let mut w = copy(w);
    fill(&mut w);
    let entries = second.matrices.entries().count();
    let (sh, r) = (&c.sh, prg(&[seed, 3, 0, 0], 0, 2 * n));
    let seen: Vec<[bool; 2]> = (0..n).into_par_iter().filter_map(|i| {
        let e = second.matrices.entries().nth(r[2 * i] as usize % entries).unwrap();
        let (block, mut u) = (e.column as usize / 256, copy(&w));
        u.w[block * sh.stride() + e.column as usize % 256] ^= 1 << (r[2 * i + 1] % 64);
        fill(&mut u);
        if u.w == w.w { return None; }
        refactor(c, second, &mut u);
        let mut z = u.w[block * sh.stride()..][..sh.words()].to_vec();
        z.resize(256, 0);
        let broken = violated(c, second, &u) + model::broken(&z).len() > 0;
        let x = u.x;
        let p = prove_dbg(c, &c.vk, u, &[seed; 4], false, &mut Dbg::default()).unwrap();
        Some([broken, verify(c, &x, &p).0 || second.accepts(&x, &p)])
    }).collect();
    assert!(seen.iter().all(|s| s[0] || s[1]), "a valid table is refused");
    [seen.len(), seen.iter().filter(|s| s[0]).count(), seen.iter().filter(|s| s[0] && s[1]).count(), seen.iter().filter(|s| !s[0]).count()]
}

/// Changes one bit of any committed word after the blocks are filled in, inside the region if there is one.
/// Returns the number of changes, of those that break the block, the bit lane or the glue, of those among them that a
/// verifier accepts, and of the others that it accepts.
pub fn false_bits(c: &Circuit, second: &Second, w: &Witness, n: usize, seed: u64) -> [usize; 4] {
    let (sh, r, mut full) = (&c.sh, prg(&[seed, 4, 0, 0], 0, 3 * n), copy(w));
    let region = c.reg.as_ref().map_or(0..0, |q| q.base..q.base + q.nblk);
    for (b, z) in full.w.chunks_mut(sh.stride()).enumerate().take(w.used).skip(sh.zb()) { if !region.contains(&b) { trace(z, &mut [0; RW], &mut [0; RW]); } }
    let seen: Vec<[bool; 2]> = r.par_chunks(3).map(|r| {
        let place = c.reg.as_ref().map_or(256 * (sh.zb() + r[0] as usize % (w.used - sh.zb())) + r[1] as usize % sh.words(), |q| q.pos[r[0] as usize % q.pos.len()] as usize);
        let (at, mut u) = (|p: usize| p / 256 * sh.stride() + p % 256, copy(&full));
        u.w[at(place)] ^= 1 << (r[2] % 64);
        let bits = match &second.matrices.region {
            Some(text) => text.broken(|p| u.w[at(p)]).len(),
            None => model::broken(&(0..256).map(|j| if j < sh.words() { u.w[at(place / 256 * 256 + j)] } else { 0 }).collect::<Vec<_>>()).len(),
        };
        let mut d = Dbg { flip: Some(64 * at(place) as u64 + r[2] % 64), force: true, ..Default::default() };
        let p = prove_dbg(c, &c.vk, copy(w), &[seed; 4], false, &mut d).unwrap();
        [bits + violated(c, second, &u) > 0, verify(c, &w.x, &p).0 || second.accepts(&w.x, &p)]
    }).collect();
    [n, seen.iter().filter(|s| s[0]).count(), seen.iter().filter(|s| s[0] && s[1]).count(), seen.iter().filter(|s| !s[0] && s[1]).count()]
}

/// A Merkle node whose side is a free word. The side then moves the call's control word to any value, here
/// to another length, no flags and no IV. Returns whether a proof of a false root is accepted.
pub fn false_node(tested: bool) -> bool {
    let sh = Shape::parse(crate::sample::NARROW[0].1);
    let (key, leaf, sibling): (Dg, Dg, Dg) = ([1; 4], [2; 4], [3; 4]);
    let build = |mode, side: u64| {
        let mut c = Cx::new(mode, &sh);
        let (k, x, b) = (c.cd(&key), c.cd(&leaf), c.word(side));
        if tested { c.enforce(b.f(), b.f(), b.f()); }
        let (lf, e, m) = (c.ck(LF), c.ck(12).xor(&b.scale(60)), [leaf, sibling].concat());
        let inputs = std::array::from_fn(|i| if i < 4 { In::Wire(&k[i]) } else { In::New(m[i - 4]) });
        let out = c.compress(&Kv::default(), &lf, &inputs, Some((&x, e))).1;
        for i in 0..4 { c.public(1 + i, &out[i]); }
        c.finish()
    };
    let c = build(Mode::Setup, 0).1.unwrap();
    // the side that turns the control word into: length 1, no flags, constant bit off, left child selected
    let (honest, wanted) = (LF | 25 << CTL, 1 | 24 << CTL);
    let mut w = build(Mode::Witness, kmul(honest ^ wanted, kinv(kmul(60, 2 << CTL)))).0;
    let (st, first) = (sh.stride(), sh.zb());
    let z = &mut w.w[(first + 1) * st..][..st];
    assert_eq!(z[J_LF], wanted);
    trace(z, &mut [0; RW], &mut [0; RW]);
    let out: Dg = z[J_OUT..J_OUT + 4].try_into().unwrap();
    assert!(out != h3(0, &key, &leaf, &sibling) && out != h3(0, &key, &sibling, &leaf));
    w.x[1..5].copy_from_slice(&out);
    w.w[first * st + J_M + 1..][..4].copy_from_slice(&out);
    let x = w.x;
    verify(&c, &x, &prove_dbg(&c, &c.vk, w, &[1; 4], false, &mut Dbg::default()).unwrap()).0
}
