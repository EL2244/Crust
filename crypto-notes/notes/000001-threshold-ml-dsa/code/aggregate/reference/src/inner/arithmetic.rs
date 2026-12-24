//! The arithmetic table, section 6: R0 to R8 check the sums and products of the ring check in the exponent.
use super::link::{Link, link, roots};
use super::opening::{Claim, Sample, sample};
use super::rounds::{Bottom, Checked, Run, bits, filled, power, require};
use crate::constants::{Inner, Q, Q2};
use crate::field::{E4, Field, K, eq, eq_at, eq_table, extend, squares};

/// A claim on a wiring or on omega: the points R and C of section 10, and the value.
pub type Wiring = (Vec<E4>, Vec<E4>, E4);

/// What section 6 leaves.
pub struct Arithmetic {
    /// The sample of O3.
    pub sample: Sample,
    /// The claims of the link.
    pub link: Link,
    /// The six claims on O3: R6's two, R4, R8, R7's two.
    pub o3: Vec<Claim>,
    /// The claims on gamma, beta and alpha.
    pub wirings: [Wiring; 3],
}

/// The regions of O3.
const TAU: usize = 0;
const KP: usize = 1;
const EH: usize = 2;
const CLEAR: usize = 3;

/// A point with its half, the last coordinate, taken apart.
fn split(p: &[E4]) -> (&[E4], E4) {
    (&p[..p.len() - 1], p[p.len() - 1])
}

/// eq on one coordinate.
fn same(a: E4, b: E4) -> E4 {
    E4::ONE + a + b
}

/// A claim on O3 with region weights wg, word weights ww, the entry point en and the half y. Column (g, w, h) has the
/// number 64 + its rank among the 39 that are sent, and the others have no weight.
fn on_o3(p: &Inner, wg: &[E4], en: &[E4], ww: &[E4], y: E4, bit: Vec<E4>, value: E4) -> Claim {
    let en = filled(en, p.le);
    let mut col = vec![E4::ZERO; 64];
    for g in 0..4 {
        for w in 0..if g == TAU || g == EH { 5 } else { 8 } {
            for h in 0..if g == TAU || g == KP { 2 } else { 1 } {
                col.push(wg[g] * ww[w] * eq_at(&en[p.hc..], h));
            }
        }
    }
    col.resize(128, E4::ZERO);
    Claim { col, bit, row: [&[y], &en[..p.hc]].concat(), value }
}

/// The weights [g = g0] of Region(g0, ...).
fn region(g0: usize) -> [E4; 4] {
    let mut wg = [E4::ZERO; 4];
    wg[g0] = E4::ONE;
    wg
}

/// The bit weights X^l, under which 64 bits count as their word.
fn whole_word() -> Vec<E4> {
    let mut w = Vec::new();
    for l in 0..64 {
        w.push(E4::of(K(1 << l)));
    }
    w
}

/// Hor_g(x_0, ..., x_k) = x_0 + g Hor_g(x_1, ..., x_k)^2.
fn hor(g: E4, x: &[E4]) -> E4 {
    let mut h = E4::ZERO;
    for i in (0..x.len()).rev() {
        h = x[i] + g * h * h;
    }
    h
}

/// R1: one zerocheck of all row equations. It gives xi'^ and (LT, LL0, NL0, Rt, Rk).
fn r1(run: &mut Run, p: &Inner, xi: &[E4], eta0: E4) -> Checked<(Vec<E4>, Vec<E4>)> {
    run.claim = E4::ZERO;
    let x = run.rising(4, p.lr + 1)?;
    let v = run.tr.read_es(5)?;
    let el = eq_at(&x[11..p.lr], 0);
    let (ll, nl) = (el * v[1] + E4::ONE + el, el * v[2] + E4::ONE + el);
    let rows = v[0] + ll + E4::ONE + eq_at(&x[..p.lr], p.mult) * (eta0 + E4::ONE) + v[3] * v[4] * nl;
    require(run.claim == eq(xi, &x) * rows, "R1")?;
    Ok((x, v))
}

/// R2: rows open into cells. It gives pc^, u and the claim on gamma.
fn r2(run: &mut Run, p: &Inner, xi: &[E4], half: E4, lt: E4) -> Checked<(Vec<E4>, E4, Wiring)> {
    let (mc, len) = p.mc;
    let lm = run.tr.read_e()?;
    run.claim = lm;
    let (row, pos) = run.dense(5, &[&xi[..len], &[half]].concat(), &[])?;
    let lb = run.tr.chal_e()?;
    run.claim = lt + E4::ONE + eq_at(&xi[len..], mc >> len) * (lm + E4::ONE) + lb * (run.claim + E4::ONE);
    let pc = run.rising(2, p.lc + 1)?;
    let (wm, u) = (run.tr.read_e()?, run.tr.read_e()?);
    let mut w1 = block(xi, &pc[..p.lc], p.we, p.wec);
    if let Some(wkc) = p.wkc {
        w1 += block(xi, &pc[..p.lc], p.wk, wkc);
    }
    let weight = same(half, pc[p.lc]) * w1 + lb * same(row[len], pc[p.lc]) * wm;
    require(weight * u == run.claim, "R2")?;
    let gamma = (pc[..p.lc].to_vec(), [&row[..len], &pos].concat(), wm);
    Ok((pc, u, gamma))
}

/// blk((f, l), c0): row f + i of a block has the one cell c0 + i.
fn block(xi: &[E4], pc: &[E4], (f, l): (u64, usize), c0: u64) -> E4 {
    eq_at(&xi[l..], f >> l) * eq_at(&pc[l..], c0 >> l) * eq(&xi[..l], &pc[..l])
}

/// What R3 leaves: xp* and v for R5, and pa*, lp^, va and d_0 to d_63 for R4 and alpha.
struct R3 {
    xp: Vec<E4>,
    v: E4,
    pa: Vec<E4>,
    lp: Vec<E4>,
    va: E4,
    d: Vec<E4>,
}

/// R3: cells open into bits of exponents and Frobenius powers of bases, which the twist folds into one claim.
fn r3(run: &mut Run, p: &Inner, mut pr: Vec<E4>, u: E4) -> Checked<R3> {
    run.claim = u + E4::ONE;
    let mut pl = Vec::new();
    for n in [1, 2, 2, 2, 2] {
        run.eq_r_over(1 << n, &mut pl)?;
        run.eq_r_over(1 << n, &mut pr)?;
        pl.extend(run.end(n)?);
    }
    run.claim += E4::ONE;
    run.eq_r_over(2, &mut pl[..4])?;
    run.eq_r_over(2, &mut pr)?;
    let pa = [&pr, &pl[..4]].concat();
    let (b, mut us) = (run.tr.read_es(23)?, run.tr.read_es(23)?);
    let mut sum = E4::ZERO;
    for k in 0..23 {
        sum += eq_at(&pl[4..], k as u64) * b[k] * us[k];
    }
    require(sum == run.claim, "R3, the bits")?;
    let g = run.tr.chal_e()?;
    us.reverse();
    run.claim = hor(g, &us);
    let mut xp = run.falling(p.lc + 5)?;
    let v = run.tr.read_e()?;
    // With o = xp + 1, the factor o_k + pa_k is that of eq(xp, pa), and the root of xp + 1 is the root of xp, plus 1.
    let mut tw = vec![eq(&xp, &pa)];
    for _ in 0..22 {
        roots(&mut xp);
        tw.push(eq(&xp, &pa));
    }
    require(hor(g, &tw) * v.frob(22) == run.claim, "R3, the twist")?;
    let ml = run.tr.chal_e()?;
    run.claim = E4::ZERO;
    for k in (0..23).rev() {
        run.claim = run.claim * ml + b[k];
    }
    let lp = run.falling(p.le + 7)?;
    let (va, d) = (run.tr.read_e()?, run.tr.read_es(64)?);
    let mut limb = E4::ZERO;
    for k in (0..23).rev() {
        limb = limb * ml + d[k] + lp[0] * (d[k] + d[k + 32]);
    }
    require(same(pa[p.lc], lp[p.le + 6]) * va * limb == run.claim, "R3, the limbs")?;
    Ok(R3 { xp, v, pa, lp, va, d })
}

/// R4: the claim on O3 at the address point of the exponents.
fn r4(run: &mut Run, p: &Inner, r: &R3) -> Checked<Claim> {
    let pb = run.tr.chal_es(6)?;
    let (ww, en, wg) = (eq_table(&r.lp[1..4]), &r.lp[4..p.le + 4], eq_table(&r.lp[p.le + 4..p.le + 6]));
    Ok(on_o3(p, &wg, en, &ww, r.lp[p.le + 6], eq_table(&pb), extend(&r.d, &pb)))
}

/// R5: all claims on the bases V1 at one point. It gives px^, wb and uv.
fn r5(run: &mut Run, p: &Inner, xi: &[E4], rt: E4, rk: E4, l: &Link, r: &R3) -> Checked<(Vec<E4>, E4, E4)> {
    let ((xi, half), pk, lb) = (split(xi), run.tr.chal_es(3)?, run.tr.chal_e()?);
    let one = E4::ONE;
    let claims = [
        (xi, 0, half, rt + one),
        (xi, 1 << p.lr, half, rk + one),
        (&l.g.0[..], p.we.0, l.half, l.g.1 + one),
        (&l.k.0[..], p.wk.0, l.half, l.k.1 + one),
        (&pk[..2], p.ck.0, pk[2], E4::ZERO),
    ];
    run.claim = r.v;
    for i in 0..5 {
        run.claim += power(lb, i as u64 + 1) * claims[i].3;
    }
    let px = run.rising(2, p.lv + 1)?;
    let (wb, uv) = (run.tr.read_e()?, run.tr.read_e()?);
    let mut weight = same(r.xp[p.lc], px[p.lv]) * wb;
    for i in 0..5 {
        let (point, first, y, _) = claims[i];
        let n = [point, &bits(first, point.len(), p.lv)].concat();
        weight += power(lb, i as u64 + 1) * same(y, px[p.lv]) * eq(&n, &px[..p.lv]);
    }
    require(weight * uv == run.claim, "R5")?;
    Ok((px, wb, uv))
}

/// The table claim of R6, by its sum over all nibbles x = nibble + 16 (w' + 8 (g + ng hf)).
fn leaves_sum(p: &Inner, eta: &[E4], tp: &[E4], b: &Bottom) -> E4 {
    let (hb, ng) = (p.lr - p.lm, 1 << (p.lv - p.lm));
    // plain[i][e] is eta_i^(2^e), and carry[hf][i][e] is (eta_i^q_hf)^(2^e).
    let (mut plain, mut carry) = (Vec::new(), [Vec::new(), Vec::new()]);
    for i in 0..9 {
        plain.push(squares(eta[i], 24));
        carry[0].push(squares(power(eta[i], Q), p.kb));
        carry[1].push(squares(power(eta[i], Q2), p.kb));
    }
    let (et, er) = (eq_table(tp), eq_table(&b.rt));
    let mut sum = E4::ZERO;
    for x in 0..et.len() {
        let (w, g, hf) = ((x >> 4) % 8, (x >> 7) % ng, (x >> 7) / ng);
        let mut term = et[x] * er[x];
        for bit in 0..4 {
            let l = 4 * (x % 16) + bit;
            let mut lf = E4::ONE;
            if g >> hb == 1 {
                let (i, e) = ((64 * w + l) / 40, (64 * w + l) % 40);
                if i < 9 && e < p.kb {
                    lf = carry[hf][i][e];
                }
            } else if g < (2 << hb) + 8 {
                // Rt has the shift v = 0, and B_v the bases zb(v, i).
                let v = if g >> hb == 0 { 0 } else { g + 1 - (2 << hb) };
                let (i, e) = (2 * w + l / 32, l % 32);
                if i < 9 && e < 23 {
                    lf = if i + v < 9 { plain[i + v][e] } else { plain[i + v - 9][e + 1] };
                }
            }
            term *= E4::ONE + b.rb[bit] * lf;
        }
        sum += term;
    }
    sum
}

/// R6: bases open into bits of O3. It gives two claims on O3.
fn r6(run: &mut Run, p: &Inner, eta: &[E4], px: &[E4], uv: E4) -> Checked<[Claim; 2]> {
    let hb = p.lr - p.lm;
    run.claim = uv + E4::ONE;
    let (row, tp) = run.dense(7, &px[..p.lm], &px[p.lm..])?;
    let b = run.bottom(p.lv - p.lm + 4, &row)?;
    require(leaves_sum(p, eta, &tp, &b) == b.dv, "R6, the table claim")?;
    let (v, y) = (run.tr.read_es(3)?, run.tr.chal_e()?);
    let (ww, (pg, half)) = (eq_table(&b.word[..3]), split(&b.word[3..]));
    let mut shifts = E4::ZERO;
    for i in 0..8 {
        shifts += eq_at(pg, (2 << hb) + i);
    }
    require(
        v[0] * eq_at(&pg[hb..], 0) + v[1] * eq_at(&pg[hb..], 1) + v[2] * shifts == b.value,
        "R6, the regions",
    )?;
    let (e1, e2) = ([&b.row, &pg[..hb]].concat(), [&b.row[..], &bits(p.mult, p.lm, p.lr)].concat());
    let both = [E4::ONE, y, E4::ZERO, E4::ZERO];
    Ok([
        on_o3(p, &both, &e1, &ww, half, eq_table(&b.bit), v[0] + y * v[1]),
        on_o3(p, &region(TAU), &e2, &ww, half, eq_table(&b.bit), v[2]),
    ])
}

/// R7: the bitmap has weight s - 64, and EH copies e[j][0] to the key of rank j - 64. c is (chi, chi', eta').
fn r7(run: &mut Run, p: &Inner, c: &[E4], bitmap: &[u64], s: u64) -> Checked<[Claim; 2]> {
    let (nu, one, chi) = (p.nu as usize, E4::ONE, c[0]);
    // This test and the one on the weight bind a circuit. Here s is counted from the bitmap, so they always hold.
    require(s <= 1 << nu, "R7, the bits of s")?;
    let mut walk = vec![chi.frob(6)];
    for x in 0..1 << nu {
        walk.push(if (bitmap[x / 64] >> (x % 64)) & 1 == 1 { walk[x] * chi } else { walk[x] });
    }
    require(walk[1 << nu] == power(chi, s), "R7, the weight")?;
    run.claim = E4::ZERO;
    let pt = run.rising(2, nu)?;
    let (b, d) = (run.tr.read_e()?, run.tr.read_e()?);
    let e = eq_table(&pt);
    let (mut steps, mut unset, mut cr) = (E4::ZERO, E4::ZERO, E4::ZERO);
    let (mut chi_x, mut other_x) = (one, one);
    for x in 0..1 << nu {
        steps += e[x] * (walk[x] + walk[x + 1]);
        if (bitmap[x / 64] >> (x % 64)) & 1 == 0 {
            unset += e[x] * other_x;
        }
        if x >= 64 && (x as u64) < s {
            cr += e[x] * chi_x;
        }
        chi_x *= chi;
        other_x *= c[1];
    }
    let cl = (chi + one).inverse() * steps + c[1] * unset;
    require(cl * b + cr * d == run.claim, "R7")?;
    let (mut ww, y) = ([E4::ZERO; 8], power(c[2], 5));
    for w in 0..5 {
        ww[w] = power(c[2], w as u64);
    }
    let we = [&[E4::ZERO, E4::ZERO], &pt[..], &bits(p.we.0, p.we.1, p.lr)].concat();
    Ok([
        on_o3(p, &region(EH), &pt, &ww, y, whole_word(), b),
        on_o3(p, &region(TAU), &we, &ww, y, whole_word(), d),
    ])
}

/// R8: CLEAR is tied to the transcript.
fn r8(p: &Inner, zeta: &[E4], clear: &[Vec<u64>; 2]) -> Claim {
    let ((zeta, half), mut value) = (split(zeta), E4::ZERO);
    let e = eq_table(zeta);
    for hf in 0..2 {
        let mut sum = E4::ZERO;
        for j in 0..clear[hf].len() {
            sum += e[j].scale(K(clear[hf][j]));
        }
        value += eq_at(&[half], hf as u64) * sum;
    }
    on_o3(p, &region(CLEAR), &zeta[3..], &eq_table(&zeta[..3]), half, whole_word(), value)
}

/// A point on (cell, slot) without its half, which sits at lc: R = the four slot coordinates, then the cell's.
fn slot_first(point: &[E4], lc: usize) -> Vec<E4> {
    [&point[lc + 1..], &point[..lc]].concat()
}

/// Section 6: R0, then R1 to R8 in turn, with the link inside R1.
pub fn arithmetic(
    run: &mut Run,
    p: &Inner,
    bitmap: &[u64],
    s: u64,
    clear: &[Vec<u64>; 2],
) -> Checked<Arithmetic> {
    let sample = sample(run, p, 1)?;
    run.tr.grind(p.g0)?;
    let c = run.tr.chal_es(14)?;
    require(!c[..9].contains(&E4::ZERO) && c[9] != E4::ONE, "R0")?;
    let (zeta, xi) = (squares(c[12], 15), squares(c[13], p.lr + 1));
    let (xi, v) = r1(run, p, &xi, c[0])?;
    let link = link(run, p, &xi[..11], xi[p.lr], v[1], v[2])?;
    let (pc, u, gamma) = r2(run, p, &xi[..p.lr], xi[p.lr], v[0])?;
    let r = r3(run, p, pc, u)?;
    let c4 = r4(run, p, &r)?;
    let (px, wb, uv) = r5(run, p, &xi, v[3], v[4], &link, &r)?;
    let [c6a, c6b] = r6(run, p, &c[..9], &px, uv)?;
    let [c7a, c7b] = r7(run, p, &c[9..12], bitmap, s)?;
    let c8 = r8(p, &zeta, clear);
    let beta_column = [&px[p.lm..p.lm + 3], &px[..p.lm], &px[p.lm + 3..p.lv]].concat();
    let beta = (slot_first(&r.xp, p.lc), beta_column, wb);
    let alpha = (slot_first(&r.pa, p.lc), r.lp[..p.le + 6].to_vec(), r.va);
    Ok(Arithmetic { sample, link, o3: vec![c6a, c6b, c4, c8, c7a, c7b], wirings: [gamma, beta, alpha] })
}
