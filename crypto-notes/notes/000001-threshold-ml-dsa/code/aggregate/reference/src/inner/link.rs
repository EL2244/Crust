//! The link, section 7: it ties the link rows of the arithmetic table to the bits of O1 and O2.
use super::opening::Claim;
use super::rounds::{Checked, Run, filled, require};
use crate::constants::Inner;
use crate::field::{E4, Field, K, eq, eq_at, eq_table, extend, squares};

/// A claim on O1's plane blocks, or the start's claim on all its words: slot point, word point and value.
pub struct Plane {
    /// The slot point.
    pub slot: Vec<E4>,
    /// The word point, on the low bits of a word's number in its slot: 10 (link 0), 9 (link 1) or 13 (start).
    pub word: Vec<E4>,
    /// The value.
    pub value: E4,
}

/// The claims that the link leaves.
pub struct Link {
    /// Link 0, on the plane block.
    pub plane: Plane,
    /// The bit point of link 0.
    pub plane_bit: Vec<E4>,
    /// The claim on O2.
    pub o2: Claim,
    /// gp and Gv, for R5.
    pub g: (Vec<E4>, E4),
    /// kp and Kv, for R5.
    pub k: (Vec<E4>, E4),
    /// The half of gp and kp.
    pub half: E4,
    /// The claim on omega: row point, column point, value.
    pub omega: (Vec<E4>, Vec<E4>, E4),
}

/// The square root of each coordinate.
pub fn roots(p: &mut [E4]) {
    for k in 0..p.len() {
        p[k] = p[k].sqrt();
    }
}

/// Steps 3 to 5: the twist folds the 25 Frobenius powers into one claim on omega and the plane roots.
/// It gives (pt, o2, pp, P0, Av).
fn twist(run: &mut Run, o1: &[E4], pr: &[E4]) -> Checked<([Vec<E4>; 3], E4, E4)> {
    let mut fv = run.tr.read_es(25)?;
    require(run.claim + E4::ONE == extend(&fv, o1), "link, step 3")?;
    let (g, h) = (run.tr.chal_e()?, run.tr.chal_e()?);
    let extra = h.frob(5) * fv[24];
    fv[5] += extra;
    run.claim = fv[23];
    for i in (0..23).rev() {
        run.claim = fv[i] + g * run.claim.sqrt();
    }
    let d = run.rising(2, 27)?;
    let pt = [d[5], d[4], d[3], d[2], d[1], d[0], d[6], d[7], d[8], d[9], d[10], d[11], d[12]];
    let o2 = [d[17], d[16], d[15], d[14], d[13]];
    let pp = [d[21], d[20], d[19], d[18], d[22], d[23], d[24], d[25], d[26]];
    let (p0, av) = (run.tr.read_e()?, run.tr.read_e()?);
    run.tr.boundary();
    // cs, g and pr step through cs_o, sqrt^o(g) and sqrt^o(pr). Position 24 takes the exponent 5.
    let (mut cs, mut g, mut pr, mut sum) = (E4::ONE, g, pr.to_vec(), E4::ZERO);
    for o in 0..24 {
        let at = cs * eq(&pr, &pt);
        sum += eq_at(&o2, o) * at;
        if o == 5 {
            sum += eq_at(&o2, 24) * h * at;
        }
        cs *= g;
        g = g.sqrt();
        roots(&mut pr);
    }
    require(run.claim == av * (p0 + E4::ONE) * sum, "link, step 5")?;
    Ok(([pt.to_vec(), o2.to_vec(), pp.to_vec()], p0, av))
}

/// Word coordinates of Bottom in the order (low, seg, side, half). At nu = 8 they are drawn with seg_0, seg_1 first.
fn in_order(word: &[E4], nu: usize) -> Vec<E4> {
    if nu == 8 { [&word[2..6], &word[..2], &word[6..]].concat() } else { word.to_vec() }
}

/// (1 + side) a + side (1 + low_(nu-6)) (1 + low_(nu-5)) b: side 1 fills a quarter of the words.
fn by_side(side: E4, low: &[E4], nu: usize, a: E4, b: E4) -> E4 {
    (E4::ONE + side) * a + side * eq_at(&low[nu - 6..nu - 4], 0) * b
}

/// Section 7, on the point xi'[..11] with its half and the values LL0 and NL0.
pub fn link(run: &mut Run, p: &Inner, xi: &[E4], half: E4, ll0: E4, nl0: E4) -> Checked<Link> {
    let nu = p.nu as usize;
    let w = run.tr.chal_e()?;
    run.claim = ll0 + w * (ll0 + nl0);
    let (row, pos) = run.dense(5, &xi[..6], &[&xi[6..10], &[w, xi[10], half]].concat())?;
    let ([pt, o2, pp], p0, av) = twist(run, &pos[..5], &[&row, &pos[5..12]].concat())?;
    // Step 6: tp is (nib: 4, low: nu - 4, seg: 4, side, half).
    run.claim = p0;
    let (row, tp) = run.dense(nu, &[&pt[..6], &pp[..4]].concat(), &[&pp[4..9], &pt[12..]].concat())?;
    let b = run.bottom(nu + 2, &row)?;
    let word = in_order(&b.word, nu);
    let (low, row) = (&word[..nu - 4], [&b.row, &word[nu - 4..nu]].concat());
    // Step 7.
    let (vl, vk) = (run.tr.read_e()?, run.tr.read_e()?);
    run.tr.boundary();
    require(b.value == by_side(word[nu], low, nu, vl, vk), "link, step 7")?;
    // Step 8: eq(tp, x) eq(rt, x) is a multiple of eq(tp', x), and the table does not depend on seg.
    let rt = [&b.rt[..4], &in_order(&b.rt[4..], nu)].concat();
    let (mut dn, mut q) = (E4::ONE, Vec::new());
    for k in 0..nu + 6 {
        let d = E4::ONE + tp[k] + rt[k];
        dn *= d;
        if k < nu || k >= nu + 4 {
            q.push(tp[k] * rt[k] * d.inverse());
        }
    }
    require(dn != E4::ZERO, "link, step 8: a zero divisor")?;
    run.claim = b.dv * dn.inverse();
    for i in 0..q.len() {
        q[i] = run.eq_r(4, q[i])?;
    }
    let x = run.tr.read_es(4)?;
    let mut product = E4::ONE;
    for i in 0..4 {
        product *= E4::ONE + b.rb[i] * x[i];
    }
    require(product == run.claim, "link, step 8: the product")?;
    let two = run.tr.chal_es(2)?;
    let (gv, kv) = (run.tr.read_e()?, run.tr.read_e()?);
    require(extend(&x, &two) == by_side(q[nu], &q[4..nu], nu, gv, kv), "link, step 8: the bases")?;
    // On O2 the low hc - nu coordinates of pi address rows, and the others columns (section 9).
    let (pi, split) = (&row[6..14], p.hc - nu);
    let o2_row = [&[word[nu + 1]], &low[..nu - 6], &row[..6], &pi[..split]].concat();
    Ok(Link {
        plane: Plane {
            slot: [&b.bit[2..6], low].concat(),
            word: [&row[4..6], &b.bit[..2], &row[8..14]].concat(),
            value: vl,
        },
        plane_bit: [&row[6..8], &row[..4]].concat(),
        o2: Claim { col: eq_table(&filled(&pi[split..], 7)), bit: eq_table(&b.bit), row: o2_row, value: vk },
        g: ([&two, &q[..nu]].concat(), gv),
        k: ([&two, &q[..nu - 2]].concat(), kv),
        half: q[nu + 1],
        omega: ([&o2, &pt[6..12]].concat(), pp, av),
    })
}

/// Link 1, drawn after R8: it ties the 107 entries of 96 digest words to the plane blocks of the spare slots.
pub fn link_one(run: &mut Run, nu: usize, digest: &[u64]) -> Checked<Plane> {
    let c = squares(run.tr.chal_e()?, 15);
    let (words, slots) = (eq_table(&c[..9]), eq_table(&c[9..]));
    let mut value = E4::ZERO;
    for entry in 0..107 {
        let (first, mut sum) = (if entry % 2 == 0 { 144 } else { 304 }, E4::ZERO);
        for y in 0..96 {
            sum += words[first + y].scale(K(digest[96 * entry + y]));
        }
        value += slots[entry / 2] * sum;
    }
    Ok(Plane { slot: filled(&c[9..], nu), word: c[..9].to_vec(), value })
}
