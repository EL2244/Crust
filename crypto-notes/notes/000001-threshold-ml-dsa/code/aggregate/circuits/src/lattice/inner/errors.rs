//! The round errors of a class (aggregate-inner-proof.md, section 11), in bits: one line for each round or
//! family of equal rounds. A round over F_hf with d roots costs d times the largest mass of a ChalF value.
//! Most rounds over E pay both groups' lists. R0 and the points of the digest and public links pay none.

use super::digest;
use super::digest::SPARE_LOG;
use super::key_table::Draw;
use super::system::InnerSystem;
use crate::boolean::field::E;
use crate::lattice::fq::DF;
use crate::lattice::fq::FW;
use crate::lattice::fq::Q;
use crate::outer::exponent::LIMB;
/// -log2 of the largest mass of a ChalF value over F_m.
pub(crate) fn eps_in(m: u32) -> f64 {
    let n = 2f64.powi(2 * LIMB as i32);
    DF as f64 * (n / (n / m as f64).ceil()).log2()
}
/// The lines of the ring check and of R0, each with its half's mass and its nonce.
fn ring_lines(s: &InnerSystem) -> Vec<(&'static str, f64)> {
    let (e0, e1) = (eps_in(Q), eps_in(crate::lattice::fq::P2));
    let f = |d0: f64, d1: f64| (e0 - d0.log2()).min(e1 - d1.log2());
    let g = |d: Draw| d.bits() as f64;
    let (nk, t, p) = (2f64.powi(s.p.log_keys as i32), &s.shape, &s.p);
    let pass = (p.queries as f64) * ((64.0 * nk - 1.0) / (8192.0 * p.cosets as f64)).log2();
    let query = -(2f64.powf(pass) + p.queries as f64 * 2f64.powf(-e1)).log2() + p.grind as f64;
    // Both sides of a link row stay below this bound: tau + q k with k below 2^KB, and a sum of at most
    // 4 N (2^23 - 1)(2^23 + 31), or 8 N (2^23 - 1)^2 in a row LA, which is below 2^59 up to 2^10 slots.
    let right = 2f64.powi((LIMB + crate::outer::exponent::kb(t.nkeys)) as i32);
    let wide = right.max(nk * (2f64.powi(48) + 2f64.powi(30)));
    // R0's other events: an eta that is zero, then R7's chi and chi' on the ranks, eta' on the words of both
    // halves, three more events, and the count s, whose power of chi starts after the spare slots.
    let small = (DF + 1 + (2 * FW - 1) + 3 + digest::SPARE) as f64;
    // The most roots in wr. Half 1 holds the digest's elements alone, whose factor wr^(K + 1) gives one root.
    let (d0, d1) = (crate::lattice::set::K + digest::ELEMENTS, digest::ELEMENTS);
    let r0 = wide
        + 2f64.powi(23)
        + 2.0 * nk
        + small
        + 2f64.powi(t.nclear.next_power_of_two().ilog2() as i32 + 1)
        + 2f64.powi(t.lr as i32 + 1);
    vec![
        ("wr with tf, in both halves", f(d0 as f64, d1 as f64) + g(Draw::Wr)),
        ("r (half 1, degree 511)", e1 - 511f64.log2() + g(Draw::R)),
        ("a round over slots, in both halves", f(3.0, 2.0) + g(Draw::Slot)),
        if p.keyless {
            ("phi (degree 10)", f(10.0, 10.0) + g(Draw::Phi))
        } else {
            ("phi (half 0, degree 17)", e0 - 17f64.log2() + g(Draw::Phi))
        },
        ("grinding, queries and mq", query),
        ("a round on the key table (half 1)", e1 - 2f64.log2() + g(Draw::Table)),
        ("R0, after its nonce", E::BITS as f64 - r0.log2() + g(Draw::r0(p.log_keys))),
        ("digest link: the point (tau, zeta)", E::BITS as f64 - (digest::LOG_LEN + SPARE_LOG) as f64),
    ]
}
/// -log2 of the sum of the charges 2^-b_i.
fn sum(b: &[f64]) -> f64 {
    let m = b.iter().cloned().fold(f64::INFINITY, f64::min);
    m - b.iter().map(|x| 2f64.powf(m - x)).sum::<f64>().log2()
}
/// The lines (label, bits) of a class: the rounds of sections 6 to 8, those of the ring check, the digest's
/// link, the unregistered slots' links where the class has them, and then the opening's.
pub fn lines(s: &InnerSystem) -> Vec<(String, f64)> {
    let (a, t, pp) = (s.p.log_keys as f64, &s.shape, &s.setup.params);
    let e = E::BITS as f64;
    let list: f64 = pp.group_codes().iter().map(|c| c.log_list).sum();
    // A round of degree d over E, charged both lists.
    let r = |d: f64| e - list - d.log2();
    let g1 = &pp.groups[1];
    let l1 = 2f64.powf(pp.group_codes()[1].log_list);
    let mut o: Vec<(String, f64)> = [
        ("samples of O2 and of O3 (each)", e - (l1 * (l1 - 1.0).max(1.0) / 2.0 * (g1.log_msg + g1.kappa + 6) as f64).log2()),
        ("one draw: the limb word's bit point (6), the check rows' point, lambda of the bases (5)", r(6.0 + t.ck.1.max(1) as f64 + 5.0)),
        ("R1 a round (degree 4)", r(4.0)),
        ("link: w, binary layers, the 27 rounds of twist and wiring, bot (degree at most 3, and the event 1 + tau + r = 0)", r(4.0)),
        ("link: twist (g, h), degree below 2^23", r(2f64.powi(23))),
        ("link: rounds of layers of arity 4 and of the group table (degree 4)", r(4.0)),
        ("link: combining challenges (at most 4 at once)", r(4.0)),
        ("rows: gamma tree (layers of arity 4) and rounds (degree at most 5 charged)", r(5.0)),
        ("cells: layers (degree at most 5)", r(5.0)),
        ("cells: twist (degree below 2^22)", r(2f64.powi(22))),
        ("cells: limb weights (degree below 33)", r(33.0)),
        ("rows: bases, fixed tree (layers of arity 4), bot, split, rank rounds (degree at most 4)", r(4.0)),
        ("zerocheck: skip round (degree 126)", r(127.0)),
        ("zerocheck: points and rounds", r(a + 8.0 + 4.0)),
        ("lincheck: batching and rounds", r(7.0)),
        ("closing rounds (degree 2) and lambda", r(2.0)),
        ("O1's sample, lists and digests", s.setup.security_bits()),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_string(), v))
    .collect();
    o.extend(ring_lines(s).into_iter().map(|(k, v)| (k.to_string(), v)));
    o.extend([
        (
            "digest link: zerocheck points and rounds with one more carried claim".to_string(),
            r(a + 8.0 + 5.0),
        ),
        ("digest link: lincheck batching with one more link".to_string(), r(8.0)),
    ]);
    if s.p.keyless {
        let (tl, ck) = (crate::boolean::wide::TL as f64, t.ck.1.max(1) as f64);
        let lines = [
            ("wide slots: zerocheck points and rounds with five carried claims", r(a + tl + 7.0)),
            ("wide slots: lincheck batching with four links", r(10.0)),
            (
                "wide slots: the draw of R4 and R5, with the half and lambda of six values",
                r(6.0 + ck + 1.0 + 6.0),
            ),
            (
                "public link: its point, with link 1's and R6's y",
                sum(&[r(1.0), e - 13.0, e - (crate::boolean::wide::ADDR as f64 + a)]),
            ),
        ];
        o.extend(lines.map(|(k, v)| (k.to_string(), v)))
    }
    o.extend(
        pp.soundness(crate::boolean::setup::MAX_CLAIMS)
            .into_iter()
            .map(|(k, v)| (format!("opening: {k}"), v)),
    );
    o
}
/// The weakest line.
pub fn min(s: &InnerSystem) -> f64 {
    lines(s).iter().map(|x| x.1).fold(f64::INFINITY, f64::min)
}
