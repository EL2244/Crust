//! Checks in the slot circuit that the hint has at most `omega` ones (specs/aggregate-inner-proof.md, section
//! 2). A carry-save tree counts the hint bits at each bit position of packed lanes. Adders then fold each
//! lane's counts in halves into one binary count. A borrow chain against `omega` ends in a row that requires
//! the borrow to be zero.
use super::*;

/// Sums with more terms than this are committed as a linear row, so that expressions stay short.
const SUM_TERMS: usize = 24;
/// Returns `e` as it is if it is short, else a committed word that equals it.
fn commit(cx: &mut Cx<'_>, e: X) -> X {
    if e.0.terms.len() <= SUM_TERMS {
        e
    } else {
        let f = cx.full(!0);
        cx.def(f, k(0), k(0), e)
    }
}
/// Adds the rows that require the weight of the hint bits in `h.words` to be at most `h.omega`.
pub(super) fn count(cx: &mut Cx, h: &HintSrc) {
    // Pack the masked source words into 64-bit lanes, each rotated so that no two share a bit.
    let mut lanes: Vec<(X, u64)> = vec![];
    for &(j, m) in &h.words {
        let placed = lanes.iter_mut().find_map(|(e, used)| {
            (0..64u32).find(|r| m.rotate_left(*r) & *used == 0).map(|r| {
                *e ^= w(j).mask(m).rot(r as i32);
                *used |= m.rotate_left(r);
            })
        });
        if placed.is_none() {
            lanes.push((w(j).mask(m), m));
        }
    }
    // Carry-save tree: `col[wt]` holds lanes whose bits have weight 2^wt.
    // The carry of three lanes is their majority, and the sum is their XOR.
    let mut col: Vec<std::collections::VecDeque<X>> = vec![lanes.into_iter().map(|x| x.0).collect()];
    let mut wt = 0;
    while wt < col.len() {
        while col[wt].len() >= 2 {
            if col.len() == wt + 1 {
                col.push(Default::default())
            }
            if col[wt].len() >= 3 {
                let (a, b, c) = (
                    col[wt].pop_front().unwrap(),
                    col[wt].pop_front().unwrap(),
                    col[wt].pop_front().unwrap(),
                );
                let f = cx.full(!0);
                let cy = cx.def(f, a.clone() ^ c.clone(), b.clone() ^ c.clone(), c.clone());
                col[wt + 1].push_back(cy);
                let sm = commit(cx, a ^ b ^ c);
                col[wt].push_back(sm);
            } else {
                let (a, b) = (col[wt].pop_front().unwrap(), col[wt].pop_front().unwrap());
                let f = cx.full(!0);
                let cy = cx.def(f, a.clone(), b.clone(), k(0));
                col[wt + 1].push_back(cy);
                let sm = commit(cx, a ^ b);
                col[wt].push_back(sm);
            }
        }
        wt += 1;
    }
    // Bit p of `num[wt]` is bit wt of the count at bit position p.
    let mut num: Vec<X> = col.into_iter().map(|mut c| c.pop_front().unwrap_or_default()).collect();
    // Fold each lane in halves with ripple-carry adders, until `num[i]` is bit i of the weight, in bit 0.
    let mut width = 64usize;
    while width > 1 {
        let hf = width / 2;
        let lm = low(hf);
        let av: Vec<X> = num.iter().map(|x| x.mask(lm)).collect();
        let bv: Vec<X> = num.iter().map(|x| x.mask(lm << hf).rot(-(hf as i32))).collect();
        let mut out = vec![];
        let mut carry: Option<X> = None;
        for i in 0..num.len() {
            let (a, b) = (av[i].clone(), bv[i].clone());
            let (sm, cy) = match carry.take() {
                None => {
                    let f = cx.bits(hf);
                    let cy = cx.def_p(f, a.clone(), b.clone(), k(0));
                    (a ^ b, cy)
                }
                Some(c) => {
                    let f = cx.bits(hf);
                    let cy = cx.def_p(f, a.clone() ^ c.clone(), b.clone() ^ c.clone(), c.clone());
                    (a ^ b ^ c, cy)
                }
            };
            let f = cx.bits(hf);
            out.push(cx.def_p(f, k(0), k(0), sm));
            carry = Some(cy);
        }
        out.push(carry.unwrap());
        num = out;
        width = hf;
    }
    // Borrow chain of `omega - weight`; the weight is at most `omega` exactly if the last borrow is zero.
    // `None` stands for a borrow of zero.
    let mut borrow: Option<X> = None;
    for (i, x) in num.iter().enumerate() {
        let om = (h.omega >> i) & 1 == 1;
        // Where bit i of `omega` is 1, the borrow out is x AND b; where it is 0, it is x OR b, as NOT(NOT x
        // AND NOT b).
        borrow = match borrow.take() {
            None => {
                if om {
                    None
                } else {
                    Some(x.clone())
                }
            }
            Some(b) => {
                let f = cx.bits(1);
                Some(if om {
                    cx.def_p(f, x.clone(), b, k(0))
                } else {
                    cx.def_p(f, x.clone() ^ k(1), b ^ k(1), k(1))
                })
            }
        };
    }
    cx.flush();
    assert!(h.omega >> num.len() == 0, "omega above the largest count");
    // This row requires the final borrow to be zero.
    cx.ands.push(
        k(0),
        k(0),
        borrow.expect("omega at or above every count: weight <= omega would check nothing"),
        1,
    );
}
