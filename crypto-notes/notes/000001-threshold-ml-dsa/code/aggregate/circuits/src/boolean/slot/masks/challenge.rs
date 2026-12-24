//! Decoding of the challenge c in the slot circuit (specs/aggregate-inner-proof.md, section 2).
//! It turns SampleInBall's bit-sliced positions and signs into the masks `pos` and `neg` of c,
//! at the bits that a `CTarget` names in block 62 of the plane block.
//! It builds one-hot words of each position's nibbles, sums their products in running words,
//! and ends with one linear row for each target word.
use super::*;

/// Takes bit `t` of an expression and spreads it: the result is `mask` where that bit is 1, else 0.
fn spread_expr(e: &X, t: usize, mask: u64) -> X {
    let mut out = if (e.0.konst >> t) & 1 == 1 { k(mask) } else { k(0) };
    for term in &e.0.terms {
        match *term {
            Term::Rot { word, mask: mm, rot } => {
                let b = (t + 64 - rot as usize) % 64;
                if (mm >> b) & 1 == 1 {
                    out ^= spread(word as usize, b, mask)
                }
            }
            Term::Spread { word, bit, mask: mm } => {
                if (mm >> t) & 1 == 1 {
                    out ^= spread(word as usize, bit as usize, mask)
                }
            }
        }
    }
    out.norm()
}
/// Tests that the bits `a`, `b` give `x = a + 2 b`, with `q` the word `a AND b`, on the bits of `on`.
fn onehot2(a: &X, b: &X, q: usize, x: usize, on: u64) -> X {
    match x {
        0 => k(on) ^ a.clone() ^ b.clone() ^ w(q),
        1 => a.clone() ^ w(q),
        2 => b.clone() ^ w(q),
        _ => w(q),
    }
    .mask(on)
}

/// Adds the rows that decode SampleInBall's output, from word `ball_out`, into the bits that `tgt` names.
/// Bit t of each input word is step t; the position's eight bit planes come first, then the signs.
pub(super) fn decode(cx: &mut Cx, tgt: CTarget, ball_out: usize) {
    let on = low(TAU);
    let p = |b: usize| w(ball_out + b);
    let s = w(ball_out + 8);
    // `hi[x + 4 y]` is one where bits 4, 5 of the position give x and bits 6, 7 give y, at each step.
    let f = cx.full(on);
    cx.def(f, p(4), p(5), k(0));
    let q45 = f.0;
    let f = cx.full(on);
    cx.def(f, p(6), p(7), k(0));
    let q67 = f.0;
    let o45: Vec<X> = (0..4).map(|x| onehot2(&p(4), &p(5), q45, x, on)).collect();
    let o67: Vec<X> = (0..4).map(|y| onehot2(&p(6), &p(7), q67, y, on)).collect();
    let mut hi = [usize::MAX; 16];
    for y in 0..3 {
        for x in 0..3 {
            let f = cx.full(on);
            hi[x + 4 * y] = f.0;
            cx.def(f, o45[x].clone(), o67[y].clone(), k(0));
        }
    }
    // One entry is hot at each step, so the fourth column and the fourth row follow as sums, with no AND.
    for y in 0..3 {
        let f = cx.full(on);
        hi[3 + 4 * y] = f.0;
        let e = (0..3).fold(o67[y].clone(), |a, x| a ^ w(hi[x + 4 * y]));
        cx.def(f, k(0), k(0), e);
    }
    for x in 0..4 {
        let f = cx.full(on);
        hi[x + 12] = f.0;
        let e = (0..3).fold(o45[x].clone(), |a, y| a ^ w(hi[x + 4 * y]));
        cx.def(f, k(0), k(0), e);
    }
    // The sign joins the low nibble: `o01s(x, sg)` is one where bits 0, 1 give x and the sign is sg.
    let f = cx.full(on);
    cx.def(f, p(0), p(1), k(0));
    let q01 = f.0;
    let f = cx.full(on);
    cx.def(f, p(2), p(3), k(0));
    let q23 = f.0;
    let o01: Vec<X> = (0..4).map(|x| onehot2(&p(0), &p(1), q01, x, on)).collect();
    let o23: Vec<X> = (0..4).map(|y| onehot2(&p(2), &p(3), q23, y, on)).collect();
    let mut s1: Vec<X> = (0..3)
        .map(|x| {
            let f = cx.full(on);
            cx.def(f, o01[x].clone(), s.clone(), k(0))
        })
        .collect();
    s1.push((0..3).fold(s.clone(), |a, x| a ^ s1[x].clone()));
    let o01s = |x: usize, sg: usize| {
        if sg == 1 { s1[x].clone() } else { o01[x].clone() ^ s1[x].clone() }
    };
    // Target words in order of first use, with their used bits and each bit's sign and coefficient.
    let mut tw: Vec<(usize, u64)> = vec![];
    let mut info: std::collections::BTreeMap<(usize, usize), (usize, usize)> = Default::default();
    for sg in 0..2 {
        for n in 0..256 {
            let (j, b) = tgt.at(sg, n);
            info.insert((j, b), (sg, n));
            match tw.iter_mut().find(|x| x.0 == j) {
                Some(x) => x.1 |= 1 << b,
                None => tw.push((j, 1 << b)),
            }
        }
    }
    // A shape is a set of used bits with each bit's sign and low nibble.
    // Target words of one shape share their rotations and their low-nibble words.
    type Shape = (u64, Vec<(usize, usize)>);
    let shape_of = |wj: usize, u: u64| -> Shape {
        (
            u,
            (0..64)
                .filter(|b| (u >> b) & 1 == 1)
                .map(|b| {
                    let (sg, n) = info[&(wj, b)];
                    (sg, n % 16)
                })
                .collect(),
        )
    };
    let mut shapes: Vec<(Shape, Vec<u32>, Vec<usize>)> = vec![];
    let mut lin: Option<(X, u64, Vec<usize>)> = None;
    for &(wj, u) in &tw {
        let sh = shape_of(wj, u);
        let si = match shapes.iter().position(|x| x.0 == sh) {
            Some(i) => i,
            None => {
                // Take up to four rotations whose copies of the used bits do not meet.
                // So one word serves the steps of a group, one step for each rotation.
                let mut rots = vec![0u32];
                let mut taken = u;
                for r in 1..64u32 {
                    if rots.len() == 4 {
                        break;
                    }
                    if u.rotate_left(r) & taken == 0 {
                        rots.push(r);
                        taken |= u.rotate_left(r);
                    }
                }
                let g = rots.len();
                // Each low-nibble word holds, at the rotated copies of the used bits, the test that the
                // step's sign and low nibble match that bit's. It takes one AND for each group of steps.
                let lo: Vec<usize> = (0..TAU.div_ceil(g))
                    .map(|grp| {
                        let (mut a, mut b, mut field) = (k(0), k(0), 0u64);
                        for (i, &r) in rots.iter().enumerate() {
                            let t = g * grp + i;
                            if t >= TAU {
                                break;
                            }
                            let mut mx = [[0u64; 2]; 4];
                            let mut my = [0u64; 4];
                            for (bb, &(sg, kk)) in (0..64).filter(|b| (u >> b) & 1 == 1).zip(&sh.1) {
                                let at = 1u64 << ((bb as u32 + r) % 64);
                                mx[kk % 4][sg] |= at;
                                my[kk / 4] |= at;
                                field |= at;
                            }
                            for x in 0..4 {
                                for sg in 0..2 {
                                    if mx[x][sg] != 0 {
                                        a ^= spread_expr(&o01s(x, sg), t, mx[x][sg]);
                                    }
                                }
                            }
                            for y in 0..4 {
                                if my[y] != 0 {
                                    b ^= spread_expr(&o23[y], t, my[y]);
                                }
                            }
                        }
                        let f = cx.full(field);
                        cx.def(f, a, b, k(0));
                        f.0
                    })
                    .collect();
                shapes.push((sh, rots, lo));
                shapes.len() - 1
            }
        };
        let (rots, lo) = (shapes[si].1.clone(), shapes[si].2.clone());
        let g = rots.len();
        // Split the used bits by the high nibble of their coefficient.
        let mut cls: std::collections::BTreeMap<usize, u64> = Default::default();
        for bb in (0..64).filter(|b| (u >> b) & 1 == 1) {
            *cls.entry(info[&(wj, bb)].1 / 16).or_default() |= 1 << bb;
        }
        // Running sums: each word adds the products of its group's steps to the one before, on all 64 bits.
        // Outside the group's bits the AND is zero.
        let mut prev: Option<usize> = None;
        for grp in 0..TAU.div_ceil(g) {
            let mut a = k(0);
            for (i, &r) in rots.iter().enumerate() {
                let t = g * grp + i;
                if t >= TAU {
                    break;
                }
                for (&h, m) in &cls {
                    a ^= spread(hi[h], t, m.rotate_left(r));
                }
            }
            let f = cx.full(!0);
            cx.def(f, a, w(lo[grp]), prev.map_or(k(0), w));
            prev = Some(f.0);
        }
        // The target word on its used bits is the last running sum folded back over the rotations.
        let last = prev.unwrap();
        let fold = rots.iter().fold(k(0), |e, &r| e ^ w(last).mask(u.rotate_left(r)).rot(-(r as i32)));
        // The row says that the target word equals the fold on its used bits.
        // Rows of several target words share one linear entry, each rotated into free bits.
        let e = w(wj).mask(u) ^ fold.clone();
        let di = cx.out.sums.len();
        cx.out.sums.push(Def {
            word: wj,
            field: u,
            rot: 0,
            a: WordExpr::constant(0),
            b: WordExpr::constant(0),
            r: fold.mask(u).0,
            entry: usize::MAX,
        });
        let fits = lin.as_ref().and_then(|(_, pm, _)| (0..64u32).find(|r| u.rotate_left(*r) & *pm == 0));
        match (lin.as_mut(), fits) {
            (Some((pe, pm, ds)), Some(r)) => {
                *pe ^= e.rot(r as i32);
                *pm |= u.rotate_left(r);
                ds.push(di);
            }
            _ => {
                flush_lin(cx, lin.take());
                lin = Some((e, u, vec![di]));
            }
        }
    }
    flush_lin(cx, lin.take());
}
/// Pushes one packed linear entry for the target rows in `p` and points their definitions at it.
fn flush_lin(cx: &mut Cx, p: Option<(X, u64, Vec<usize>)>) {
    if let Some((e, m, ds)) = p {
        let entry = cx.ands.0.len();
        cx.ands.push(k(0), k(0), e, m);
        for d in ds {
            cx.out.sums[d].entry = entry;
        }
    }
}
