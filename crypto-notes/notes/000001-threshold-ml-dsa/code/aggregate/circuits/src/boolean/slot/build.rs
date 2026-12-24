//! Builds the slot circuit of specs/aggregate-inner-proof.md, section 2: its units and its generic rows.
//! The rows come in one fixed order, and the slot tables 8 and 9 depend on that order.
//! The units run the SHAKE256 calls for mu, for c-tilde and for SampleInBall's stream.
//! With `blocks`, units sit where the signature circuit of specs/unregistered-keys.md, section 4, puts them.
use super::*;

/// Returns the first step of unit `u`: `24 u`, or with `blocks` five units in each run of 128 steps.
fn start(blocks: bool, u: usize) -> usize {
    if blocks { 128 * (u / 5) + 24 * (u % 5) } else { 24 * u }
}
/// Absorbs `lanes`, a multiple of `RATE` long, as new units, one for each block, and returns the last round's
/// step. A block's input is the previous unit's last state XOR the block's lanes; the first block's input is
/// its lanes.
fn sponge(units: &mut Vec<Unit>, tl: usize, blocks: bool, lanes: Vec<X>) -> usize {
    assert!(lanes.len().is_multiple_of(RATE));
    for (b, blk) in lanes.chunks(RATE).enumerate() {
        let t0 = start(blocks, units.len());
        let input = core::array::from_fn(|l| {
            let prev = if b > 0 { w((l << tl) + units[units.len() - 1].t0 + 23) } else { k(0) };
            (if l < RATE { prev ^ blk[l].clone() } else { prev }).norm().0
        });
        units.push(Unit { t0, rc: RC.to_vec(), input });
    }
    units[units.len() - 1].t0 + 23
}
/// Applies SHAKE256 padding to a message of `len` bytes given as little-endian lanes.
fn pad(mut lanes: Vec<X>, len: usize) -> Vec<X> {
    let n = (len / (8 * RATE) + 1) * RATE;
    lanes.resize(n, k(0));
    lanes[len / 8] = lanes[len / 8].mask(low(8 * (len % 8))) ^ k(0x1f << (8 * (len % 8)));
    lanes[n - 1] ^= k(0x80 << 56);
    lanes
}

/// Builds the slot circuit for the message `m_prime` and returns it with the layout of its words.
/// With `blocks`, units are placed as in the signature circuit for unregistered keys.
pub(super) fn build(m_prime: &[u8], options: &SlotOptions, blocks: bool) -> (Circuit, Layout) {
    let holds_mu = options.holds_mu;
    assert!(!holds_mu || m_prime.is_empty(), "a slot that holds mu takes no M'");
    // A slot that holds mu has zero for the 27 message constants.
    let sel_words = if holds_mu { vec![0u64; 27] } else { select_words(m_prime) };
    let (mu_units, lw) = (2usize, 8usize);
    // Units: two for mu, the blocks of mu and w1Encode for c-tilde, and one for the stream.
    // Unit 1 serves either mu's second block or the stream.
    let ct_units = (64 + 8 * W1_LANES) / (8 * RATE) + 1;
    let slots = 24 * (mu_units + ct_units + 1);
    // Accepted byte t goes to stream position dest + t.
    let (nw, dest) = (1usize << (lw - 3), (1usize << lw) - TAU);
    let tl = 8.max((slots + 16).next_power_of_two().trailing_zeros() as usize);
    let (size, plane_base) = (1usize << tl, 28usize << tl);
    // With blocks the last 16 steps of lane 0 are not all free, so these words start lane 25.
    let ball_out = if blocks { 25 << tl } else { size - 16 };
    let busy =
        move |t: usize| (0..slots / 24).any(|u| (start(blocks, u)..start(blocks, u) + 24).contains(&t));
    // Free words: steps of lanes 0 to 24 outside units, then lanes 25 to 27, skipping the ball's output.
    let mut free = (0..25)
        .flat_map(move |l| (0..size).filter(move |t| !busy(*t)).map(move |t| (l << tl) + t))
        .chain(25 << tl..28 << tl)
        .filter(move |j| !(ball_out..ball_out + 16).contains(j));
    let mut aux: Vec<usize> = (ball_out..ball_out + 9).collect();
    let mut take = |n: usize| -> Vec<usize> {
        let v: Vec<usize> = free.by_ref().take(n).collect();
        assert_eq!(v.len(), n);
        aux.extend(&v);
        v
    };
    let tr: Vec<usize> = (0..8).map(|i| plane_base + TR_AT + i).collect();
    // The carry words lie outside the plane block.
    let carry = take(W1_LANES);
    let (d, cw, th, sw, jb, eq) =
        (take(nw), take(nw), take(TH_WORDS), take((lw - 1) * nw / 2), take(JB), take(8 * BINS));
    assert_eq!(TH_WORDS, th_addr(lw, 0, 0, 0).div_ceil(64));
    let (col, sp) = (take(1)[0], take(1)[0]);
    let (z, tsel, xmu) = (take(1)[0], take(25), take(8));
    let mut ands = Ands::default();
    // The selector equals the constant c1 of generic row 0: 0 AND 0 = selector XOR constant.
    ands.push(k(0), k(0), w(z) ^ k(sel_words[26]), !0);

    // These rows compute the lanes of w1 from the plane block's words and the carry words.
    // They also force k' = 0 where x = 1.
    let jw: Vec<usize> = (0..W1_LANES).map(|g| plane_base + plane_block::j_word(g)).collect();
    let mw: Vec<usize> = (0..W1_LANES).map(|g| plane_base + plane_block::m_word(g)).collect();
    let mut half: Option<(X, X)> = None;
    let w1x: Vec<X> = (0..W1_LANES)
        .map(|g| {
            let (j, m, c) = (w(jw[g]) ^ k(!0), w(mw[g]), w(carry[g]));
            let (x, xh) = (m.mask(2 * N0), c.mask(8 * N0));
            let cin = c.mask(7 * N0).rot(1) ^ m.mask(N0) ^ m.mask(4 * N0).rot(-2) ^ k(N0) ^ xh.rot(-3);
            ands.push(j.mask(7 * N0) ^ x.rot(2), cin.mask(7 * N0) ^ m.mask(4 * N0).rot(1), c.clone(), !0);
            let (a, b) = (x.rot(-1) ^ x, c.mask(4 * N0).rot(-2) ^ j.mask(8 * N0).rot(-2) ^ k(3 * N0));
            match half.take() {
                None => half = Some((a, b)),
                Some((a0, b0)) => ands.push(a0 ^ a.rot(2), b0 ^ b.rot(2), k(0), !0),
            }
            j ^ cin ^ xh.rot(-3) ^ xh.rot(-2) ^ xh.rot(-1) ^ xh
        })
        .collect();

    let mut units = vec![];
    let st = |l: usize, t: usize| (l << tl) + t;
    let t_mu = sponge(
        &mut units,
        tl,
        blocks,
        tr.iter().map(|j| w(*j)).chain(sel_words[..9].iter().map(|x| k(*x))).collect(),
    );
    units.push(Unit {
        t0: 24,
        rc: RC.to_vec(),
        input: core::array::from_fn(|l| {
            (w(tsel[l]) ^ k(if l < RATE { sel_words[9 + l] } else { 0 })).norm().0
        }),
    });
    let t_ct = sponge(
        &mut units,
        tl,
        blocks,
        pad(
            // A slot that holds mu has unit 2 read mu from words 0 to 7 of block 63, where tr stands
            // otherwise.
            (0..8).map(|l| if holds_mu { w(tr[l]) } else { w(xmu[l]) }).chain(w1x).collect(),
            64 + 8 * W1_LANES,
        ),
    );
    let t_xof =
        sponge(&mut units, tl, blocks, pad((0..CT_LANES).map(|l| w(st(l, t_ct))).collect(), 8 * CT_LANES));
    let mut xof: Vec<usize> = (0..RATE).map(|l| st(l, t_xof)).collect();
    let signs = xof[0];
    let tu = 24 + 23;
    xof.extend((0..16).map(|l| st(l, tu)));

    // Unit 1 reads unit 0's output when the selector is all ones (mu's second block), else the stream unit's.
    // Mu is unit 1's output when the selector is all ones, else unit 0's.
    for l in 0..25 {
        ands.push(w(z), w(st(l, t_xof)) ^ w(st(l, t_mu)), w(tsel[l]) ^ w(st(l, t_xof)), !0);
    }
    for l in 0..8 {
        ands.push(w(z), w(st(l, t_mu)) ^ w(st(l, tu)), w(xmu[l]) ^ w(st(l, t_mu)), !0);
    }
    // With two message blocks the stream must end within its first block: the counter after byte 127 is -1.
    ands.push(w(z), w(d[15]) ^ k(0x7f << 56), k(0), 0x7f << 56);

    // Acceptance: byte q of d holds TAU - 1 less the bytes accepted up to stream byte q, in 7-bit two's
    // complement.
    let dn = |v: usize| {
        if v < nw - 1 { w(d[v]).mask(0x7f * B0) } else { w(d[v]).mask((0x7f * B0) >> 8) ^ k(0x7f << 56) }
    };
    for v in 0..nw {
        let dp = dn(v).mask(!0 >> 8).rot(8)
            ^ if v == 0 { k(TAU as u64 - 1) } else { dn(v - 1).mask(0xff << 56).rot(8) };
        let cin = w(cw[v]).mask(0x7f * B0).rot(1);
        ands.push(w(xof[1 + v]) ^ cin.clone(), dp.mask(0x3f * B0) ^ cin.clone(), w(cw[v]) ^ cin, !0);
        let bw = dp.clone() ^ dn(v);
        ands.push(
            bw.mask(0x3f * B0) ^ w(cw[v]).mask(0x80 * B0).rot(-1) ^ k(0x40 * B0),
            dp ^ k(!0),
            bw.mask(0x7e * B0).rot(-1) ^ bw.mask(B0).rot(6),
            0x7f * B0,
        );
    }
    // Bit b of the counter before stream byte m, for m >= 1; bit 7 is the sign extension.
    let dbit = |m: usize, b: usize, mask: u64| spread(d[(m - 1) / 8], 8 * ((m - 1) % 8) + b.min(6), mask);
    // Thermometer tables: entry x of level lev is the carry out of x + d + 1 on lev bits.
    let mut tw: Vec<(X, X, X, u64)> = vec![Default::default(); th.len()];
    for l in 2..lw {
        for blk in 0..1 << (lw - 1 - l) {
            let m = (blk << (l + 1)) + (1 << l);
            for lev in 2..=l {
                let h = 1usize << (lev - 1);
                let prev = if lev == 2 {
                    dbit(m, 0, 1) ^ k(2)
                } else {
                    let p = th_addr(lw, l, blk, lev - 1);
                    w(th[p / 64]).mask(low(h) << (p % 64)).rot(-((p % 64) as i32))
                };
                // The lower half is d AND prev; the upper half is d OR prev, written with complements.
                for up in 0..2 {
                    let at = th_addr(lw, l, blk, lev) + up * h;
                    let (wd, o) = (at / 64, at % 64);
                    let mk = low(h) << o;
                    let not = k(if up == 1 { mk } else { 0 });
                    tw[wd].0 ^= dbit(m, lev - 1, mk) ^ not.clone();
                    tw[wd].1 ^= prev.rot(o as i32) ^ not.clone();
                    tw[wd].2 ^= w(th[wd]).mask(mk) ^ not;
                    tw[wd].3 |= mk;
                }
            }
        }
    }
    for (a, b, c, m) in tw {
        ands.push(a, b, c, m);
    }
    // Inverse butterfly on the stream bytes.
    let mut x: Vec<X> = xof[1..].iter().map(|j| w(*j)).collect();
    let hw = nw / 2;
    for l in 0..lw {
        let mut rows: Vec<(X, X, u64)> = vec![Default::default(); hw];
        let dist = 1usize << l;
        for s in 0..8 * hw {
            let p = lower_pos(l, s);
            let (v, by) = sw_slot(l, p);
            let mask = 0xffu64 << (8 * by);
            let (blk, o) = (s >> l, s & (dist - 1));
            let m = (blk << (l + 1)) + dist;
            if l == lw - 1 && p + dist < dest {
                continue;
            }
            rows[v].0 ^= dbit(m, l, mask)
                ^ k(mask)
                ^ match l {
                    0 => k(mask),
                    1 => {
                        if o == 0 {
                            dbit(m, 0, mask)
                        } else {
                            k(mask)
                        }
                    }
                    _ => {
                        let a = th_addr(lw, l, blk, l) + o;
                        spread(th[a / 64], a % 64, mask)
                    }
                };
            rows[v].2 |= mask;
        }
        if l < 3 {
            let lm = (0..8).filter(|b| (b >> l) & 1 == 0).fold(0u64, |a, b| a | 0xff << (8 * b));
            let r = 8 * dist as i32;
            for v in 0..hw {
                let df = |e: &X| (e.clone() ^ e.rot(-r)).mask(lm);
                rows[v].1 = df(&x[2 * v]) ^ df(&x[2 * v + 1]).rot(r);
                let t = w(sw[hw * l + v]);
                ands.push(rows[v].0.clone(), rows[v].1.clone(), t.clone(), !0);
                x[2 * v] ^= t.mask(lm) ^ t.mask(lm).rot(r);
                x[2 * v + 1] ^= t.mask(!lm) ^ t.mask(!lm).rot(-r);
            }
        } else {
            let h = dist / 8;
            for v in 0..hw {
                let lo = lower_pos(l - 3, v);
                let df = x[lo].clone() ^ x[lo + h].clone();
                if l < lw - 1 {
                    let t = w(sw[hw * l + v]);
                    ands.push(rows[v].0.clone(), df, t.clone(), !0);
                    x[lo] ^= t.clone();
                    x[lo + h] ^= t;
                } else if v + JB >= hw {
                    ands.push(rows[v].0.clone(), df, w(jb[v + JB - hw]) ^ x[lo + h].clone(), rows[v].2);
                }
            }
        }
    }
    let jbit = |t: usize, b: usize, mask: u64| {
        let p = JO + t;
        spread(jb[p / 8], 8 * (p % 8) + b, mask)
    };
    // Floyd form of the shuffle: position e holds j_e, or I0 + e on a collision.
    for b in 0..8 {
        let ib = (0..TAU).fold(0u64, |a, t| a | ((((I0 + t) >> b) & 1) as u64) << t);
        let jp = (0..TAU).fold(k(ib), |a, t| a ^ jbit(t, b, 1 << t));
        ands.push(w(col) ^ k(!0), jp, w(ball_out + b) ^ k(ib), low(TAU));
    }
    let e = |lev: usize, bin: usize| eq[8 * bin + lev];
    let top = |lev: usize, t: usize, mask: u64| {
        let (bin, o) = PLACE[t];
        spread(e(lev, bin), o + t - 1, mask)
    };
    // Signs of entries 0 to t after step t, at offset 0, from the prefix parities in level 7.
    let sigma = |t: usize| {
        let s = spread(sp, t, 1 << t);
        if t == 0 {
            s
        } else {
            let (bin, o) = PLACE[t];
            let g = w(e(7, bin)).mask(low(t) << o).rot(-(o as i32));
            g.rot(1) ^ g ^ s
        }
    };
    for bin in 0..BINS {
        let steps: Vec<usize> = (1..TAU).filter(|t| PLACE[*t].0 == bin).collect();
        let m = steps.iter().fold(0, |a, t| a | low(*t) << PLACE[*t].1);
        let same = |b: usize| {
            steps.iter().fold(k(!0), |a, t| {
                let o = PLACE[*t].1;
                a ^ w(ball_out + b).mask(low(*t)).rot(o as i32) ^ jbit(*t, b, low(*t) << o)
            })
        };
        let inner = steps.iter().fold(0, |a, t| a | low(*t - 1) << PLACE[*t].1);
        let diff = |lev: usize| w(e(lev, bin)) ^ w(e(lev, bin)).mask(inner).rot(1);
        for i in 0..4 {
            ands.push(same(2 * i), same(2 * i + 1), w(e(i, bin)), m);
        }
        ands.push(w(e(0, bin)), w(e(1, bin)), w(e(4, bin)), m);
        ands.push(w(e(2, bin)), w(e(3, bin)), w(e(5, bin)), m);
        ands.push(w(e(4, bin)), w(e(5, bin)), diff(6), m);
        let old = steps.iter().fold(k(0), |a, t| a ^ sigma(*t - 1).rot(PLACE[*t].1 as i32));
        let s = steps.iter().fold(k(0), |a, t| a ^ spread(signs, *t, low(*t) << PLACE[*t].1));
        ands.push(diff(6), old.clone() ^ s, old ^ diff(7), m);
    }
    ands.linear((1..TAU).fold(w(col), |a, t| a ^ top(6, t, 1 << t)), TAU);
    ands.linear(w(sp) ^ w(sp).mask(low(TAU - 1)).rot(1) ^ w(signs), TAU);
    ands.linear(w(ball_out + 8) ^ sigma(TAU - 1), TAU);
    let masks = build_masks(options, ball_out, &mut ands, &mut take);

    // Generic rows take the AND rows two at a time.
    let mut it = ands.0.into_iter().map(|(a, b, c, _)| (a.norm().0, b.norm().0, c.norm().0));
    let mut gen_rows = vec![];
    while let Some((a1, b1, c1)) = it.next() {
        let (a2, b2, c2) = it.next().unwrap_or_default();
        gen_rows.push(GenRow { a1, b1, c1, a2, b2, c2 });
    }
    // The committed words: unit steps, the auxiliary words and the plane block, merged into ranges.
    let mut all: Vec<usize> = (0..25)
        .flat_map(|l| (0..size).filter(move |t| busy(*t)).map(move |t| (l << tl) + t))
        .chain(aux.iter().copied())
        .collect();
    all.extend(plane_base..plane_base + plane_block::WORDS);
    all.sort();
    let mut used: Vec<(usize, usize)> = vec![];
    for j in all {
        match used.last_mut() {
            Some(r) if r.1 == j => r.1 += 1,
            _ => used.push((j, j + 1)),
        }
    }
    let sel_pos = (units.len(), 2);
    (
        Circuit { tl, units, gen_rows, used },
        Layout {
            tl,
            plane_base,
            tr,
            carry,
            ball_out,
            t_mu,
            t_ct,
            t_xof,
            xof,
            d,
            cw,
            th,
            sw,
            jb,
            eq,
            col,
            sp,
            sel: z,
            sel_pos,
            tsel,
            xmu,
            t_u: tu,
            masks,
            jw,
            mw,
            holds_mu,
        },
    )
}
