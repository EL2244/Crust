//! Prover side of the slot circuit of specs/aggregate-inner-proof.md, section 2.
//! It fills a slot's witness words: the carries, the units in the order that the selector gives,
//! and the SampleInBall words computed from the XOF stream.
//! It re-exports `circuits::boolean::slot`, so paths into this module reach both sides.
pub use circuits::boolean::slot::*;

use crate::boolean::circuit::*;
use crate::boolean::simd::*;

use rayon::prelude::*;

pub use masks::SlotOptions;

use crate::boolean::witness::fill_units;
/// Computes the SampleInBall words of eight slots into `out`, in the order of `Layout::ball_words`.
/// `xof[0]` gives the sign bits and `xof[1..]` the stream of `2^LW` bytes.
/// Bit `i` of the result is set when slot `i`'s stream ends before `TAU` bytes are accepted.
/// It panics unless `xof` holds `1 + 2^(LW - 3)` vectors and `out` holds at least `ball_len(LW)`.
#[inline(always)]
fn ball_values8<const LW: usize>(xof: &[V], out: &mut [V]) -> u8 {
    let (nw, hw) = (1usize << (LW - 3), 1usize << (LW - 4));
    let and = |a: V, b: V| _mm512_and_si512(a, b);
    let shl = |a: V, n: usize| _mm512_sll_epi64(a, _mm_cvtsi64_si128(n as i64));
    let shr = |a: V, n: usize| _mm512_srl_epi64(a, _mm_cvtsi64_si128(n as i64));
    let ones = splat(!0);
    let fill = |a: V, bit: usize| _mm512_srai_epi64::<63>(shl(a, 63 - bit));
    // In each lane, `prefix` sets bit t to the XOR of bits 0 to t of its input.
    let prefix = |a: V| {
        _mm512_unpacklo_epi64(
            _mm512_clmulepi64_epi128::<0x00>(a, ones),
            _mm512_clmulepi64_epi128::<0x01>(a, ones),
        )
    };
    out.fill(zero());
    let (p, r) = out.split_at_mut(9);
    let (d, r) = r.split_at_mut(nw);
    let (cw, r) = r.split_at_mut(nw);
    let (th, r) = r.split_at_mut(TH_WORDS);
    let (sw, r) = r.split_at_mut((LW - 1) * hw);
    let (jb, r) = r.split_at_mut(JB);
    let (eq, r) = r.split_at_mut(8 * BINS);
    let mut c = splat(TAU as u64 - 1);
    // `nb[m]` holds the complement of the 7-bit counter before byte `m` in bits 0 to 6.
    // Bit 7 repeats bit 6.
    let mut nb = [zero(); 256];
    for v in 0..nw {
        let (mut a, mut e) = (zero(), zero());
        for q in 0..8 {
            nb[8 * v + q] = xor3(c, ones, shl(and(c, splat(64)), 1));
            let b = and(shr(xof[1 + v], 8 * q), splat(255));
            let lo = and(c, splat(63));
            let car = _mm512_srli_epi64::<1>(xor3(_mm512_add_epi64(b, lo), b, lo));
            let acc = _mm512_ternarylogic_epi64::<0x02>(
                _mm512_srli_epi64::<7>(car),
                _mm512_srli_epi64::<6>(c),
                splat(1),
            );
            c = and(_mm512_sub_epi64(c, acc), splat(127));
            a = xor(a, shl(car, 8 * q));
            e = xor(e, shl(c, 8 * q));
        }
        cw[v] = a;
        d[v] = e;
    }
    // Word `part` of the mask whose bit x is set when x >= nb[m] mod 2^lev; a shift of 64 or more gives zero.
    let ge = |m: usize, lev: usize, part: usize| {
        let r = and(nb[m], splat((1 << lev) - 1));
        and(
            _mm512_sllv_epi64(ones, if part == 0 { r } else { _mm512_subs_epu8(r, splat(64)) }),
            splat(low(1 << lev)),
        )
    };
    let mut at = 0;
    for lev in (2..LW).rev() {
        for l in lev..LW {
            for blk in 0..1 << (LW - 1 - l) {
                for part in 0..=lev / 7 {
                    let a = at / 64 + part;
                    th[a] = xor(th[a], shl(ge((blk << (l + 1)) + (1 << l), lev, part), at % 64));
                }
                at += 1 << lev;
            }
        }
    }
    let mut x = [zero(); 32];
    x[..nw].copy_from_slice(&xof[1..]);
    for l in 0..LW {
        let dist = 1usize << l;
        let mut ctl = [zero(); 4];
        for blk in 0..1 << (LW - 1 - l) {
            let (s, m) = (blk << (l + 1), (blk << (l + 1)) + dist);
            for part in 0..=l / 7 {
                let a = s / 64 + part;
                ctl[a] = xor(ctl[a], shl(xor(ge(m, l, part), and(fill(nb[m], l), splat(low(dist)))), s % 64));
            }
        }
        let cb = |wd: usize| {
            _mm512_movm_epi8(_mm_cvtsi128_si64(_mm512_cvtepi64_epi8(shr(ctl[wd / 8], 8 * (wd % 8)))) as u64)
        };
        if l < 3 {
            let r = 8 * dist;
            for v in 0..hw {
                let t0 = and(xor(x[2 * v], shr(x[2 * v], r)), cb(2 * v));
                let t1 = and(xor(x[2 * v + 1], shr(x[2 * v + 1], r)), cb(2 * v + 1));
                x[2 * v] = xor3(x[2 * v], t0, shl(t0, r));
                let u = shl(t1, r);
                x[2 * v + 1] = xor3(x[2 * v + 1], t1, u);
                sw[hw * l + v] = xor(t0, u);
            }
        } else {
            for v in 0..hw {
                let (lo, h) = (lower_pos(l - 3, v), dist / 8);
                let t = and(xor(x[lo], x[lo + h]), cb(lo));
                x[lo] = xor(x[lo], t);
                x[lo + h] = xor(x[lo + h], t);
                if l < LW - 1 {
                    sw[hw * l + v] = t;
                }
            }
        }
    }
    jb.copy_from_slice(&x[nw - JB..nw]);
    jb[0] = and(jb[0], splat(!low(8 * JO)));
    let (s, mut sig, mut col) = (xof[0], zero(), zero());
    let sp = and(prefix(s), splat(low(TAU)));
    for t in 0..TAU {
        let (jw, jo) = (jb[(JO + t) / 8], 8 * ((JO + t) % 8));
        let (bin, o) = PLACE[t];
        let (m, bit) = (splat(low(t)), splat(1 << t));
        let j: [V; 8] = crate::boolean::arr::from_fn(|b| fill(jw, jo + b));
        let y: [V; 4] = crate::boolean::arr::from_fn(|i| {
            _mm512_ternarylogic_epi64::<0x02>(xor(p[2 * i], j[2 * i]), xor(p[2 * i + 1], j[2 * i + 1]), m)
        });
        let (u, v) = (and(y[0], y[1]), and(y[2], y[3]));
        let hit = and(u, v);
        sig = xor(sig, and(hit, xor(sig, fill(s, t))));
        let (q, g) = (prefix(hit), prefix(sig));
        if t > 0 {
            let e = &mut eq[8 * bin..8 * bin + 8];
            for (i, z) in [y[0], y[1], y[2], y[3], u, v, and(q, m), and(g, m)].into_iter().enumerate() {
                e[i] = xor(e[i], shl(z, o));
            }
        }
        sig = xor(sig, and(xor(g, sp), bit));
        col = xor(col, and(q, bit));
        let cl = fill(q, t);
        for b in 0..8 {
            let f = if ((I0 + t) >> b) & 1 == 1 {
                _mm512_or_si512(cl, j[b])
            } else {
                _mm512_andnot_si512(cl, j[b])
            };
            p[b] = xor(p[b], and(f, bit));
        }
    }
    p[8] = sig;
    r[0] = col;
    r[1] = sp;
    _mm512_cmpneq_epi64_mask(c, splat(127))
}
/// Fills each carry word from its J and M words; run it before the units.
/// It panics unless `w` fits its shape, there are at least as many J and M words as carries,
/// every carry, J and M word lies below `2^log_words`,
/// and the carry words differ from each other and from the J and M words.
pub(crate) fn fill_carries(l: &Layout, w: &mut Witness) {
    crate::boolean::shape::assert_fits(w);
    let k = l.carry.len();
    assert!(l.jw.len() >= k && l.mw.len() >= k, "{k} carries and {} J, {} M words", l.jw.len(), l.mw.len());
    let words = 1usize << w.log_words;
    let (reads, writes) = (l.jw[..k].iter().chain(&l.mw[..k]), &l.carry);
    assert!(
        reads.clone().chain(writes).all(|j| *j < words),
        "a carry, J or M word lies outside the witness's 2^{} words",
        w.log_words
    );
    let mut ws = writes.clone();
    ws.sort_unstable();
    ws.dedup();
    assert!(
        ws.len() == k && reads.clone().all(|j| ws.binary_search(j).is_err()),
        "the carry words must be distinct from each other and from the J and M words"
    );
    let (n, p, act) = (w.n, SyncPtr(w.data.as_mut_ptr()), w.active.min(1 << w.n));
    // SAFETY: the asserts keep every word below 2^log_words, so p + (j << n) + i with i < act <= 2^n lies in
    // w.data. Each task writes only its own carry column, which no task reads, so the tasks do not race.
    l.carry.par_iter().enumerate().for_each(|(g, c)| unsafe {
        let at = |j: usize| p.get().add(j << n);
        let (j, m, c) = (at(l.jw[g]), at(l.mw[g]), at(*c));
        for i in 0..act {
            let (j, m) = (!*j.add(i), *m.add(i));
            let g = m >> 1 & m >> 2 & N0;
            let c1 = j & (!(m ^ m >> 2) ^ g) & N0;
            let c2 = j >> 1 & c1;
            *c.add(i) = c1 | c2 << 1 | (j >> 2 & c2) << 2 | g << 3;
        }
    });
}
/// Fills the SampleInBall words from the XOF words; run it after the units.
/// Returns the active slots whose stream ends before SampleInBall accepts `TAU` bytes.
/// It panics unless `w` fits its shape, every XOF and SampleInBall word lies below `2^log_words`,
/// and the SampleInBall words differ from each other and from the XOF words.
pub fn fill_ball(l: &Layout, w: &mut Witness) -> Vec<usize> {
    crate::boolean::shape::assert_fits(w);
    let (n, p, act) = (w.n, SyncPtr(w.data.as_mut_ptr()), w.active);
    let words = l.ball_words();
    assert!(
        l.xof.iter().chain(&words).all(|j| *j < 1 << w.log_words),
        "an XOF or SampleInBall word lies outside the witness's 2^{} words",
        w.log_words
    );
    let mut ws = words.clone();
    ws.sort_unstable();
    ws.dedup();
    assert!(
        ws.len() == words.len() && l.xof.iter().all(|j| ws.binary_search(j).is_err()),
        "the SampleInBall words must be distinct from each other and from the XOF words"
    );
    // Only blocks that hold active slots are written, and `km` zeroes the inactive slots in a block.
    (0..act.div_ceil(8).min(1usize << (n - 3)))
        .into_par_iter()
        .with_min_len(8)
        // SAFETY: blk < 2^(n - 3) and every word is below 2^log_words (asserted), so each access lies in
        // w.data. Each access starts a multiple of eight words into the 64-byte aligned w.data, as the stream
        // store needs. A task writes only its own eight slots of the distinct SampleInBall words and reads
        // only XOF words, which no task writes; the fence follows its stores.
        .flat_map_iter(move |blk| unsafe {
            let at = |j: usize| p.get().add((j << n) + 8 * blk);
            let km = crate::boolean::witness::sel8(act, 8 * blk);
            let mut x = [zero(); 33];
            for (v, j) in x.iter_mut().zip(&l.xof) {
                *v = load(at(*j));
            }
            let mut o = [zero(); ball_len(8)];
            let bad = ball_values8::<8>(&x, &mut o);
            for (v, j) in o.iter().zip(&words) {
                _mm512_stream_si512(at(*j) as *mut _, _mm512_and_si512(*v, km));
            }
            _mm_sfence();
            (0..8).filter(move |i| (bad >> i) & 1 == 1 && 8 * blk + i < act).map(move |i| 8 * blk + i)
        })
        .collect()
}
/// Fills the carries and all units; returns, for each slot, whether its selector is set.
pub fn fill_first_units(c: &Circuit, l: &Layout, w: &mut Witness) -> Vec<bool> {
    fill_front(c, l, w, c.units.len())
}
/// Fills the SampleInBall words after `fill_first_units`, given its selector flags `two`. Returns the slots
/// that fail: those whose stream overflows, and selected slots whose counter in `l.d[15]` is short.
pub fn fill_last_units(l: &Layout, w: &mut Witness, two: &[bool]) -> Vec<usize> {
    fill_back(l, w, two)
}
/// Fills the carries, the selector column and units 0 up to `end`, with the copied state words between them.
/// Unit 1 runs once for each kind of slot present. Returns, for each slot, whether its selector is set.
fn fill_front(c: &Circuit, l: &Layout, w: &mut Witness, end: usize) -> Vec<bool> {
    fill_carries(l, w);
    let rows = 1usize << w.n;
    let (z, tu, pos, t_mu) = (l.sel, l.t_u, l.sel_pos, l.t_mu);
    let (shared, own) = (c.public_expr(pos).konst, w.by_slot.column(pos));
    let two: Vec<bool> = (0..rows).map(|i| shared ^ own.map_or(0, |x| x[i]) != 0).collect();
    let act = w.active.min(rows);
    for (i, x) in w.data[z << w.n..(z + 1) << w.n].iter_mut().enumerate() {
        *x = if i < act && two[i] { !0 } else { 0 }
    }
    // Slots fall into runs of equal selector, and each copy moves only the runs of its kind.
    let runs = |kind: bool| {
        let mut at = 0;
        two.chunk_by(|a, b| a == b).filter_map(move |x| {
            at += x.len();
            (x[0] == kind).then_some(at - x.len()..at)
        })
    };
    let copy = |w: &mut Witness, kind: bool, from: usize, to: usize| {
        let n = w.n;
        runs(kind)
            .for_each(|r| w.data.copy_within((from << n) + r.start..(from << n) + r.end, (to << n) + r.start))
    };
    fill_units(c, 0..1, w);
    if two[..act].contains(&true) {
        for q in 0..25 {
            copy(w, true, l.state(q, t_mu), l.tsel[q])
        }
        fill_units(c, 1..2, w);
    }
    for q in 0..8 {
        copy(w, true, l.state(q, tu), l.xmu[q]);
        copy(w, false, l.state(q, t_mu), l.xmu[q])
    }
    fill_units(c, 2..end, w);
    if two[..act].contains(&false) {
        for q in 0..25 {
            copy(w, false, l.state(q, l.t_xof), l.tsel[q])
        }
        fill_units(c, 1..2, w);
    }
    two
}
/// Fills the SampleInBall words and returns the failing slots, as `fill_last_units` describes.
fn fill_back(l: &Layout, w: &mut Witness, two: &[bool]) -> Vec<usize> {
    let mut bad = fill_ball(l, w);
    if two.iter().any(|x| *x) {
        let d = l.d[15];
        bad.extend((0..w.active.min(1 << w.n)).filter(|i| two[*i] && (w.get(d, *i) >> 56) & 0x7f != 0x7f));
        bad.sort();
        bad.dedup();
    }
    bad
}

pub use masks::fill_masks;

/// Number of vectors that `ball_values8` writes for a stream of `2^lw` bytes.
pub const fn ball_len(lw: usize) -> usize {
    9 + (2 << (lw - 3)) + TH_WORDS + ((lw - 1) << (lw - 4)) + JB + 8 * BINS + 2
}

pub mod expand;
pub mod masks;
