//! The ring check as the verifier runs it (aggregate-inner-proof.md, section 5), generic over the context. It
//! reads and absorbs the prover's words, draws the challenges, derives the key table's query positions from
//! squeezed words, climbs each opening to the statement's cap, and returns each half's clear items as wires,
//! in transcript order, for the CLEAR region of the arithmetic table. It does no arithmetic in F_hf: the four
//! checks are rows of the arithmetic table (section 6).

use crate::lattice::fq::DF;
use crate::lattice::fq::FW;
use crate::lattice::inner::key_table::Draw;
use crate::lattice::inner::key_table::KeyTableParams;
use crate::lattice::inner::key_table::node_tag;
use crate::lattice::inner::key_table::row_tag;
use crate::lattice::inner::ring_check::HB;
use crate::outer::context::Ctx;
use crate::outer::hash::SQ;
use crate::outer::keccak::HW;
use crate::outer::opening::climb_path;
use crate::outer::opening::select_cap;
use crate::outer::transcript::Verifier;

/// The clear items of a half as wires, in transcript order.
pub type Items<V> = Vec<Vec<V>>;

/// ChalF: DF squeezed words, at most SQ at a time from one buffer.
fn chal_f<C: Ctx>(c: &mut C, tr: &mut Verifier<C>) -> Vec<C::V> {
    let mut o = Vec::with_capacity(DF);
    while o.len() < DF {
        let k = (DF - o.len()).min(SQ);
        o.extend(tr.squeeze(c, k));
    }
    o
}
/// Grind before a draw, at the bits of the draw's nonce (Draw::bits). At 0 bits the transcript holds no
/// nonce.
pub fn grind<C: Ctx>(c: &mut C, tr: &mut Verifier<C>, d: Draw) {
    tr.grind(c, d.bits() as usize)
}
/// ReadF: FW words.
fn read_f<C: Ctx>(c: &mut C, tr: &mut Verifier<C>) -> Vec<C::V> {
    tr.read_ks(c, FW)
}

/// The ring check, which returns the clear items of each half from one transcript. Both(a, b) reads a values
/// for half 0, runs Boundary, then reads b values for half 1, whose other a - b values are zero. read_fold
/// reads Sample(O2) at its place in the transcript.
pub fn verify<C: Ctx>(
    c: &mut C,
    tr: &mut Verifier<C>,
    p: &KeyTableParams,
    s_bits: &[C::V],
    cap: &[[C::V; HW]],
    read_fold: impl FnOnce(&mut C, &mut Verifier<C>),
) -> [Items<C::V>; 2] {
    let (n, lw, per) = (p.log_keys, [0, 1].map(|h| p.half_words(h).len()), p.open_words());
    assert!(p.valid() && s_bits.len() == n + 1 && cap.len() == 1 << p.cap_log);
    let mut cl = [vec![], vec![]];
    let both = |cl: &mut [Items<C::V>; 2], w: Vec<C::V>| {
        cl[1].push(w.clone());
        cl[0].push(w);
    };
    let read = |c: &mut C, tr: &mut Verifier<C>, cl: &mut [Items<C::V>; 2], a: usize, b: usize| {
        for _ in 0..a {
            let x = read_f(c, tr);
            cl[0].push(x)
        }
        tr.boundary(c);
        for i in 0..a {
            let x = if i < b { read_f(c, tr) } else { vec![c.zero(); FW] };
            cl[1].push(x)
        }
    };
    // The n + 1 bits of s, top bit first, each in word 0 of five.
    for b in s_bits.iter().rev() {
        let mut w = vec![b.clone()];
        w.resize(FW, c.zero());
        both(&mut cl, w);
    }
    grind(c, tr, Draw::Wr);
    let x = chal_f(c, tr);
    both(&mut cl, x);
    c.each("ring check point", n, |c, _| {
        let x = chal_f(c, tr);
        both(&mut cl, x);
    });
    read(c, tr, &mut cl, 256, 256);
    grind(c, tr, Draw::R);
    let x = chal_f(c, tr);
    both(&mut cl, x);
    c.each("ring check round", n, |c, _| {
        read(c, tr, &mut cl, 3, 2);
        grind(c, tr, Draw::Slot);
        let x = chal_f(c, tr);
        both(&mut cl, x);
    });
    read(c, tr, &mut cl, p.vals(), crate::lattice::inner::ring_check::DIGITS);
    grind(c, tr, Draw::Phi);
    let x = chal_f(c, tr);
    both(&mut cl, x);
    read_fold(c, tr);
    // Grind(gk), then the query words: for f from cap down to 0 with bit f of t set, 2^f words.
    tr.grind(c, p.grind as usize);
    let (kb, depth, rc) = (p.lnc(), p.depth(), 13 - p.cap_log);
    let mut qs: Vec<(usize, usize, C::V)> = Vec::new();
    for f in (0..=p.cap_log).rev() {
        if p.queries >> f & 1 == 1 {
            for j in 0..1usize << f {
                let w = tr.chal_k(c);
                qs.push((f, j, w));
            }
        }
    }
    let x = chal_f(c, tr);
    both(&mut cl, x);
    let (lv, dl, dn) = (c.ck(row_tag(p) & 0xffff_ffff), row_tag(p) >> 32, node_tag(p) >> 32);
    let es: Vec<usize> = p.steps().iter().map(|st| st.1).collect();
    let top = depth - p.cap_log;
    let mut opened: Vec<Vec<C::V>> = Vec::with_capacity(qs.len());
    // The tree of the pair table has a salt of its own (unregistered-keys.md, section 2).
    let own = c.salt().cloned().filter(|_| p.keyless);
    if own.is_some() {
        c.set_salt(crate::lattice::inner::key_table::table_salt().map(|x| c.ck(x)))
    }
    for f0 in (0..=p.cap_log).rev() {
        let sub: Vec<(usize, usize, C::V)> = qs.iter().filter(|x| x.0 == f0).cloned().collect();
        if sub.is_empty() {
            continue;
        }
        opened.extend(c.each("key table query", sub.len(), |c, q| {
            let (f, j, w) = (sub[q].0, sub[q].1, sub[q].2.clone());
            let hints = tr.hints(per);
            let wv = (c.valk(&w)) as usize;
            // The query's position (k, y) from its word.
            let y = (j << (13 - f)) | (wv & ((1 << (13 - f)) - 1));
            let k = (wv >> 16) & (p.cosets - 1);
            let x = p.index(k, y);
            let (words, bits, cur) =
                climb_path(c, &lv, [dl, dn], lw[0] + lw[1], &es, x, &hints, |_, _, _| {});
            let sc = p.cap_log - f;
            let cb = select_cap(c, &cap[j << sc..(j + 1) << sc], x >> top & ((1 << sc) - 1), &cur);
            // The bits of the word that the position uses equal the path's bits and the cap's index.
            let mut pw: Vec<u64> = (0..rc).map(|i| 1u64 << i).collect();
            pw.extend((0..kb).map(|i| 1u64 << (16 + i)));
            pw.extend((0..sc).map(|t| 1u64 << (rc + t)));
            let all: Vec<C::V> = bits.iter().chain(cb.iter()).cloned().collect();
            let mask = ((1u64 << (13 - f)) - 1) | (((1u64 << kb) - 1) << 16);
            let cut = c.and(&w, &c.ck(mask));
            let comb = c.comb_k(&all, &pw);
            c.assert_eq_k(&cut, &comb, "key table query index");
            words
        }));
    }
    if let Some(salt) = own {
        c.set_salt(salt)
    }
    // The opened rows: each half's values, two to a word. Half 1's are filled with zeros to half 0's length.
    for w in opened {
        let mut w1 = w[lw[0]..].to_vec();
        w1.resize(lw[0], c.zero());
        cl[0].push(w[..lw[0]].to_vec());
        cl[1].push(w1);
    }
    // The rounds over bits 5 to 0 of l and over the key's bits, then fs and us.
    c.each("key table round", HB + n, |c, _| {
        read(c, tr, &mut cl, 2, 2);
        grind(c, tr, Draw::Table);
        let x = chal_f(c, tr);
        both(&mut cl, x);
    });
    read(c, tr, &mut cl, 2, 2);
    cl
}
