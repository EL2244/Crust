//! The inner hash (aggregate-proof-system.md, section 2): on words, in a circuit, and eight at a time.
use crate::outer::keccak::Digest;
use crate::outer::keccak::HW;
use crate::outer::keccak::p12;
use crate::outer::keccak8::p12x8;
use crate::outer::simd::K8;
use aggregate_simd::isa::*;

/// Message words of a call. Lane `MSG` is always zero on input.
pub const MSG: usize = 16;
/// The first lane of the capacity.
pub const CAP0: usize = 17;
/// Words that one buffer of a transcript yields.
pub const SQ: usize = 7;
/// The lane in whose low five bits a transcript counts its buffers.
pub const CTR_LANE: usize = 22;
/// The lane of the tag, the domain and the length.
pub const IV_LANE: usize = 23;
/// The lane of the last salt word.
pub const MODE_LANE: usize = 24;
/// Tags lie below this bound.
pub const TAG_BOUND: u64 = 1 << 16;
/// Domains lie below this bound.
pub const DOM_BOUND: u64 = 1 << 24;
/// Lengths lie below this bound.
pub const LEN_BOUND: usize = 1 << 24;
/// The domains of the inner hash (moraine-two-layer.md, section 3). The low byte names the use.
pub mod dom {
    /// A row of a proof's tree.
    pub const LEAF: u64 = 1;
    /// A node of a proof's tree.
    pub const NODE: u64 = 2;
    /// A row of the key table's tree.
    pub const KEY_TABLE_ROW: u64 = 10;
    /// A node of the key table's tree.
    pub const KEY_TABLE_NODE: u64 = 11;
    /// A shard's descriptor.
    pub const SHARD: u64 = 0x1d;
    /// A node of the tree of shards.
    pub const INDEX: u64 = 0x1e;
    /// A system's key.
    pub const KEY: u64 = 0x20;
    /// A transcript.
    pub const TRANSCRIPT: u64 = 0x2c;
    /// An inner verifier's key.
    pub const INNER_KEY: u64 = 0x2d;
    /// The domains that carry the shape of their tree above the low byte.
    pub const REGISTRY: [u64; 2] = [KEY_TABLE_ROW, KEY_TABLE_NODE];
    /// The domain `base + 2^8 ln + 2^14 hb + 2^18 code` of a key table's tree. It panics on a field out of
    /// range.
    pub fn registry(base: u64, ln: u64, hb: u64, code: u64) -> u64 {
        assert!(REGISTRY.contains(&base) && ln < 64 && hb < 16 && code < 64, "registry domain out of range");
        base | ln << 8 | hb << 14 | code << 18
    }
}
/// Digests that one call holds.
pub const ARITY: usize = 2;

/// Lane 23 of an initial state. It panics on a field out of range, so that no value reaches another field.
#[inline]
pub fn iv_word(tag: u64, dom: u64, len: usize) -> u64 {
    assert!(
        tag < TAG_BOUND && (1..DOM_BOUND).contains(&dom) && dom != dom::TRANSCRIPT && len < LEN_BOUND,
        "IV field out of range: tag {tag}, domain {dom}, length {len}"
    );
    tag | dom << 16 | (len as u64) << 40
}
/// Lane 23 of a transcript's initial state, without the tag.
pub const TRANSCRIPT_WORD: u64 = dom::TRANSCRIPT << 16;
/// Words of a salt.
pub const SALT_WORDS: usize = 7;
/// The lane of salt word `i`.
pub const fn salt_lane(i: usize) -> usize {
    if CAP0 + i < IV_LANE { CAP0 + i } else { MODE_LANE }
}
/// The bits of lane 22 that count buffers.
pub const CTR_MASK: u64 = 31;
/// The salt words of an initial state.
pub type Salt = [u64; SALT_WORDS];
/// Seven words as a salt, with the counter's bits cleared.
pub const fn cleared(mut sigma: [u64; SALT_WORDS]) -> Salt {
    sigma[CTR_LANE - CAP0] &= !CTR_MASK;
    sigma
}
/// The zero salt, which keys of systems take.
pub const NO_SALT: Salt = [0; SALT_WORDS];
const _: () = assert!(salt_lane(5) == CTR_LANE && salt_lane(SALT_WORDS - 1) == MODE_LANE);
fn iv(word: u64, salt: &Salt) -> [u64; 25] {
    let mut s = [0u64; 25];
    for (i, &x) in salt.iter().enumerate() {
        s[salt_lane(i)] = x
    }
    s[IV_LANE] = word;
    s
}
/// The initial state of a hash.
pub fn iv_hash(tag: u64, dom: u64, len: usize, salt: &Salt) -> [u64; 25] {
    iv(iv_word(tag, dom, len), salt)
}
/// The initial state of a transcript.
pub fn iv_transcript(tag: u64, salt: &Salt) -> [u64; 25] {
    assert!(tag < TAG_BOUND, "IV of a transcript");
    iv(tag | TRANSCRIPT_WORD, salt)
}
/// The level word of an outer statement.
pub const OUTER_LEVEL: u64 = TAG_BOUND - 1;
/// Calls of a hash of `len` words.
#[inline]
pub const fn ncalls(len: usize) -> usize {
    if len == 0 { 1 } else { len.div_ceil(MSG) }
}
/// The input of a call that writes at most 16 words after the state `prev`.
#[inline(always)]
pub fn call_input(prev: &[u64; 25], msg: &[u64]) -> [u64; 25] {
    debug_assert!(msg.len() <= MSG);
    let mut s = [0u64; 25];
    s[..msg.len()].copy_from_slice(msg);
    s[CAP0..].copy_from_slice(&prev[CAP0..]);
    s
}
/// One call.
#[inline(always)]
pub fn call(prev: &[u64; 25], msg: &[u64]) -> [u64; 25] {
    p12(call_input(prev, msg))
}
/// `Hash` with the zero salt.
pub fn hash(m: &[u64], dom: u64, tag: u64) -> Digest {
    hash_salted(m, dom, tag, &NO_SALT)
}
/// `Hash` under a salt.
pub fn hash_salted(m: &[u64], dom: u64, tag: u64, salt: &Salt) -> Digest {
    let mut s = iv_hash(tag, dom, m.len(), salt);
    if m.is_empty() {
        s = call(&s, &[])
    }
    for blk in m.chunks(MSG) {
        s = call(&s, blk)
    }
    crate::outer::arr::from_fn(|i| s[i])
}

/// One word of a message that a circuit hashes.
#[cfg(all(feature = "wide", not(feature = "small")))]
pub enum In<V> {
    /// A word that the circuit holds.
    Fix(V),
    /// A free word, with its value.
    Free(u64),
}
/// `Hash` in a circuit, under the context's salt. The caller has bounded `tag` below `2^16`. It returns the
/// message words and the digest.
#[cfg(all(feature = "wide", not(feature = "small")))]
pub fn hash_in<C: super::context::Ctx>(
    c: &mut C,
    m: &[In<C::V>],
    dom: u64,
    tag: &C::V,
) -> (Vec<C::V>, [C::V; HW]) {
    hash_in_with(c, m, dom, tag, |_, _, _| {})
}
/// As [`hash_in`], and runs `at_call` on the words of each call, in that call's iteration.
#[cfg(all(feature = "wide", not(feature = "small")))]
#[allow(clippy::needless_range_loop, reason = "l is compared with the IV's lane as well as indexing cap")]
pub fn hash_in_with<C: super::context::Ctx>(
    c: &mut C,
    m: &[In<C::V>],
    dom: u64,
    tag: &C::V,
    mut at_call: impl FnMut(&mut C, usize, &[C::V]),
) -> (Vec<C::V>, [C::V; HW]) {
    let ivw = c.add(tag, &c.ck(iv_word(0, dom, m.len())));
    let calls = ncalls(m.len());
    let salt = c.salt().cloned();
    let mut words = Vec::with_capacity(m.len());
    let mut cap: Vec<C::V> = Vec::new();
    let mut out = None;
    let mut call = |c: &mut C, k: usize| {
        let id = c.open_call();
        for (i, x) in m[(k * MSG).min(m.len())..((k + 1) * MSG).min(m.len())].iter().enumerate() {
            match x {
                In::Fix(v) => {
                    c.slot_fix(id, i, v);
                    words.push(v.clone())
                }
                In::Free(v) => words.push(c.slot_free(id, i, *v)),
            }
        }
        {
            for l in 0..8 {
                let v = if k > 0 {
                    cap[l].clone()
                } else if CAP0 + l == IV_LANE {
                    ivw.clone()
                } else if let Some(s) = &salt {
                    s[l.min(SALT_WORDS - 1)].clone()
                } else {
                    c.zero()
                };
                c.slot_fix(id, CAP0 + l, &v);
            }
        }
        let o = c.run_call(id);
        cap = o.cap;
        out = Some(o.o);
        at_call(c, k, &words[k * MSG..]);
    };
    if calls == 1 {
        call(c, 0)
    } else {
        c.each("call", calls, call);
    }
    let o = out.unwrap();
    (words, core::array::from_fn(|i| o[i].clone()))
}

/// Eight digests, one in each lane.
pub type Digest8 = [K8; HW];
#[inline(always)]
fn iv8(tag: u64, dom: u64, len: usize, salt: &Salt) -> [K8; 25] {
    let mut s = [K8::zero(); 25];
    for (i, &x) in salt.iter().enumerate() {
        s[salt_lane(i)] = K8::splat(x)
    }
    s[IV_LANE] = K8::splat(iv_word(tag, dom, len));
    s
}
/// Eight hashes of equal length under one salt.
#[inline]
pub fn hash8_salted(m: &[K8], dom: u64, tag: u64, salt: &Salt) -> Digest8 {
    match m.len() {
        n if n == 2 * HW => hash8_any(&m[..2 * HW], dom, tag, salt),
        16 => hash8_any(&m[..16], dom, tag, salt),
        32 => hash8_any(&m[..32], dom, tag, salt),
        48 => hash8_any(&m[..48], dom, tag, salt),
        _ => hash8_any(m, dom, tag, salt),
    }
}
#[inline(always)]
fn hash8_any(m: &[K8], dom: u64, tag: u64, salt: &Salt) -> Digest8 {
    let mut s = iv8(tag, dom, m.len(), salt);
    let mut first = true;
    for blk in m.chunks(MSG) {
        for i in 0..MSG {
            s[i] = if i < blk.len() { blk[i] } else { K8::zero() }
        }
        s[MSG] = K8::zero();
        s = p12x8(s);
        first = false;
    }
    if first {
        s = p12x8(s)
    }
    crate::outer::arr::from_fn(|i| s[i])
}
/// Eight nodes from 16 digests: digests `2 i` and `2 i + 1` of `a` and then `b` give node `i`.
#[inline]
pub fn node8x2_salted(a: &Digest8, b: &Digest8, dom: u64, tag: u64, salt: &Salt) -> Digest8 {
    let ev = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0);
    let od = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1);
    let mut s = iv8(tag, dom, 2 * HW, salt);
    for i in 0..HW {
        s[i] = K8(_mm512_permutex2var_epi64(a[i].0, ev, b[i].0));
        s[HW + i] = K8(_mm512_permutex2var_epi64(a[i].0, od, b[i].0));
    }
    let s = p12x8(s);
    crate::outer::arr::from_fn(|i| s[i])
}

#[cfg(test)]
mod tests {
    use super::*;

    const SALT: Salt = cleared([3, 5, 7, 11, 13, 1 << 40 | 31, 17]);

    #[test]
    fn eight_hashes_equal_eight_single_ones() {
        for len in [0, 1, 15, 16, 17, 40] {
            let word = |lane: usize, i: usize| (lane as u64 + 1) << 32 | i as u64;
            let m: Vec<K8> = (0..len).map(|i| K8::from_array(core::array::from_fn(|l| word(l, i)))).collect();
            let d = hash8_salted(&m, dom::LEAF, 9, &SALT);
            for l in 0..8 {
                let one: Vec<u64> = (0..len).map(|i| word(l, i)).collect();
                assert_eq!(d.map(|k| k.to_array()[l]), hash_salted(&one, dom::LEAF, 9, &SALT));
            }
        }
    }

    #[test]
    fn eight_nodes_pair_neighbours() {
        let child = |j: usize| -> Digest { core::array::from_fn(|w| (100 * j + w) as u64) };
        let eight = |from: usize| -> Digest8 {
            core::array::from_fn(|w| K8::from_array(core::array::from_fn(|l| child(from + l)[w])))
        };
        let d = node8x2_salted(&eight(0), &eight(8), dom::NODE, 9, &SALT);
        for i in 0..8 {
            let pair = [child(2 * i), child(2 * i + 1)].concat();
            assert_eq!(d.map(|k| k.to_array()[i]), hash_salted(&pair, dom::NODE, 9, &SALT));
        }
    }

    #[test]
    fn tag_domain_length_and_salt_each_change_a_digest() {
        let d = hash_salted(&[1, 2], dom::LEAF, 9, &SALT);
        assert_ne!(d, hash_salted(&[1, 2], dom::LEAF, 8, &SALT));
        assert_ne!(d, hash_salted(&[1, 2], dom::NODE, 9, &SALT));
        assert_ne!(d, hash_salted(&[1, 2, 0], dom::LEAF, 9, &SALT));
        assert_ne!(d, hash(&[1, 2], dom::LEAF, 9));
    }
}
