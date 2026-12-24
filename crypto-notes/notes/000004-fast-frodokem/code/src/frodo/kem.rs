//! Key generation, encapsulation and decapsulation (section 7).

use super::buf::ALIGN_SLACK;
use super::buf::Heap;
use super::buf::State;
use super::buf::aligned;
use super::codec;
use super::hash;
use super::hash::Engine;
#[cfg(verus_keep_ghost)]
use super::is_loadable;
#[cfg(verus_keep_ghost)]
use super::is_seed_form;
use super::kernel;
use super::kernel::Form;
use super::kernel::SteadyMultiply;
#[cfg(verus_keep_ghost)]
use super::math::correct::key_matrices;
#[cfg(verus_keep_ghost)]
use super::math::encrypt::*;
#[cfg(verus_keep_ghost)]
use super::math::inverse::*;
#[cfg(verus_keep_ghost)]
use super::math::params::*;
#[cfg(verus_keep_ghost)]
use super::math::sponge::*;
#[cfg(verus_keep_ghost)]
use super::math::support::*;
#[cfg(verus_keep_ghost)]
use super::math::words::*;
use super::params::DERIVED_MAX;
use super::params::ParamSet;
use super::params::SEC_MAX;
use super::params::SEED_A_LEN;
use super::params::SEED_FORM_MAX;
use super::params::SMALL_LEN;
use super::product;
use super::product::Generator;
#[cfg(verus_keep_ghost)]
use super::seed_form;
#[cfg(verus_keep_ghost)]
use super::spec::codec::*;
#[cfg(verus_keep_ghost)]
use super::spec::kem as spec;
#[cfg(verus_keep_ghost)]
use super::spec::kem::cut;
#[cfg(verus_keep_ghost)]
use super::spec::kernels::*;
#[cfg(verus_keep_ghost)]
use super::spec::*;
use crate::secret::Operation;
#[cfg(verus_keep_ghost)]
use crate::sha3::spec::*;
use crate::support::SecretBuf;
use crate::support::declassify;
use crate::support::wipe_bytes;
use alloc::boxed::Box;
use alloc::vec::Vec;
use core::mem::offset_of;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A public key, with what depends on it alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct PublicKey {
    set: ParamSet,
    /// Zeros, where padding would be.
    _fill: [u8; 5],
    /// `pk`.
    pk: Vec<u8>,
    /// `pkh`, then zeros.
    pkh: [u8; SEC_MAX],
    /// `B^T` as words.
    bt: Vec<u8>,
    generator: Generator,
}

/// A private key, with what depends on it alone.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct SecretKey {
    public: PublicKey,
    /// `s || seedSE || z || pkh` in the first `seed_form_len` bytes, then zeros.
    seed: SecretBuf<SEED_FORM_MAX>,
    /// Zero for a key that was read from `sk`.
    seed_form_len: usize,
    /// `sk = s || seedA || b || S^T || pkh`.
    sk: Heap,
}

// No padding: it could carry dead stack to the heap, where nothing wipes it.
const _: () = assert!(
    size_of::<SecretKey>()
        == size_of::<ParamSet>()
            + 5
            + 3 * size_of::<Vec<u8>>()
            + SEC_MAX
            + size_of::<Generator>()
            + SEED_FORM_MAX
            + size_of::<usize>()
        && align_of::<ParamSet>() == 1
        && align_of::<Generator>() == 1
);

// The seed keeps away from the ends of the block, as the bytes of a `Heap` do.
const _: () = assert!(
    offset_of!(SecretKey, seed) >= 32
        && offset_of!(SecretKey, seed) + SEED_FORM_MAX + 8 <= size_of::<SecretKey>()
);

#[cfg(verus_keep_ghost)]
verus! {

/// The parts of `s || pk || st || pkh`.
proof fn lemma_parts(p: Params, s: Seq<u8>, pk: Seq<u8>, st: Seq<u8>, pkh: Seq<u8>)
    requires
        s.len() == p.len_sec / 8,
        pk.len() == spec::pk_len(p),
        st.len() == 2 * p.n_hat * p.n,
    ensures
        spec::sk_parts(p, s + pk + st + pkh) == (s, pk, st, pkh),
{
    let parts = spec::sk_parts(p, s + pk + st + pkh);
    assert(parts.0 =~= s && parts.1 =~= pk && parts.2 =~= st && parts.3 =~= pkh);
}

/// Bytes of the memory that encryption works in, apart from the products' scratch.
spec fn work_len_spec(set: ParamSet) -> int {
    16 * params(set).n + 256 + noise_len(set)
}

/// The start of a longer output of `SHAKE` is the shorter output that the draft asks for.
proof fn lemma_stream(set: ParamSet, x: Seq<u8>, stream: Seq<u8>, raw: Seq<u8>, y: nat)
    requires
        stream == shake(params(set), x, 8 * stream.len()),
        raw.len() <= stream.len(),
        raw == stream.subrange(0, raw.len() as int),
        y == 8 * raw.len(),
    ensures
        raw == shake(params(set), x, y),
{
    lemma_shake(set, x, 8 * stream.len());
    lemma_shake(set, x, y);
    lemma_prefix(x, rate(set), raw.len(), stream.len());
    assert(raw =~= stream.take(raw.len() as int));
}

/// Section 7.1.1 from the values that key generation computes.
proof fn lemma_keygen(set: ParamSet, seed: Seq<u8>, st: Seq<u8>, pk: Seq<u8>, pkh: Seq<u8>)
    requires
        ({
            let p = params(set);
            let (seed_se, z) = cut(cut(seed, p.len_sec / 8).1, p.len_se / 8);
            let (big_st, e) = key_matrices(p, seed_se);
            &&& st.len() == 16 * p.n
            &&& smat(st, 8, p.n) == big_st
            &&& pk.len() >= 16
            &&& pk.take(16) == shake(p, z, 128)
            &&& pk.skip(16) == pack(p, mat_add(p, mat_mul(p, generate::generate(p, pk.take(16)), transpose(big_st)), e), p.n, 8)
            &&& pkh == shake(p, pk, p.len_sec)
        }),
    ensures
        spec::keygen(params(set), seed) == (pk, seed.take((params(set).len_sec / 8) as int) + pk + st + pkh),
        sample::in_support(params(set), spec::st_from_bytes(params(set), st)),
{
    reveal(spec::keygen_internal);
    let p = params(set);
    lemma_st_bytes(set, st);
    lemma_key_in_support(p, cut(cut(seed, p.len_sec / 8).1, p.len_se / 8).0);
    let s = seed.take((p.len_sec / 8) as int);
    assert(pk.take(16) + pk.skip(16) =~= pk);
    assert(s + pk.take(16) + pk.skip(16) =~= s + pk);
}

/// The sizes of section 7.1.1.
proof fn lemma_dimensions(set: ParamSet)
    ensures
        params(set).n * params(set).n_hat == 8 * params(set).n,
        32 * params(set).n * params(set).n_hat == 256 * params(set).n,
        2 * params(set).n_hat * params(set).n == 16 * params(set).n,
{
    let p = params(set);
    assert(p.n * p.n_hat == 8 * p.n && 32 * p.n * p.n_hat == 256 * p.n && 2 * p.n_hat * p.n == 16 * p.n) by (nonlinear_arith)
        requires
            p.n_hat == 8,
    ;
}

/// The noise of encryption is whole blocks.
proof fn lemma_noise_len(set: ParamSet)
    ensures
        noise_len(set) % rate(set) as int == 0,
        32 * params(set).n + 128 <= noise_len(set) <= 0x1_0000,
        noise_len(set) % 2 == 0,
        0int % rate(set) as int == 0,
{
    assert((123int * 168) % 168 == 0 && (231int * 136) % 136 == 0 && (318int * 136) % 136 == 0) by (compute);
}

/// `(S', E', E")` from the samples of the parts of the stream.
proof fn lemma_noise(set: ParamSet, table: Seq<u8>, seed_se: Seq<u8>, whole: Seq<u8>, s1: Seq<u8>, e1: Seq<u8>, e2: Seq<u8>)
    requires
        is_table(set, table),
        whole == shake(params(set), seq![0x96u8] + seed_se, 8 * whole.len()),
        32 * params(set).n + 128 <= whole.len(),
        samples(table, whole.subrange(0, 16 * params(set).n as int), s1),
        samples(table, whole.subrange(16 * params(set).n as int, 32 * params(set).n as int), e1),
        samples(table, whole.subrange(32 * params(set).n as int, (32 * params(set).n + 128) as int), e2),
    ensures
        noise_matrices(params(set), seed_se) == (smat(s1, 8, params(set).n), smat(e1, 8, params(set).n), smat(e2, 8, 8)),
{
    let p = params(set);
    let n = p.n;
    let m = n as int;
    let raw = whole.subrange(0, 32 * m + 128);
    lemma_stream(set, seq![0x96u8] + seed_se, whole, raw, 256 * n + 1024);
    assert(raw.subrange(0, 16 * m) =~= whole.subrange(0, 16 * m));
    assert(raw.subrange(16 * m, 32 * m) =~= whole.subrange(16 * m, 32 * m));
    assert(raw.subrange(32 * m, 32 * m + 128) =~= whole.subrange(32 * m, 32 * m + 128));
    lemma_sampled_part(set, table, raw, s1, 0, 8, n);
    lemma_sampled_part(set, table, raw, e1, 8 * n, 8, n);
    lemma_sampled_part(set, table, raw, e2, 16 * n, 8, 8);
    assert(p.n * p.n_hat == 8 * p.n && p.n_hat * p.n_hat == 64 && 16 * (2 * p.n * p.n_hat + p.n_hat * p.n_hat) == 256 * p.n + 1024)
        by (nonlinear_arith)
        requires
            p.n_hat == 8,
    ;
}

impl PublicKey {
    /// The parameter set.
    pub(crate) closed spec fn spec_set(&self) -> ParamSet {
        self.set
    }

    /// `pk`.
    pub(crate) closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.pk@
    }

    /// What is held beside `pk` is computed from it.
    pub(crate) closed spec fn wf(&self) -> bool {
        let p = params(self.set);
        &&& self.pk@.len() == spec::pk_len(p)
        &&& self.pkh@.take((p.len_sec / 8) as int) == shake(p, self.pk@, p.len_sec)
        &&& self.pkh@.skip((p.len_sec / 8) as int) == zero_bytes((32 - p.len_sec / 8) as nat)
        &&& self.bt@.len() == 16 * p.n
        // With this clause, nothing in the value is left free to hold more than `pk` determines.
        &&& all_reduced(p, self.bt@)
        &&& mat(p, self.bt@, 8, p.n) == transpose(unpack(p, self.pk@.skip(16), p.n, 8))
        &&& self.generator.seed@ == self.pk@.take(16)
        &&& self.generator.wf(self.set)
    }

    /// A key has the set's length.
    pub(crate) proof fn lemma_len(&self)
        requires
            self.wf(),
        ensures
            self.spec_bytes().len() == spec::pk_len(params(self.spec_set())),
    {
    }
}

impl SecretKey {
    /// The public key.
    pub(crate) closed spec fn spec_public(&self) -> PublicKey {
        self.public
    }

    /// `sk`.
    pub(crate) closed spec fn spec_bytes(&self) -> Seq<u8> {
        self.sk@
    }

    /// `s || seedSE || z`, unless the key was read from `sk`.
    pub(crate) closed spec fn spec_seed(&self) -> Option<Seq<u8>> {
        if self.seed_form_len == 0 {
            None
        } else {
            Some(self.seed.b@.take(spec::seed_len(params(self.public.set)) as int))
        }
    }

    /// What is held beside `sk` is taken from it, and `sk` is the key of the seed if there is one.
    pub(crate) closed spec fn wf(&self) -> bool {
        let p = params(self.public.set);
        let (_, pk, _, pkh) = spec::sk_parts(p, self.sk@);
        &&& self.public.wf()
        &&& is_loadable(p, self.sk@)
        &&& self.public.pk@ == pk
        &&& self.spec_seed() matches Some(seed) ==> {
            &&& self.seed_form_len == spec::seed_len(p) + p.len_sec / 8
            &&& self.seed.b@.take(self.seed_form_len as int) == seed + pkh
            &&& spec::keygen(p, seed) == (pk, self.sk@)
        }
    }

    /// The public key is part of `sk`, and the two are the key pair of the seed if there is one.
    pub(crate) proof fn lemma_pair(&self)
        requires
            self.wf(),
        ensures
            ({
                let p = params(self.spec_public().spec_set());
                &&& self.spec_public().wf()
                &&& is_loadable(p, self.spec_bytes())
                &&& self.spec_public().spec_bytes() == spec::sk_parts(p, self.spec_bytes()).1
                &&& self.spec_seed() matches Some(seed) ==> {
                    &&& seed.len() == spec::seed_len(p)
                    &&& spec::keygen(p, seed) == (self.spec_public().spec_bytes(), self.spec_bytes())
                }
            }),
    {
        lemma_params(self.public.set);
    }
}

} // verus!

impl PublicKey {
    /// The key whose bytes are `pk`, of which `state` has absorbed the first `done` bytes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            pk@.len() == spec::pk_len(params(set)),
            generator.seed@ == pk@.take(16),
            generator.wf(set),
            done <= pk@.len(),
            done as int % rate(set) as int == 0,
            old(state)@ == absorb_blocks(zero_lanes(), pk@.take(done as int), rate(set)),
        ensures
            r.wf(),
            r.set == set,
            r.pk@ == pk@,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    fn new(
        engine: Engine,
        set: ParamSet,
        pk: Vec<u8>,
        generator: Generator,
        state: &mut [u64; 25],
        done: usize,
    ) -> Self {
        proof! {
            lemma_params(set);
            lemma_sizes(set);
        }
        let mut bt: Vec<u8> = alloc::vec![0; set.wide_len()];
        let (_, b) = pk.as_slice().split_at(SEED_A_LEN);
        codec::unpack_transposed(set, bt.as_mut_slice(), b);
        let mut pkh = [0; SEC_MAX];
        let (h, _) = pkh.split_at_mut(set.sec_len());
        let none: &[u8] = &[];
        hash::resume(engine, set, state, done, pk.as_slice(), none, h);
        proof! {
            assert(pk@ + none@ =~= pk@);
            assert(b@ =~= pk@.skip(16));
            assert(pkh@.take(h@.len() as int) =~= h@);
            assert(pkh@.skip(h@.len() as int) =~= zero_bytes((32 - h@.len()) as nat));
        }
        Self {
            set,
            _fill: [0; 5],
            pk,
            pkh,
            bt,
            generator,
        }
    }

    /// The key whose bytes are `pk` and whose hash is `hash`. Both are treated as public.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            pk@.len() == spec::pk_len(params(set)),
            hash@.len() == params(set).len_sec / 8,
            hash@ == shake(params(set), pk@, params(set).len_sec),
        ensures
            r.wf(),
            r.set == set,
            r.pk@ == pk@,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    fn hashed(set: ParamSet, pk: &[u8], hash: &[u8]) -> Self {
        proof! {
            lemma_params(set);
            lemma_sizes(set);
        }
        let mut copy: Vec<u8> = alloc::vec![0; pk.len()];
        copy.as_mut_slice().copy_from_slice(pk);
        let mut pkh = [0; SEC_MAX];
        let (h, _) = pkh.split_at_mut(hash.len());
        h.copy_from_slice(hash);
        declassify(copy.as_slice());
        declassify(&pkh);
        let (seed_a, b) = copy.as_slice().split_at(SEED_A_LEN);
        let generator = Generator::new(set, seed_a);
        let mut bt: Vec<u8> = alloc::vec![0; set.wide_len()];
        codec::unpack_transposed(set, bt.as_mut_slice(), b);
        proof! {
            assert(copy@ =~= pk@);
            assert(seed_a@ =~= pk@.take(16));
            assert(b@ =~= pk@.skip(16));
            assert(pkh@.take(hash@.len() as int) =~= hash@);
            assert(pkh@.skip(hash@.len() as int) =~= zero_bytes((32 - hash@.len()) as nat));
        }
        Self {
            set,
            _fill: [0; 5],
            pk: copy,
            pkh,
            bt,
            generator,
        }
    }

    /// `pk`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_bytes()))]
    #[must_use]
    pub(crate) fn bytes(&self) -> &[u8] {
        self.pk.as_slice()
    }

    /// Declassifies the key.
    #[cfg_attr(verus_keep_ghost, verus_spec)]
    fn release(&self) {
        declassify(self.pk.as_slice());
        declassify(self.bt.as_slice());
        declassify(&self.pkh);
    }

    /// Wipes what was computed from a private key.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).pk@ =~= zero_bytes(old(self).pk@.len()),
            final(self).bt@ =~= zero_bytes(old(self).bt@.len()),
            final(self).pkh@ =~= zero_bytes(32),
            final(self).generator.seed@ =~= zero_bytes(16),
            final(self).generator.schedule@ =~= zero_bytes(176),
    ))]
    fn wipe(&mut self) {
        wipe_bytes(self.pk.as_mut_slice());
        wipe_bytes(self.bt.as_mut_slice());
        wipe_bytes(&mut self.pkh);
        self.generator.wipe();
    }

    /// A copy.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r.wf(),
            r.spec_set() == self.spec_set(),
            r.spec_bytes() == self.spec_bytes(),
    ))]
    #[must_use]
    pub(crate) fn duplicate(&self) -> Self {
        let r = Self {
            set: self.set,
            _fill: [0; 5],
            pk: self.pk.clone(),
            pkh: self.pkh,
            bt: self.bt.clone(),
            generator: self.generator,
        };
        proof! {
            assert(r.pk@ =~= self.pk@);
            assert(r.bt@ =~= self.bt@);
        }
        r
    }
}

impl SecretKey {
    /// The public key.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.spec_public()))]
    #[must_use]
    pub(crate) const fn public(&self) -> &PublicKey {
        &self.public
    }

    /// `sk`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_bytes()))]
    #[must_use]
    pub(crate) fn bytes(&self) -> &[u8] {
        self.sk.bytes()
    }

    /// `s || seedSE || z || pkh`, unless the key was read from `sk`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.wf(),
        ensures
            r is Some == self.spec_seed() is Some,
            r matches Some(bytes) ==> {
                &&& bytes@ == seed_form(params(self.spec_public().spec_set()), self.spec_seed()->Some_0)
                &&& is_seed_form(params(self.spec_public().spec_set()), bytes@)
            },
    ))]
    #[must_use]
    pub(crate) fn seed_form(&self) -> Option<&[u8]> {
        proof! {
            lemma_params(self.public.set);
        }
        if self.seed_form_len == 0 {
            return None;
        }
        let (r, _) = self.seed.b.split_at(self.seed_form_len);
        proof! {
            assert(r@ =~= self.seed.b@.take(r@.len() as int));
            assert(r@.take(spec::seed_len(params(self.public.set)) as int) =~= self.spec_seed()->Some_0);
        }
        Some(r)
    }
}

/// `s`, `pk`, the bytes of `S^T` and `pkh` in `sk`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sk@.len() == spec::sk_len(params(set)),
    ensures
        (r.0@, r.1@, r.2@, r.3@) == spec::sk_parts(params(set), sk@),
        sk@ == r.0@ + r.1@ + r.2@ + r.3@,
        r.0@.len() == params(set).len_sec / 8,
        r.1@.len() == spec::pk_len(params(set)),
        r.2@.len() == 16 * params(set).n,
        r.3@.len() == params(set).len_sec / 8,
))]
fn parts(set: ParamSet, sk: &[u8]) -> (&[u8], &[u8], &[u8], &[u8]) {
    proof! {
        lemma_params(set);
    }
    let (s, rest) = sk.split_at(set.sec_len());
    let (pk, rest) = rest.split_at(set.pk_len());
    let (st, pkh) = rest.split_at(set.wide_len());
    proof! {
        assert(sk@ =~= s@ + pk@ + st@ + pkh@);
        lemma_dimensions(set);
        lemma_parts(params(set), s@, pk@, st@, pkh@);
    }
    (s, pk, st, pkh)
}

/// The key whose bytes are `pk`, or `None` if `pk` has the wrong length.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some == (pk@.len() == spec::pk_len(params(set))),
        r matches Some(key) ==> key.wf() && key.spec_set() == set && key.spec_bytes() == pk@,
))]
pub(crate) fn import(form: Form, set: ParamSet, pk: &[u8]) -> Option<PublicKey> {
    proof! {
        lemma_params(set);
        lemma_sizes(set);
    }
    if pk.len() != set.pk_len() {
        return None;
    }
    let (seed_a, _) = pk.split_at(SEED_A_LEN);
    let mut copy: Vec<u8> = alloc::vec![0; pk.len()];
    copy.as_mut_slice().copy_from_slice(pk);
    proof! {
        assert(copy@ =~= pk@);
        assert(seed_a@ =~= pk@.take(16));
    }
    let generator = Generator::new(set, seed_a);
    let mut state = State::zeroed();
    let engine = Engine::new(form);
    Some(PublicKey::new(
        engine,
        set,
        copy,
        generator,
        &mut state.a,
        0,
    ))
}

/// Starts `SHAKE(domain || seed)` in `b` and writes its first blocks to `stream`: enough for one
/// matrix, and no fewer than `input` has, which `a` absorbs. Returns how many bytes it wrote.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        seed@.len() <= 64,
        old(b)@ == zero_lanes(),
        32 * params(set).n <= old(stream)@.len() <= 0x1_0000,
        old(stream)@.len() as int % rate(set) as int == 0,
        input@.len() <= old(stream)@.len(),
        input@.len() as int % rate(set) as int == 0,
    ensures
        final(stream)@.len() == old(stream)@.len(),
        16 * params(set).n <= r <= old(stream)@.len(),
        (old(stream)@.len() - r) % rate(set) as int == 0,
        final(a)@ == absorb_blocks(old(a)@, input@, rate(set)),
        ({
            let whole = shake(params(set), seq![domain] + seed@, 8 * old(stream)@.len());
            let wide = 16 * params(set).n as int;
            &&& whole.len() == old(stream)@.len()
            &&& final(stream)@.take(wide) == whole.take(wide)
            &&& final(stream)@.skip(wide).take(r - wide) + squeezed(final(b)@, rate(set), (whole.len() - r) as nat) == whole.skip(wide)
        }),
))]
#[expect(clippy::too_many_arguments, reason = "two sponges")]
fn begin_noise(
    engine: Engine,
    set: ParamSet,
    domain: u8,
    seed: &[u8],
    b: &mut [u64; 25],
    stream: &mut [u8],
    a: &mut [u64; 25],
    input: &[u8],
) -> usize {
    hash::start_stream(set, b, domain, seed);
    proof_decl! {
        let ghost start = b@;
    }
    let (early, needed) = (input.len(), set.first_noise_len());
    let lead = if early < needed { needed } else { early };
    let (first, _) = stream.split_at_mut(lead);
    let (beside, alone) = first.split_at_mut(early);
    hash::absorb_and_squeeze(engine, set.rate(), a, input, b, beside);
    proof! {
        lemma_whole_difference(lead as int, early as int, rate(set) as int);
        lemma_squeezed_append(start, rate(set), early as nat, (lead - early) as nat);
    }
    hash::squeeze(engine, b, set.rate(), alone);
    proof! {
        assert(stream@.take(lead as int) =~= beside@ + alone@);
        lemma_squeezed_len(start, rate(set), stream@.len());
        lemma_resumed(start, b@, rate(set), stream@, lead as nat, 16 * params(set).n);
    }
    lead
}

/// Samples `S^T` into `secret`, and completes `pk`, which begins with `seedA`. Returns how many
/// bytes of `pk` the state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        generator.wf(set),
        seed_se@.len() <= 64,
        old(pk)@.len() == spec::pk_len(params(set)),
        old(secret)@.len() == 16 * params(set).n,
        old(a)@ == zero_lanes(),
    ensures
        final(pk)@.len() == old(pk)@.len(),
        final(secret)@.len() == old(secret)@.len(),
        all_small(final(secret)@),
        final(pk)@.take(16) == old(pk)@.take(16),
        ({
            let p = params(set);
            let (st, e) = key_matrices(p, seed_se@);
            &&& smat(final(secret)@, 8, p.n) == st
            &&& final(pk)@.skip(16) == pack(p, mat_add(p, mat_mul(p, generate::generate(p, generator.seed@), transpose(st)), e), p.n, 8)
        }),
        r <= final(pk)@.len(),
        r as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(pk)@.take(r as int), rate(set)),
))]
fn key_matrices_into(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    seed_se: &[u8],
    pk: &mut [u8],
    secret: &mut [u8],
    a: &mut [u64; 25],
) -> usize {
    let (form, wide, stream_len) = (engine.form, set.wide_len(), set.keygen_noise_len());
    proof! {
        lemma_noise_len(set);
    }
    let (scratch_len, product_len) = (
        product::scratch_len(form, set),
        product::product_len(form, set),
    );
    let mut space = Heap::new(product_len + scratch_len + stream_len + 2 * ALIGN_SLACK);
    let (product, rest) = aligned(space.bytes_mut()).split_at_mut(product_len);
    let (scratch, rest) = rest.split_at_mut(scratch_len);
    let stream = aligned(rest);
    let mut b = State::zeroed();
    let none: &[u8] = &[];
    let lead = begin_noise(engine, set, 0x5f, seed_se, &mut b.a, stream, a, none);
    proof_decl! {
        let ghost n = params(set).n;
        let ghost begun = stream@;
        let ghost whole = shake(params(set), seq![0x5Fu8] + seed_se@, 8 * begun.len());
        let ghost raw = whole.subrange(0, 32 * n as int);
    }
    let (st, rest) = stream.split_at_mut(wide);
    let table = set.table();
    proof_decl! {
        let ghost error = samples_of(table@, raw.subrange(16 * n as int, 32 * n as int));
    }
    proof! {
        assert(st@ =~= raw.subrange(0, 16 * n as int));
        assert(rest@ =~= begun.skip(wide as int));
        assert(whole.skip(wide as int).take(16 * n as int) =~= raw.subrange(16 * n as int, 32 * n as int));
    }
    kernel::sample(st, &table);
    proof! {
        lemma_stream(set, seq![0x5Fu8] + seed_se@, whole, raw, 256 * n);
        lemma_sampled_part(set, table@, raw, st@, 0, 8, n);
        lemma_samples_of(table@, raw.subrange(16 * n as int, 32 * n as int));
        lemma_sampled_part(set, table@, raw, error, 8 * n, n, 8);
    }
    let done = product::public_matrix(
        engine,
        set,
        generator,
        pk,
        st,
        &table,
        scratch,
        product,
        &mut b.a,
        rest,
        lead - wide,
        a,
    );
    proof! {
        lemma_as(set, generator.seed@, st@, error, rest@.take(16 * n as int));
        lemma_dimensions(set);
    }
    secret.copy_from_slice(st);
    proof! {
        assert(secret@ =~= st@);
    }
    done
}

/// `KeyGenInternal` on the seeds `s || seedSE || z`. Of the public key, only `seedA` is treated
/// as public here.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        seed@.len() == spec::seed_len(params(set)),
    ensures
        r.wf(),
        r.spec_public().spec_set() == set,
        r.spec_seed() == Some(seed@),
))]
fn compute(form: Form, set: ParamSet, seed: &[u8]) -> Box<SecretKey> {
    let _steady = SteadyMultiply::begin();
    let engine = Engine::new(form);
    proof! {
        lemma_params(set);
    }
    let (s, rest) = seed.split_at(set.sec_len());
    let (seed_se, z) = rest.split_at(set.se_len());
    let none: &[u8] = &[];

    let mut pk: Vec<u8> = alloc::vec![0; set.pk_len()];
    let (seed_a, _) = pk.as_mut_slice().split_at_mut(SEED_A_LEN);
    hash::short(engine.perm, set, z, none, none, seed_a);
    proof! {
        assert(z@ + none@ + none@ =~= z@);
    }
    // `seedA` is part of the public key.
    declassify(seed_a);
    let generator = Generator::new(set, seed_a);

    proof! {
        assert(pk@.take(16) =~= generator.seed@);
    }

    let mut sk = Heap::new(set.sk_len());
    let (sk_s, rest) = sk.bytes_mut().split_at_mut(set.sec_len());
    let (sk_pk, rest) = rest.split_at_mut(set.pk_len());
    let (st, sk_pkh) = rest.split_at_mut(set.wide_len());
    let mut a = State::zeroed();
    let out = pk.as_mut_slice();
    let done = key_matrices_into(engine, set, &generator, seed_se, out, st, &mut a.a);
    let public = PublicKey::new(engine, set, pk, generator, &mut a.a, done);
    let (pkh, _) = public.pkh.split_at(set.sec_len());
    sk_s.copy_from_slice(s);
    sk_pk.copy_from_slice(public.bytes());
    sk_pkh.copy_from_slice(pkh);
    proof_decl! {
        let ghost st_bytes = st@;
    }
    proof! {
        assert(sk@ =~= s@ + public.pk@ + st_bytes + pkh@);
    }
    let mut key = Box::new(SecretKey {
        public,
        seed: SecretBuf::zeroed(),
        seed_form_len: seed.len() + set.sec_len(),
        sk,
    });
    crate::bytes::copy_at(&mut key.seed.b, 0, seed);
    let (pkh, _) = key.public.pkh.split_at(set.sec_len());
    crate::bytes::copy_at(&mut key.seed.b, seed.len(), pkh);
    proof! {
        let sec = params(set).len_sec / 8;
        assert(key.spec_seed()->Some_0 =~= seed@);
        assert(pkh@ =~= key.public.pkh@.take(sec as int));
        assert(key.seed.b@.take((seed@.len() + sec) as int) =~= seed@ + pkh@);
        assert(s@ =~= seed@.take(sec as int));
        assert(seed_se@ =~= cut(cut(seed@, sec).1, params(set).len_se / 8).0);
        assert(z@ =~= cut(cut(seed@, sec).1, params(set).len_se / 8).1);
        lemma_keygen(set, seed@, st_bytes, key.public.pk@, pkh@);
        lemma_dimensions(set);
        lemma_parts(params(set), s@, key.public.pk@, st_bytes, pkh@);
    }
    key
}

/// The key of the fresh seeds `s || seedSE || z`. Its public key is treated as public at once, so
/// seeds that were stored go through [`load_seed_form`].
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        seed@.len() == spec::seed_len(params(set)),
    ensures
        r.wf(),
        r.spec_public().spec_set() == set,
        r.spec_seed() == Some(seed@),
))]
#[inline(never)]
pub(crate) fn expand(form: Form, set: ParamSet, seed: &[u8]) -> Box<SecretKey> {
    let _op = Operation::begin_dit();
    let key = compute(form, set, seed);
    key.public.release();
    key
}

/// The key whose seed form is `bytes`, if there is one. Apart from `seedA`, the public key of the
/// seed is treated as secret unless its hash is the one in `bytes`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some == is_seed_form(params(set), bytes@),
        r matches Some(key) ==> {
            &&& key.wf()
            &&& key.spec_public().spec_set() == set
            &&& key.spec_seed() == Some(bytes@.take(spec::seed_len(params(set)) as int))
        },
))]
#[inline(never)]
pub(crate) fn load_seed_form(form: Form, set: ParamSet, bytes: &[u8]) -> Option<Box<SecretKey>> {
    proof! {
        lemma_params(set);
    }
    if bytes.len() != set.seed_len() + set.sec_len() {
        return None;
    }
    let _op = Operation::begin_dit();
    let (seed, _) = bytes.split_at(set.seed_len());
    let mut key = compute(form, set, seed);
    proof! {
        assert(seed@ =~= bytes@.take(seed@.len() as int));
    }
    // Whether a key loads is what the caller learns.
    if crate::ct::bytes_eq(key.seed_form().unwrap(), bytes).declassify() {
        key.public.release();
        Some(key)
    } else {
        key.public.wipe();
        None
    }
}

/// The key whose `sk` is `bytes`, if its length, the range of `S^T`, which the products rely on,
/// and `pkh` are right. `seedA`, `b` and `pkh` are treated as secret until the key is accepted.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r is Some == is_loadable(params(set), bytes@),
        r matches Some(key) ==> {
            &&& key.wf()
            &&& key.spec_public().spec_set() == set
            &&& key.spec_bytes() == bytes@
            &&& key.spec_seed() is None
        },
))]
#[inline(never)]
pub(crate) fn load(form: Form, set: ParamSet, bytes: &[u8]) -> Option<Box<SecretKey>> {
    if bytes.len() != set.sk_len() {
        return None;
    }
    let _op = Operation::begin_dit();
    proof! {
        lemma_params(set);
    }
    let mut sk = Heap::new(bytes.len());
    sk.bytes_mut().copy_from_slice(bytes);
    proof! {
        assert(sk@ =~= bytes@);
    }
    let (_, pk, st, pkh) = parts(set, sk.bytes());
    let excess = codec::excess(set, st);
    proof! {
        lemma_support_words(set, st@);
    }
    // Whether a key loads is what the caller learns, and the time tells which check refused it.
    if !crate::ct::is_zero_u64(excess).declassify() {
        return None;
    }
    let mut computed = SecretBuf::<SEC_MAX>::zeroed();
    let (hash, _) = computed.b.split_at_mut(set.sec_len());
    let (mut state, none): (State, &[u8]) = (State::zeroed(), &[]);
    proof! {
        lemma_params(set);
        lemma_noise_len(set);
        assert(pk@.take(0) =~= none@ && pk@ + none@ =~= pk@);
    }
    hash::resume(Engine::new(form), set, &mut state.a, 0, pk, none, hash);
    if !crate::ct::bytes_eq(hash, pkh).declassify() {
        return None;
    }
    let public = PublicKey::hashed(set, pk, pkh);
    Some(Box::new(SecretKey {
        public,
        seed: SecretBuf::zeroed(),
        seed_form_len: 0,
        sk,
    }))
}

/// Bytes of the memory that encryption works in, apart from the products' scratch.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == work_len_spec(set)))]
const fn work_len(set: ParamSet) -> usize {
    set.wide_len() + 2 * SMALL_LEN + set.noise_len()
}

/// Samples `S'`, `E'` and `E"` from `seed_se`, and returns the parts of `stream` that hold `S'`,
/// `S' A + E'` and `E"`. Beside that, `a` absorbs `input`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        generator.wf(set),
        seed_se@.len() <= 64,
        old(product)@.len() == 16 * params(set).n,
        old(stream)@.len() == noise_len(set),
        old(scratch)@.len() == product::spec_scratch_len(engine.form, set),
        input@.len() as int % rate(set) as int == 0,
        input@.len() <= noise_len(set),
    ensures
        final(product)@.len() == old(product)@.len(),
        r.0@.len() == 16 * params(set).n,
        r.1@.len() == 16 * params(set).n,
        r.2@.len() == 128,
        all_small(r.0@),
        product::ready(engine.form, final(scratch)@, r.0@, params(set).n),
        final(a)@ == absorb_blocks(old(a)@, input@, rate(set)),
        ({
            let p = params(set);
            let (s1, e1, e2) = noise_matrices(p, seed_se@);
            &&& smat(r.0@, 8, p.n) == s1
            &&& mat(p, r.1@, 8, p.n) == mat_add(p, mat_mul(p, s1, generate::generate(p, generator.seed@)), e1)
            &&& smat(r.2@, 8, 8) == e2
        }),
))]
#[expect(clippy::too_many_arguments, reason = "a product and a sponge")]
fn noisy_product<'a>(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    seed_se: &[u8],
    product: &mut [u8],
    stream: &'a mut [u8],
    scratch: &mut [u8],
    a: &mut [u64; 25],
    input: &[u8],
) -> (&'a [u8], &'a [u8], &'a [u8]) {
    let wide = set.wide_len();
    // The input is absorbed beside the product where the routines do that, and else beside the
    // noise that the product waits for.
    let early = if product::absorbs(engine.form, set) {
        0
    } else {
        input.len()
    };
    let (before, during) = input.split_at(early);
    let mut b = State::zeroed();
    proof! {
        lemma_noise_len(set);
        assert(input@ =~= before@ + during@);
        lemma_absorb_blocks_append(old(a)@, before@, during@, rate(set));
    }
    let lead = begin_noise(engine, set, 0x96, seed_se, &mut b.a, stream, a, before);
    proof_decl! {
        let ghost n = params(set).n;
        let ghost begun = stream@;
        let ghost whole = shake(params(set), seq![0x96u8] + seed_se@, 8 * begun.len());
    }
    let (s1, rest) = stream.split_at_mut(wide);
    proof! {
        assert(s1@ =~= begun.take(wide as int));
        assert(rest@ =~= begun.skip(wide as int));
    }
    let table = set.table();
    kernel::sample(s1, &table);
    proof! {
        lemma_sampled_part(set, table@, whole, s1@, 0, 8, n);
    }
    let (_, tail) = rest.split_at_mut(lead - wide);
    product::mul_sa(
        engine, set, generator, product, s1, scratch, &mut b.a, tail, a, during,
    );
    proof! {
        assert(rest@ =~= begun.skip(wide as int).take(lead - wide) + tail@);
    }
    let (b1, rest) = rest.split_at_mut(wide);
    let (e2, _) = rest.split_at_mut(SMALL_LEN);
    proof! {
        assert(b1@ =~= whole.subrange(16 * n as int, 32 * n as int));
        assert(e2@ =~= whole.subrange(32 * n as int, (32 * n + 128) as int));
    }
    kernel::sample(b1, &table);
    kernel::sample(e2, &table);
    proof_decl! {
        let ghost e1 = b1@;
    }
    proof_with! { Ghost(generator.seed@), Ghost(s1@) }
    product::add_sa(engine.form, set, b1, product);
    proof! {
        lemma_noise(set, table@, seed_se@, whole, s1@, e1, e2@);
        lemma_sa(set, generator.seed@, s1@, e1, b1@);
    }
    (s1, b1, e2)
}

/// `c := S' B + E" + Encode(u)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        pk.wf(),
        u@.len() == params(pk.set).len_sec / 8,
        s1@.len() == 16 * params(pk.set).n,
        all_small(s1@),
        e2@.len() == 128,
        product::ready(form, scratch@, s1@, params(pk.set).n),
        old(vt)@.len() == 128,
        old(c)@.len() == 128,
    ensures
        final(c)@.len() == 128,
        ({
            let p = params(pk.set);
            let v = mat_add(p, mat_mul(p, smat(s1@, 8, p.n), unpack(p, pk.pk@.skip(16), p.n, 8)), smat(e2@, 8, 8));
            mat(p, final(c)@, 8, 8) == mat_add(p, v, encode(p, bits::bits(u@)))
        }),
))]
#[expect(clippy::too_many_arguments, reason = "the terms and the memory")]
fn message_matrix(
    form: Form,
    pk: &PublicKey,
    u: &[u8],
    s1: &[u8],
    e2: &[u8],
    scratch: &[u8],
    vt: &mut [u8],
    c: &mut [u8],
) {
    let set = pk.set;
    product::dot8(form, set, vt, pk.bt.as_slice(), s1, scratch);
    proof! {
        let p = params(set);
        lemma_params(set);
        lemma_sizes(set);
        lemma_pack_unpack(set, pk.pk@.skip(16), p.n, 8);
        lemma_sb(set, pk.bt@, s1@, vt@, unpack(p, pk.pk@.skip(16), p.n, 8));
    }
    codec::add_message(set, c, vt, e2, u);
}

/// Samples `S'`, `E'` and `E"` from `seed_se`, and `c1 := Pack(S' A + E')`. Returns the parts of
/// `stream` that hold `S'` and `E"`, and how many bytes of `c1` the state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        generator.wf(set),
        seed_se@.len() <= 64,
        old(c1)@.len() == spec::packed_len(params(set)),
        old(product)@.len() == 16 * params(set).n,
        old(stream)@.len() == noise_len(set),
        old(scratch)@.len() == product::spec_scratch_len(engine.form, set),
        old(a)@ == zero_lanes(),
    ensures
        final(c1)@.len() == old(c1)@.len(),
        r.0@.len() == 16 * params(set).n,
        r.1@.len() == 128,
        all_small(r.0@),
        product::ready(engine.form, final(scratch)@, r.0@, params(set).n),
        ({
            let p = params(set);
            let (s1, e1, e2) = noise_matrices(p, seed_se@);
            &&& smat(r.0@, 8, p.n) == s1
            &&& final(c1)@ == pack(p, mat_add(p, mat_mul(p, s1, generate::generate(p, generator.seed@)), e1), 8, p.n)
            &&& smat(r.1@, 8, 8) == e2
        }),
        r.2 <= final(c1)@.len(),
        r.2 as int % rate(set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(c1)@.take(r.2 as int), rate(set)),
))]
#[expect(clippy::too_many_arguments, reason = "a product and a sponge")]
fn packed_product<'a>(
    engine: Engine,
    set: ParamSet,
    generator: &Generator,
    seed_se: &[u8],
    c1: &mut [u8],
    product: &mut [u8],
    stream: &'a mut [u8],
    scratch: &mut [u8],
    a: &mut [u64; 25],
) -> (&'a [u8], &'a [u8], usize) {
    let wide = set.wide_len();
    let mut state = State::zeroed();
    let (b, none): (&mut [u64; 25], &[u8]) = (&mut state.a, &[]);
    proof! {
        lemma_noise_len(set);
    }
    let lead = begin_noise(engine, set, 0x96, seed_se, b, stream, a, none);
    proof_decl! {
        let ghost n = params(set).n;
        let ghost m = n as int;
        let ghost begun = stream@;
        let ghost whole = shake(params(set), seq![0x96u8] + seed_se@, 8 * begun.len());
    }
    let (s1, rest) = stream.split_at_mut(wide);
    proof! {
        assert(s1@ =~= begun.take(wide as int));
        assert(rest@ =~= begun.skip(wide as int));
    }
    let cdf = set.table();
    kernel::sample(s1, &cdf);
    proof! {
        lemma_sampled_part(set, cdf@, whole, s1@, 0, 8, n);
    }
    let done = lead - wide;
    let absorbed = product::cipher_matrix(
        engine, set, generator, c1, s1, &cdf, scratch, product, b, rest, done, a,
    );
    proof_decl! {
        let ghost after = rest@;
        let ghost e1 = samples_of(cdf@, whole.subrange(16 * m, 32 * m));
    }
    let (_, rest) = rest.split_at_mut(wide);
    let (e2, _) = rest.split_at_mut(SMALL_LEN);
    proof! {
        assert(whole.skip(16 * m).take(16 * m) =~= whole.subrange(16 * m, 32 * m));
        assert(e2@ =~= after.skip(16 * m).take(128));
        assert(whole.skip(16 * m).skip(16 * m).take(128) =~= whole.subrange(32 * m, 32 * m + 128));
    }
    kernel::sample(e2, &cdf);
    proof! {
        lemma_samples_of(cdf@, whole.subrange(16 * m, 32 * m));
        lemma_noise(set, cdf@, seed_se@, whole, s1@, e1, e2@);
        lemma_sa(set, generator.seed@, s1@, e1, after.take(16 * m));
    }
    (s1, e2, absorbed)
}

/// Encrypts `u` with the noise of `seed_se` into `c1` and `c2`. Returns how many bytes of `c1` the
/// state `a` has absorbed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pk.wf(),
        u@.len() == params(pk.set).len_sec / 8,
        seed_se@.len() == params(pk.set).len_se / 8,
        old(c1)@.len() == spec::packed_len(params(pk.set)),
        old(c2)@.len() == spec::c2_len(params(pk.set)),
        old(a)@ == zero_lanes(),
    ensures
        final(c1)@.len() == old(c1)@.len(),
        final(c2)@.len() == old(c2)@.len(),
        final(c1)@ == pack(params(pk.set), encrypt(params(pk.set), pk.pk@, u@, seed_se@).0, 8, params(pk.set).n),
        final(c2)@ == pack(params(pk.set), encrypt(params(pk.set), pk.pk@, u@, seed_se@).1, 8, 8),
        r <= final(c1)@.len(),
        r as int % rate(pk.set) as int == 0,
        final(a)@ == absorb_blocks(zero_lanes(), final(c1)@.take(r as int), rate(pk.set)),
))]
fn encrypt_packed(
    engine: Engine,
    pk: &PublicKey,
    u: &[u8],
    seed_se: &[u8],
    c1: &mut [u8],
    c2: &mut [u8],
    a: &mut [u64; 25],
) -> usize {
    let (form, set) = (engine.form, pk.set);
    let scratch_len = product::scratch_len(form, set);
    let mut space = Heap::new(scratch_len + work_len(set) + 2 * ALIGN_SLACK);
    let (scratch, rest) = aligned(space.bytes_mut()).split_at_mut(scratch_len);
    let (product, rest) = aligned(rest).split_at_mut(set.wide_len());
    let (vt, rest) = rest.split_at_mut(SMALL_LEN);
    let (c, stream) = rest.split_at_mut(SMALL_LEN);
    let generator = &pk.generator;
    let (s1, e2, absorbed) = packed_product(
        engine, set, generator, seed_se, c1, product, stream, scratch, a,
    );
    message_matrix(form, pk, u, s1, e2, scratch, vt, c);
    proof! {
        lemma_sizes(set);
        reveal(encrypt);
    }
    proof_with! { Ghost(8), Ghost(8) }
    codec::pack(set, c2, c);
    absorbed
}

/// Encrypts `u` with the noise of `seed_se` and returns the parts of `work` that hold `B'` and `C`.
/// Beside that, `a` absorbs `input`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pk.wf(),
        u@.len() == params(pk.set).len_sec / 8,
        seed_se@.len() == params(pk.set).len_se / 8,
        old(product)@.len() == 16 * params(pk.set).n,
        old(product)@.len() + old(work)@.len() == work_len_spec(pk.set),
        old(scratch)@.len() == product::spec_scratch_len(engine.form, pk.set),
        input@.len() as int % rate(pk.set) as int == 0,
        input@.len() <= spec::ct_len(params(pk.set)),
    ensures
        final(product)@.len() == old(product)@.len(),
        r.0@.len() == 16 * params(pk.set).n,
        r.1@.len() == 128,
        (mat(params(pk.set), r.0@, 8, params(pk.set).n), mat(params(pk.set), r.1@, 8, 8))
            == encrypt(params(pk.set), pk.pk@, u@, seed_se@),
        final(a)@ == absorb_blocks(old(a)@, input@, rate(pk.set)),
))]
#[expect(clippy::too_many_arguments, reason = "an encryption and a sponge")]
fn encrypt_into<'a>(
    engine: Engine,
    pk: &PublicKey,
    u: &[u8],
    seed_se: &[u8],
    product: &mut [u8],
    work: &'a mut [u8],
    scratch: &mut [u8],
    a: &mut [u64; 25],
    input: &[u8],
) -> (&'a [u8], &'a [u8]) {
    let (form, set) = (engine.form, pk.set);
    proof! {
        lemma_params(set);
        lemma_sizes(set);
    }
    let (vt, rest) = work.split_at_mut(SMALL_LEN);
    let (c, stream) = rest.split_at_mut(SMALL_LEN);
    let generator = &pk.generator;
    let (s1, b1, e2) = noisy_product(
        engine, set, generator, seed_se, product, stream, scratch, a, input,
    );
    message_matrix(form, pk, u, s1, e2, scratch, vt, c);
    proof! {
        reveal(encrypt);
    }
    (b1, c)
}

/// `seedSE` and `k`, written to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        pk.wf(),
        u@.len() == params(pk.set).len_sec / 8,
        salt@.len() == params(pk.set).len_salt / 8,
    ensures
        r.0@.len() == params(pk.set).len_se / 8,
        r.1@.len() == params(pk.set).len_sec / 8,
        (r.0@, r.1@) == cut(
            derive(params(pk.set), pk.pkh@.take((params(pk.set).len_sec / 8) as int), u@, salt@),
            params(pk.set).len_se / 8,
        ),
))]
fn derive_into<'a>(
    engine: Engine,
    pk: &PublicKey,
    u: &[u8],
    salt: &[u8],
    out: &'a mut [u8; DERIVED_MAX],
) -> (&'a [u8], &'a [u8]) {
    let set = pk.set;
    let (pkh, _) = pk.pkh.split_at(set.sec_len());
    let (g, _) = out.split_at_mut(set.se_len() + set.sec_len());
    hash::short(engine.perm, set, pkh, u, salt, g);
    let r = g.split_at(set.se_len());
    proof! {
        let p = params(set);
        assert(pkh@ =~= pk.pkh@.take(pkh@.len() as int));
        assert(g@ == derive(p, pkh@, u@, salt@));
        assert(r.0@ =~= cut(g@, p.len_se / 8).0);
        assert(r.1@ =~= cut(g@, p.len_se / 8).1);
    }
    r
}

/// `(c, ss) := Encaps(pk)` with the values `u` and `salt`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        pk.wf(),
        u@.len() == params(pk.spec_set()).len_sec / 8,
        salt@.len() == params(pk.spec_set()).len_salt / 8,
        old(ct)@.len() == spec::ct_len(params(pk.spec_set())),
        old(ss)@.len() == params(pk.spec_set()).len_sec / 8,
    ensures
        final(ct)@.len() == old(ct)@.len(),
        final(ss)@.len() == old(ss)@.len(),
        (final(ct)@, final(ss)@) == spec::encaps(params(pk.spec_set()), pk.spec_bytes(), u@, salt@),
))]
#[inline(never)]
pub(crate) fn encaps(
    form: Form,
    pk: &PublicKey,
    u: &[u8],
    salt: &[u8],
    ct: &mut [u8],
    ss: &mut [u8],
) {
    let _op = Operation::begin_dit();
    let _steady = SteadyMultiply::begin();
    let engine = Engine::new(form);
    let set = pk.set;
    proof! {
        lemma_params(set);
        lemma_sizes(set);
    }
    let mut derived = SecretBuf::<DERIVED_MAX>::zeroed();
    let (seed_se, k) = derive_into(engine, pk, u, salt, &mut derived.b);

    let (c1, rest) = ct.split_at_mut(set.packed_len());
    let (c2, c_salt) = rest.split_at_mut(set.c2_len());
    let mut a = State::zeroed();
    let done = encrypt_packed(engine, pk, u, seed_se, c1, c2, &mut a.a);
    c_salt.copy_from_slice(salt);
    // The ciphertext is what the caller sends.
    declassify(ct);
    proof! {
        assert(ct@.take(done as int) =~= c1@.take(done as int));
    }
    hash::resume(engine, set, &mut a.a, done, ct, k, ss);
    proof! {
        let p = params(set);
        lemma_encaps(p, pk.pk@, u@, salt@);
        assert(ct@ =~= c1@ + c2@ + salt@);
    }
}

/// Unpacks `B'` and `C` from `c1` and `c2`, and `u := Decode(C - B' S)` for `S^T` in `st`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        st@.len() == 16 * params(set).n,
        all_small(st@),
        c1@.len() == spec::packed_len(params(set)),
        c2@.len() == spec::c2_len(params(set)),
        old(b1)@.len() == 16 * params(set).n,
        old(c)@.len() == 128,
        old(m)@.len() == 128,
        old(scratch)@.len() == product::spec_scratch_len(form, set),
        old(u)@.len() == params(set).len_sec / 8,
    ensures
        final(b1)@.len() == old(b1)@.len(),
        final(c)@.len() == 128,
        final(scratch)@.len() == old(scratch)@.len(),
        final(u)@.len() == old(u)@.len(),
        mat(params(set), final(b1)@, 8, params(set).n) == unpack(params(set), c1@, 8, params(set).n),
        mat(params(set), final(c)@, 8, 8) == unpack(params(set), c2@, 8, 8),
        final(u)@ == decrypt(
            params(set),
            spec::st_from_bytes(params(set), st@),
            unpack(params(set), c1@, 8, params(set).n),
            unpack(params(set), c2@, 8, 8),
        ),
))]
#[expect(
    clippy::too_many_arguments,
    reason = "the parts of a ciphertext and of the memory"
)]
fn decrypt_into(
    form: Form,
    set: ParamSet,
    st: &[u8],
    c1: &[u8],
    c2: &[u8],
    b1: &mut [u8],
    c: &mut [u8],
    m: &mut [u8],
    scratch: &mut [u8],
    u: &mut [u8],
) {
    proof! {
        lemma_sizes(set);
    }
    proof_with! { Ghost(8), Ghost(params(set).n) }
    codec::unpack(set, b1, c1);
    proof_with! { Ghost(8), Ghost(8) }
    codec::unpack(set, c, c2);
    product::prepare(form, set, scratch, st);
    product::dot8(form, set, m, b1, st, scratch);
    codec::decode_difference(set, u, c, m);
    proof! {
        lemma_bs(set, b1@, st@, m@);
        lemma_st_bytes(set, st@);
        reveal(decrypt);
    }
}

/// A copy of the received `B'` where unpacking it again costs more than keeping it, else nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@.len() == 0 || r@ == b1@))]
fn keep(set: ParamSet, b1: &[u8]) -> Vec<u8> {
    let len = if set.log_q() == 16 { 0 } else { b1.len() };
    let mut kept: Vec<u8> = alloc::vec![0; len];
    let (part, _) = b1.split_at(len);
    kept.as_mut_slice().copy_from_slice(part);
    proof! {
        assert(len == b1@.len() ==> kept@ =~= b1@);
    }
    kept
}

/// The received `B'`: `kept` if it holds it, else `c1` unpacked into `space`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        c1@.len() == spec::packed_len(params(set)),
        old(space)@.len() == 16 * params(set).n,
        kept@.len() == 0 || (kept@.len() == 16 * params(set).n
            && mat(params(set), kept@, 8, params(set).n) == unpack(params(set), c1@, 8, params(set).n)),
    ensures
        r@.len() == 16 * params(set).n,
        mat(params(set), r@, 8, params(set).n) == unpack(params(set), c1@, 8, params(set).n),
))]
fn received<'a>(set: ParamSet, kept: &'a [u8], c1: &[u8], space: &'a mut [u8]) -> &'a [u8] {
    if !kept.is_empty() {
        return kept;
    }
    proof! {
        lemma_sizes(set);
    }
    proof_with! { Ghost(8), Ghost(params(set).n) }
    codec::unpack(set, space, c1);
    space
}

/// Zero exactly when both pairs of matrices are equal.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        b1@.len() == 16 * params(set).n,
        b2@.len() == b1@.len(),
        c1@.len() == 128,
        c2@.len() == 128,
    ensures
        (r == 0) == (mat(params(set), b1@, 8, params(set).n) == mat(params(set), b2@, 8, params(set).n)
            && mat(params(set), c1@, 8, 8) == mat(params(set), c2@, 8, 8)),
))]
fn compare(set: ParamSet, b1: &[u8], b2: &[u8], c1: &[u8], c2: &[u8]) -> u64 {
    proof_with! { Ghost(8), Ghost(params(set).n) }
    let d1 = codec::difference(set, b1, b2);
    proof_with! { Ghost(8), Ghost(8) }
    let d2 = codec::difference(set, c1, c2);
    let diff = d1 | d2;
    proof! {
        assert((diff == 0) == (d1 == 0 && d2 == 0)) by (bit_vector)
            requires
                diff == d1 | d2,
        ;
    }
    diff
}

/// `ss := Decaps(c, sk)`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        sk.wf(),
        ct@.len() == spec::ct_len(params(sk.spec_public().spec_set())),
        old(ss)@.len() == params(sk.spec_public().spec_set()).len_sec / 8,
    ensures
        final(ss)@.len() == old(ss)@.len(),
        final(ss)@ == spec::decaps(params(sk.spec_public().spec_set()), ct@, sk.spec_bytes()),
))]
#[inline(never)]
pub(crate) fn decaps(form: Form, sk: &SecretKey, ct: &[u8], ss: &mut [u8]) {
    let _op = Operation::begin_dit();
    let _steady = SteadyMultiply::begin();
    let engine = Engine::new(form);
    let pk = &sk.public;
    let set = pk.set;
    proof! {
        lemma_params(set);
        lemma_sizes(set);
    }
    let (wide, sec) = (set.wide_len(), set.sec_len());
    let (c1, rest) = ct.split_at(set.packed_len());
    let (c2, salt) = rest.split_at(set.c2_len());
    let (s, _, st, _) = parts(set, sk.bytes());
    proof! {
        lemma_support_words(set, st@);
    }

    let scratch_len = product::scratch_len(form, set);
    let mut space = Heap::new(2 * SMALL_LEN + scratch_len + work_len(set) + 2 * ALIGN_SLACK);
    let (m, rest) = aligned(space.bytes_mut()).split_at_mut(SMALL_LEN);
    let (c, rest) = rest.split_at_mut(SMALL_LEN);
    let (scratch, rest) = rest.split_at_mut(scratch_len);
    // One buffer holds the received `B'`, then a product, to keep the memory in use small.
    let (shared, work) = aligned(rest).split_at_mut(wide);

    let mut message = SecretBuf::<SEC_MAX>::zeroed();
    let (u, _) = message.b.split_at_mut(sec);
    decrypt_into(form, set, st, c1, c2, shared, c, m, scratch, u);
    let kept = keep(set, shared);

    let mut derived = SecretBuf::<DERIVED_MAX>::zeroed();
    let (seed_se, k) = derive_into(engine, pk, u, salt, &mut derived.b);

    let mut a = State::zeroed();
    let (front, _) = hash::whole_blocks(set, ct);
    let (b2, c_again) = encrypt_into(
        engine, pk, u, seed_se, shared, work, scratch, &mut a.a, front,
    );
    let b1 = received(set, kept.as_slice(), c1, shared);
    let diff = compare(set, b1, b2, c, c_again);
    let mut chosen = SecretBuf::<SEC_MAX>::zeroed();
    let (k_hat, _) = chosen.b.split_at_mut(sec);
    codec::select(diff, k_hat, k, s);
    proof! {
        assert(ct@.take(front@.len() as int) =~= front@);
    }
    hash::resume(engine, set, &mut a.a, front.len(), ct, k_hat, ss);
    proof! {
        let p = params(set);
        lemma_dimensions(set);
        lemma_decaps(p, ct@, s@, pk.pk@, st@, pk.pkh@.take(sec as int));
        assert(c1@ =~= cut(ct@, spec::packed_len(p)).0);
        assert(c2@ =~= cut(cut(ct@, spec::packed_len(p)).1, spec::c2_len(p)).0);
        assert(salt@ =~= cut(cut(ct@, spec::packed_len(p)).1, spec::c2_len(p)).1);
    }
}
