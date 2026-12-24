//! A sponge and SHAKE128 over it, proved to FIPS 202, for `frodo::portable`.

use super::*;
use crate::error::refuse;
use crate::secret::wipe_lanes;

/// Zeroes a state's lanes with stores that the optimiser may not remove.
#[cfg_attr(verus_keep_ghost, verus_spec(ensures final(a)@ == zero_lanes()))]
#[inline]
fn wipe(a: &mut [u64; LANES]) {
    wipe_lanes(a);
    proof! {
        assert(a@ =~= zero_lanes());
    }
}

/// One sponge. The lanes are worked in place from `new` to `Drop`; no method copies them out of
/// `self`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Sponge {
    a: [u64; LANES],
    rate: usize,
    pad: u8,
    /// Absorbing: bytes of the current block absorbed, `< rate` (a full block is permuted, never
    /// held). Squeezing: bytes of the current block already read, `0 ..= rate`; at `rate` the next
    /// read permutes first.
    pos: usize,
    /// Whether the absorbing phase has ended (the padding is in and the state permuted).
    squeezing: bool,
    perm: Perm,
    /// Ghost: every byte absorbed, in order.
    #[cfg(verus_keep_ghost_body)]
    msg: Ghost<Seq<u8>>,
    /// Ghost: permutations applied since the absorbing phase ended.
    #[cfg(verus_keep_ghost_body)]
    blocks: Ghost<nat>,
}

#[cfg(verus_keep_ghost)]
verus! {

impl Sponge {
    /// Absorbing: the lanes are the message absorbed byte by byte and the position agrees.
    /// Squeezing: the lanes are the finalized state permuted `blocks` more times and the read
    /// position sits inside the current block.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& valid_rate(self.rate as nat)
        &&& valid_suffix(self.pad)
        &&& if self.squeezing {
            &&& self.pos <= self.rate
            &&& self.a@ == iter_p(finalized(self.msg@, self.rate as nat, self.pad), self.blocks@)
        } else {
            &&& self.pos < self.rate
            &&& self.pos == self.msg@.len() as int % (self.rate as int)
            &&& self.a@ == absorbed(self.msg@, self.rate as nat)
        }
    }

    /// [`Self::wf`] over `sponge_rate`.
    pub(crate) closed spec fn wf_any_rate(&self) -> bool {
        &&& sponge_rate(self.rate as nat)
        &&& valid_suffix(self.pad)
        &&& if self.squeezing {
            &&& self.pos <= self.rate
            &&& self.a@ == iter_p(finalized(self.msg@, self.rate as nat, self.pad), self.blocks@)
        } else {
            &&& self.pos < self.rate
            &&& self.pos == self.msg@.len() as int % (self.rate as int)
            &&& self.a@ == absorbed(self.msg@, self.rate as nat)
        }
    }

    /// The message absorbed.
    pub(crate) closed spec fn msg(&self) -> Seq<u8> {
        self.msg@
    }

    /// Whether the sponge is still absorbing.
    pub(crate) closed spec fn absorbing(&self) -> bool {
        !self.squeezing
    }

    /// Output bytes read so far (once squeezing).
    pub(crate) closed spec fn taken(&self) -> nat {
        self.blocks@ * (self.rate as nat) + self.pos as nat
    }

    /// Permutations since the absorbing phase ended (once squeezing).
    pub(crate) closed spec fn perm_count(&self) -> nat {
        self.blocks@
    }

    /// The rate in bytes.
    pub(crate) closed spec fn spec_rate(&self) -> nat {
        self.rate as nat
    }

    /// The first padding byte (the function's suffix).
    pub(crate) closed spec fn spec_pad(&self) -> u8 {
        self.pad
    }

    /// The whole output stream this sponge yields: FIPS 202's sponge over its message, to any
    /// length.
    pub(crate) open spec fn output(&self, n: nat) -> Seq<u8> {
        sponge(self.msg(), self.spec_rate(), self.spec_pad(), n)
    }
}

} // verus!

impl Sponge {
    /// The sponge that has absorbed nothing, at `rate` bytes per block with first padding byte
    /// `pad`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sponge_rate(rate as nat),
            valid_suffix(pad),
        ensures
            r.wf_any_rate(),
            valid_rate(rate as nat) ==> r.wf(),
            r.absorbing(),
            r.msg() == Seq::<u8>::empty(),
            r.spec_rate() == rate,
            r.spec_pad() == pad,
    ))]
    #[inline]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    fn new(rate: usize, pad: u8) -> Self {
        let a = [0u64; LANES];
        proof! {
            assert(a@ =~= zero_lanes());
            assert(absorbed(Seq::<u8>::empty(), rate as nat) == zero_lanes());
            vstd::arithmetic::div_mod::lemma_small_mod(0, rate as nat);
        }
        proof_with! { msg: Ghost(Seq::empty()), blocks: Ghost(0nat) }
        Self {
            a,
            rate,
            pad,
            pos: 0,
            squeezing: false,
            perm: keccak_detect(),
        }
    }

    /// Absorbs `data`, permuting whenever a block fills (Algorithm 8 step 6).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf_any_rate(),
            old(self).absorbing(),
        ensures
            final(self).wf_any_rate(),
            old(self).wf() ==> final(self).wf(),
            final(self).absorbing(),
            final(self).msg() == old(self).msg() + data@,
            final(self).spec_rate() == old(self).spec_rate(),
            final(self).spec_pad() == old(self).spec_pad(),
    ))]
    fn absorb(&mut self, data: &[u8]) {
        proof_decl! {
            let ghost m0 = self.msg@;
            let ghost r = self.rate as nat;
        }
        let n = data.len();
        let rate = self.rate;
        let perm = self.perm;
        let mut pos = self.pos;
        let mut i = 0usize;
        proof! {
            lemma_absorbing_start(self.a@, m0, data@, r, pos as int);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                n == data@.len(),
                rate == self.rate,
                r == rate as nat,
                sponge_rate(r),
                self.rate == old(self).rate,
                self.pad == old(self).pad,
                self.msg == old(self).msg,
                self.squeezing == old(self).squeezing,
                pos < rate,
                absorbing_at(self.a@, m0 + data@.take(i as int), r, pos as int),
            decreases n - i,
        ))]
        while i < n {
            proof_decl! {
                let ghost before = self.a@;
            }
            proof! {
                lemma_block_position(pos as int, 0, rate as int);
            }
            if pos.is_multiple_of(8) && n - i >= 8 {
                // Every rate is a multiple of eight, so the word cannot straddle the block's end.
                let w = load_le64(data, i);
                let l = pos / 8;
                self.a[l] ^= w;
                proof! {
                    lemma_absorbing_word(before, m0, data@, i as int, r, pos as int);
                }
                i += 8;
                pos += 8;
            } else {
                let b = data[i];
                let l = pos / 8;
                let sh = (8 * (pos % 8)) as u64;
                self.a[l] ^= u64::from(b) << sh;
                proof! {
                    lemma_absorbing_byte(before, m0, data@, i as int, r, pos as int);
                    assert(sh == byte_shift(pos as int));
                    assert(self.a@ =~= xor_byte(before, pos as int, b));
                }
                i += 1;
                pos += 1;
            }
            // Algorithm 8 step 6's permutation, when the bytes just absorbed filled the block.
            if pos == rate {
                proof! {
                    lemma_absorbing_permuted(self.a@, m0 + data@.take(i as int), r);
                }
                permute(perm, &mut self.a);
                pos = 0;
            }
        }
        proof! {
            lemma_absorbing_end(self.a@, m0, data@, r, pos as int);
            self.msg@ = m0 + data@;
        }
        self.pos = pos;
    }

    /// Ends the absorbing phase in place: the padding byte at the message's position, pad10*1's
    /// final 1 at the block's last byte, one permutation. The sponge is squeezing from output byte
    /// 0 afterwards.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf_any_rate(),
            old(self).absorbing(),
        ensures
            final(self).wf_any_rate(),
            old(self).wf() ==> final(self).wf(),
            !final(self).absorbing(),
            final(self).taken() == 0,
            final(self).perm_count() == 0,
            final(self).msg() == old(self).msg(),
            final(self).spec_rate() == old(self).spec_rate(),
            final(self).spec_pad() == old(self).spec_pad(),
    ))]
    #[inline]
    fn finalize(&mut self) {
        let rate = self.rate;
        let pos = self.pos;
        proof! {
            lemma_absorbed_len(self.msg@, rate as nat);
            lemma_block_position(pos as int, 0, rate as int);
        }
        let l = pos / 8;
        let sh = (8 * (pos % 8)) as u64;
        self.a[l] ^= u64::from(self.pad) << sh;
        let last = (rate - 1) / 8;
        let sh_last = (8 * ((rate - 1) % 8)) as u64;
        self.a[last] ^= 0x80u64 << sh_last;
        proof! {
            assert(sh == byte_shift(pos as int) && sh_last == byte_shift(rate - 1));
            assert(0x80u64 == 0x80u8 as u64);
            assert(self.a@ =~= xor_byte(
                xor_byte(absorbed(self.msg@, rate as nat), pos as int, self.pad),
                rate as int - 1,
                0x80u8,
            ));
            lemma_finalize(self.msg@, rate as nat, self.pad);
        }
        permute(self.perm, &mut self.a);
        self.pos = 0;
        self.squeezing = true;
        proof! {
            self.blocks@ = 0nat;
            assert(iter_p(finalized(self.msg@, rate as nat, self.pad), 0) == self.a@);
        }
    }

    /// Fills `out` with bytes `taken .. taken + out.len()` of the output, so that successive reads
    /// concatenate to one long read.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf_any_rate(),
            !old(self).absorbing(),
        ensures
            final(self).wf_any_rate(),
            old(self).wf() ==> final(self).wf(),
            !final(self).absorbing(),
            final(self).msg() == old(self).msg(),
            final(self).spec_rate() == old(self).spec_rate(),
            final(self).spec_pad() == old(self).spec_pad(),
            final(self).taken() == old(self).taken() + old(out)@.len(),
            final(out)@.len() == old(out)@.len(),
            final(out)@ == final(self).output(final(self).taken()).skip(old(self).taken() as int),
    ))]
    fn read(&mut self, out: &mut [u8]) {
        proof_decl! {
            let ghost r = self.rate as nat;
            let ghost s0 = finalized(self.msg@, r, self.pad);
            let ghost t0 = self.taken();
            let ghost mut blocks: nat = self.blocks@;
        }
        let n = out.len();
        let rate = self.rate;
        let perm = self.perm;
        let mut off = self.pos;
        let mut i = 0usize;
        proof! {
            lemma_absorb_blocks_len(zero_lanes(), pad(self.msg@, r, self.pad), r);
            lemma_iter_p_len(s0, blocks);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                n == out@.len(),
                rate == self.rate,
                r == rate as nat,
                sponge_rate(r),
                self.rate == old(self).rate,
                self.msg == old(self).msg,
                self.pad == old(self).pad,
                self.squeezing,
                s0 == finalized(self.msg@, r, self.pad),
                s0.len() == LANES,
                off <= rate,
                self.a@ == iter_p(s0, blocks),
                blocks * r + off == t0 + i,
                forall|t: int| 0 <= t < i ==> #[trigger] out@[t] == stream_byte(s0, r, t0 + t),
            decreases n - i,
        ))]
        while i < n {
            // Algorithm 8 step 9: the block is exhausted and more output is wanted.
            if off == rate {
                permute(perm, &mut self.a);
                off = 0;
                proof! {
                    lemma_iter_p_step(s0, blocks);
                    blocks = blocks + 1;
                    assert(blocks * r + off == t0 + i) by (nonlinear_arith)
                        requires
                            (blocks - 1) * r + r == t0 + i,
                            off == 0,
                    ;
                }
            }
            proof! {
                lemma_iter_p_len(s0, blocks);
                lemma_block_position(off as int, blocks as int, rate as int);
            }
            if off.is_multiple_of(8) && n - i >= 8 {
                let v = self.a[off / 8];
                store_le64(out, i, v);
                proof! {
                    assert forall|t: int| 0 <= t < i + 8 implies #[trigger] out@[t] == stream_byte(s0, r, t0 + t) by {
                        if t >= i {
                            let k = t - i;
                            lemma_block_position(off as int + k, blocks as int, rate as int);
                            lemma_lane_bytes(self.a@, off as int, k);
                            assert(t0 + t == blocks * r + (off + k));
                            assert(((t0 + t) / (r as int)) as nat == blocks && (t0 + t) % (r as int) == off + k);
                            assert(stream_byte(s0, r, t0 + t) == state_byte(self.a@, off + k));
                            assert(out@[t] == ((v >> ((8 * (t - i)) as u64)) & 0xff) as u8);
                        }
                    }
                    assert(blocks * r + (off + 8) == t0 + i + 8);
                }
                i += 8;
                off += 8;
            } else {
                let sh = (8 * (off % 8)) as u64;
                out[i] = ((self.a[off / 8] >> sh) & 0xff) as u8;
                proof! {
                    assert(sh == byte_shift(off as int));
                    assert(t0 + i == blocks * r + off);
                    assert(((t0 + i) / (r as int)) as nat == blocks && (t0 + i) % (r as int) == off);
                    assert(out@[i as int] == stream_byte(s0, r, t0 + i));
                }
                i += 1;
                off += 1;
            }
        }
        proof! {
            self.blocks@ = blocks;
            lemma_squeeze_is_stream(s0, r, t0 + n as nat);
            assert(out@ =~= stream(s0, r, t0 + n as nat).skip(t0 as int));
        }
        self.pos = off;
    }

    /// Zeroes the lanes (what `Drop` runs).
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures final(self).a@ == zero_lanes()))]
    #[inline]
    fn erase(&mut self) {
        wipe(&mut self.a);
        self.pos = 0;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(external))]
impl Drop for Sponge {
    fn drop(&mut self) {
        self.erase();
    }
}

/// An incremental SHAKE128 (FIPS 202 §6.2).
///
/// [`update`](Self::update) absorbs until the first [`read`](Self::read), which pads and permutes,
/// and each `read` from then on continues the output where the last stopped. Worked in place and
/// wiped on drop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Shake128(Sponge);

#[cfg(verus_keep_ghost)]
verus! {

impl View for Shake128 {
    type V = Seq<u8>;

    /// The message absorbed.
    closed spec fn view(&self) -> Seq<u8> {
        self.0.msg()
    }
}

impl Shake128 {
    /// The state is a SHAKE128 sponge over `self@`.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.0.wf() && self.0.spec_rate() == RATE_128 && self.0.spec_pad() == SHAKE_PAD
    }

    /// Whether no output has been read yet, so that `update` may still absorb.
    pub(crate) closed spec fn absorbing(&self) -> bool {
        self.0.absorbing()
    }

    /// Output bytes read so far.
    pub(crate) closed spec fn taken(&self) -> nat {
        if self.0.absorbing() { 0 } else { self.0.taken() }
    }
}

} // verus!

impl Shake128 {
    /// The XOF over the empty message so far.
    ///
    /// # Panics
    /// On a CPU below the crate's floor; `crate::cpu::try_init` reports that as an error.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.wf(), r.absorbing(), r.taken() == 0, r@ == Seq::<u8>::empty()))]
    #[must_use]
    #[inline]
    #[cfg_attr(verus_keep_ghost, allow(unused, verus_impl_method_marker))]
    pub(crate) fn new() -> Self {
        Self(Sponge::new(RATE_128, SHAKE_PAD))
    }

    /// Absorbs `data`; how the message is split across calls does not matter.
    ///
    /// # Panics
    /// If output has already been [`read`](Self::read): the message is closed by then.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).wf(), old(self).absorbing(),
        ensures final(self).wf(), final(self).absorbing(), final(self).taken() == 0, final(self)@ == old(self)@ + data@,
    ))]
    #[inline]
    pub(crate) fn update(&mut self, data: &[u8]) {
        if self.0.squeezing {
            refuse("sha3", "update after read: the XOF's input is closed");
        }
        self.0.absorb(data);
    }

    /// Fills `out` with the next `out.len()` output bytes. The first read pads and permutes.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).absorbing(),
            final(self)@ == old(self)@,
            final(self).taken() == old(self).taken() + old(out)@.len(),
            final(out)@.len() == old(out)@.len(),
            final(out)@ == spec::shake128(old(self)@, final(self).taken()).skip(old(self).taken() as int),
    ))]
    #[inline]
    pub(crate) fn read(&mut self, out: &mut [u8]) {
        if !self.0.squeezing {
            self.0.finalize();
        }
        self.0.read(out);
    }
}

/// SHAKE128(`data`, 8 · `out.len()`) into `out`.
///
/// # Panics
/// As [`Shake128::new`].
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@ == spec::shake128(data@, old(out)@.len()),
))]
#[inline]
pub(crate) fn shake128(data: &[u8], out: &mut [u8]) {
    let mut x = Shake128::new();
    x.update(data);
    x.read(out);
    proof! {
        assert(Seq::<u8>::empty() + data@ =~= data@);
        assert(out@ =~= spec::shake128(data@, out@.len()).skip(0));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testkit::{oracle, rng::TestRng};

    #[test]
    fn pieces_of_any_length_agree_with_the_reference() {
        let data = TestRng::new(1).bytes(3 * RATE_128 + 20);
        for len in [0, 1, 63, 64, 72, 167, 168, 169, data.len()] {
            let mut expected = [0; 400];
            oracle::shake128(&data[..len], &mut expected);
            for step in [1, 7, 8, 9, 23, 168, 1000] {
                let (mut x, mut out) = (Shake128::new(), [0xa5; 400]);
                data[..len].chunks(step).for_each(|piece| x.update(piece));
                out.chunks_mut(step).for_each(|piece| x.read(piece));
                assert_eq!(out, expected, "{len} {step}");
            }
        }
    }

    #[test]
    fn input_after_output_is_refused_and_the_state_is_wiped() {
        let mut x = core::mem::ManuallyDrop::new(Shake128::new());
        x.read(&mut [0; 3]);
        assert!(std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| x.update(&[1]))).is_err());
        // SAFETY: dropped once, and its fields are plain values that stay readable.
        unsafe { core::mem::ManuallyDrop::drop(&mut x) };
        assert_eq!((x.0.a, x.0.pos), ([0; LANES], 0));
    }
}
