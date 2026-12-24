import Refine.Ogive.Proof.Keygen.Tools
import Refine.Ogive.Statement.Keygen
import Refine.Mldsa.Proof.Pack
/-! # Lengths, and packed images -/
noncomputable section
namespace Refine.Ogive
open Keygen
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly AllRed read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns}
variable {x : describe.Terms} {τ : Terms}

/-! ## Blocks by dealer -/
omit X in
theorem Terms.Fit.dealt_le (h : τ.Fit) (j : ℕ) : (τ.dealt j).length ≤ 5 := by
  have := h.N; have := h.blocks_length
  refine (List.length_filter_le _ _).trans ?_
  split at this <;> simp_all
omit X in
theorem Terms.Fit.sent_le (h : τ.Fit) (i j : ℕ) : (τ.sent i j).length ≤ 5 := (List.length_filter_le _ _).trans (h.dealt_le i)
omit X in
theorem Terms.Fit.idsLen_le (h : τ.Fit) (j : ℕ) : τ.idsLen j ≤ 1088 := by
  have := h.N; have := h.dealt_le j
  unfold Terms.idsLen; split <;> omega
theorem dealt_spec' (h : IsTerms x τ) (j : U16) : sets.dealt x.blocks.deref j ⦃ r => nats r.val = τ.dealt j.val ⦄ :=
  spec_mono (dealt_spec _ j) fun r hr => by rw [hr, deref_val, h.blocks]; rfl
theorem sent_spec (h : IsTerms x τ) (i j : U16) : transcript.sent x i j ⦃ r => nats r.val = τ.sent i.val j.val ⦄ := by
  unfold transcript.sent
  refine spec_bind (dealt_spec' h i) fun v hv => spec_mono (without_spec _ j) fun r hr => ?_
  rw [hr, deref_val, hv]; rfl
theorem ids_len_spec (h : IsTerms x τ) (j : U16) (hj : j.val ≤ τ.N) : transcript.ids_len x j ⦃ r => r.val = τ.idsLen j.val ⦄ := by
  unfold transcript.ids_len Terms.idsLen
  have := usize_big; have := h.fit.N; have := h.fit.dealt_le j.val; have := h.N
  rw [seeded_eq h, bind_tc_ok]
  refine spec_bind (Pₘ := fun i : Usize => i.val = if τ.form = .three then (τ.dealt j.val).length else τ.N - j.val + 1) ?_ fun i hi => ?_
  · split <;> rename_i c
    · rw [if_pos (of_decide_eq_true c)]
      exact spec_bind (dealt_spec' h j) fun v hv => (spec_ok _).2 (by rw [← hv]; simp)
    · rw [if_neg fun e => c (decide_eq_true e)]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      simp; omega
  · have : i.val ≤ 17 := by rw [hi]; split <;> omega
    step as ⟨r, hr⟩
    rw [hr, hi]

/-! ## Packed polynomials -/
omit X in
theorem number_bit (b : Bytes) (p : ℕ) : (Fips204.Pack.number b).testBit p = bitAt b p := by
  have a := Fips204.getD_bits (Fips204.bytesToBits b) p
  rw [Fips204.bitsToInteger_bytesToBits, Fips204.bytesToBits_getD] at a
  rw [Nat.testBit_eq_decide_div_mod_eq, ← a, bitAt]
  cases Nat.testBit _ _ <;> simp
omit X in
theorem bit_pack (v : List Bool) (p : ℕ) : bitAt (Fips204.bitsToBytes v) p = v.getD p false := by
  have a := Fips204.getD_bits (Fips204.bytesToBits (Fips204.bitsToBytes v)) p
  rw [Fips204.bitsToInteger_bytesToBits, Fips204.number_bitsToBytes, ← Fips204.getD_bits, Fips204.bytesToBits_getD] at a
  revert a; unfold bitAt
  cases v.getD p false <;> cases Nat.testBit _ _ <;> simp
omit X in
theorem bitsToBytes_eq (v : List Bool) : Fips204.bitsToBytes v = bitString v :=
  bits_ext (by simp [Fips204.bitsToBytes]) fun e => by rw [bit_pack, bitAt_bitString]
omit X in
theorem integerToBits_eq (y w : ℕ) : Fips204.integerToBits y w = lowBits w y :=
  (Fips204.integerToBits_form y w).trans <| List.map_congr_left fun i _ => by rw [Nat.testBit_eq_decide_div_mod_eq]
omit X in
/-- SimpleBitPack on a polynomial of words is pack. -/
theorem simpleBitPack_eq (w : Poly) (b : ℕ) :
    Fips204.simpleBitPack (Mldsa.ri w) (2 ^ b - 1) = pack b (upTo 256 fun j => (w.val[j]!).val) := by
  rw [Fips204.simpleBitPack, Mldsa.bitlen_mask, bitsToBytes_eq, pack]
  refine congrArg bitString ?_
  have : (Mldsa.ri w).toList = (upTo 256 fun j => (w.val[j]!).val).map Int.ofNat := by
    refine List.ext_getElem (by simp) fun j h1 _ => ?_
    have : j < 256 := by simpa using h1
    simp [upTo, Mldsa.ri_getElem _ _ this]
  rw [this, List.flatMap_map]
  exact List.flatMap_congr fun y _ => integerToBits_eq _ _
omit X in
theorem unpack_field (y : Slice U8) (i : Usize) (bits : U32) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hy : i.val + 32 * bits.val ≤ y.val.length) : mldsa.encode.unpack y i bits ⦃ w =>
      ∀ j < 256, (w.val[j]!).val = field (bytes y.val) (8 * i.val + bits.val * j) bits.val ⦄ := by
  refine spec_mono (Mldsa.unpack_spec y i bits h1 h32 hy) fun w hw j hj => ?_
  have e := Fips204.simpleBitUnpack_get (part (bytes y.val) i.val (32 * bits.val)) (2 ^ bits.val - 1) ⟨j, hj⟩
  rw [← hw.2, Fin.getElem_fin, Mldsa.ri_getElem _ _ hj, Mldsa.bitlen_mask] at e
  rw [Int.ofNat_inj.1 e]
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, number_bit, field_testBit]
  by_cases c : k < bits.val
  · have h1 : k + bits.val * j < 256 * bits.val := by nlinarith
    dsimp only
    rw [show 8 * i.val + bits.val * j + k = 8 * i.val + (k + bits.val * j) by ring]
    generalize k + bits.val * j = s at h1
    simp only [bitAt, part, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, show s / 8 < 32 * bits.val by omega, if_true,
      show (8 * i.val + s) / 8 = i.val + s / 8 by omega, show (8 * i.val + s) % 8 = s % 8 by omega]
  · simp [c]
theorem unpacked_spec (b : Slice U8) : transcript.unpacked b ⦃ r => r.val.length = b.val.length / 736 ∧
    ∀ p < 256 * (b.val.length / 736), word r.val p = unpackQ (bytes b.val) p ⦄ := by
  have big := b.property
  unfold transcript.unpacked transcript.unpacked_loop
  step as ⟨n, hn⟩
  step as ⟨n', hn'⟩
  have hn' : n'.val = b.val.length / 736 := by simpa using hn'
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.val.length = k ∧
    ∀ l < k, ∀ i < 256, ((r.val[l]!).val[i]!).val = unpackQ (bytes b.val) (256 * l + i)) _ _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    refine spec_bind (unpack_field b i 23#u32 (by decide) (by decide) (by show _ + 32 * 23 ≤ _; omega)) fun w hw => ?_
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, a1], fun m hm j hj => ?_⟩
    by_cases c : m = l.val
    · rw [c, hr, getElem!_pos (r.val ++ [w]) _ (by simp [a1]), List.getElem_append_right (by omega)]
      simp only [a1, Nat.sub_self, List.getElem_cons_zero, hw j hj, hi, unpackQ]
      exact congrArg (field _ · 23) (by show 8 * (736 * l.val) + 23 * j = _; ring)
    · rw [← a2 m (by omega) j hj, hr, getElem!_pos (r.val ++ [w]) _ (by simp; omega), List.getElem_append_left (by omega),
        getElem!_pos r.val m (by omega)]
  · rintro it it' r en ⟨a1, a2⟩
    unfold nextOf at en
    simp only [transcript.unpacked_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by rw [a1, hn'], fun p hp => ?_⟩
    rw [word, a2 _ (by omega) _ (by omega), Nat.div_add_mod]
end Refine.Ogive
