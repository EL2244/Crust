import Refine.Ogive.Proof.Stage.Words
import Refine.Ogive.Proof.Sets.Signer
/-! # The words, veils and keys of a stage -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}

variable {x : link.Link} {G : Link}
theorem words_spec (hX : Computes φ) {f : frame.Framed} {head parts} (hf : IsFrame f head parts) (n : Usize) (hn : n.val ≤ 2 ^ 16) :
    stage.words f n ⦃ r => nats r.val = upTo n.val fun m => number (read (φ.h (Rime.Encoding.frame head parts)) (8 * m) 8) ⦄ := by
  unfold stage.words
  refine spec_bind (size_mul _ _ (by simp; omega)) fun i hi => spec_bind (stream_spec hX hf i) fun b hb => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lz : z.val.length = n.val := lz
  have hi : i.val = 8 * n.val := hi
  have lb : b.val.length = 8 * n.val := by rw [← bytes_length, hb, read_length, hi]
  simp only [wiped_new, bind_tc_ok]
  unfold stage.words_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U8 × alloc.vec.Vec U64) => y.1 = b ∧ y.2.val.length = n.val ∧
    ∀ m < k, (y.2.val[m]!).val = number (read (φ.h (Rime.Encoding.frame head parts)) (8 * m) 8)) _ _ _ _ (by simp) ⟨rfl, lz, by simp⟩ ?_ ?_
  · rintro m it it' ⟨_, out⟩ hm e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    simp only [stage.words_loop.body, e, bind_tc_ok]
    refine spec_bind (size_mul _ _ (by simp; omega)) fun j hj => ?_
    have hj : j.val = 64 * m.val := hj
    have := usize_big
    refine spec_bind (bits_at_spec _ _ _ (by simp) (by simp [hj, lb]; omega) (by simp [hj]; omega)) fun w hw => ?_
    refine spec_bind (vec_put _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb'⟩ => (spec_ok _).2 ⟨_, rfl, rfl, by simp [hb', h1], fun k hk => ?_⟩
    dsimp only
    rw [hb', set_at _ _ _ (by omega)]
    split
    · rename_i c
      rw [hw, deref_val, hb, hj, show 64 * m.val = 8 * (8 * m.val) by omega, show (64#usize).val = 8 * 8 from rfl, field_bytes, num,
        part_read _ _ _ _ _ (by omega), c, Nat.zero_add]
    · exact h2 k (by omega)
  · rintro it it' ⟨_, out⟩ e ⟨rfl, h1, h2⟩
    simp only [stage.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nats_upTo h1 h2⟩
/-- The words that a group reads under a tag on the digest d. -/
theorem link_words (hX : Computes φ) {tag : String} (d : Array U8 64#usize) (n : Usize) (hn : n.val ≤ 2 ^ 16) {β : Type} {k : alloc.vec.Vec U64 → Result β} {post : β → Prop}
    (h : ∀ r : alloc.vec.Vec U64, nats r.val = upTo n.val (G.word φ tag (bytes d.val)) → k r ⦃ post ⦄) {g : frame.Framed}
    (hg : IsFrame g (G.form.head ++ tag) ([G.key, G.pid, le 2 G.set] ++ [bytes d.to_slice.val])) :
    (stage.words g n >>= k) ⦃ post ⦄ :=
  spec_bind (words_spec hX hg n hn) fun r hr => h r (by rw [hr, to_slice_val]; rfl)
omit X in
theorem word_lt (tag d m) : G.word φ tag d m < 2 ^ 64 := by
  have := number_lt (read (G.flow φ tag [d]) (8 * m) 8)
  rwa [read_length] at this
omit X in
theorem above_bit (k w j : ℕ) : (above k w).testBit j = (decide (k + 1 ≤ j) && w.testBit j) := by
  rw [above, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases c : k + 1 ≤ j
  · simp [c, Nat.add_sub_cancel' c]
  · simp [c]
omit X in
/-- The mask of the bits above k. -/
theorem above_spec (k : Usize) (hk : k.val < 64) (w : U64) :
    (~~~ 1#u64 <<< k : Result U64) ⦃ m => (w &&& m).val = above k.val w.val ⦄ := by
  step as ⟨m, hm, hm'⟩
  refine Nat.eq_of_testBit_eq fun j => ?_
  have e : (w &&& m).val = w.val &&& m.val := by simp
  have n1 : (~~~ 1#u64).val = 2 ^ 64 - 2 := by decide
  rw [e, Nat.testBit_and, above_bit, hm, n1, U64.size, U64.numBits_def, UScalarTy.U64_numBits_eq, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  by_cases c : j < 64
  · have b : ∀ i < 64, (2 ^ 64 - 2 : ℕ).testBit i = decide (1 ≤ i) := by decide
    by_cases d : k.val ≤ j
    · rw [b _ (by omega)]
      have : (1 ≤ j - k.val) = (k.val + 1 ≤ j) := propext (by omega)
      simp [c, d, this, Bool.and_comm]
    · have : ¬ k.val + 1 ≤ j := by omega
      simp [d, this]
  · have : w.val.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le w.hBounds (Nat.pow_le_pow_right (by decide) (by simpa using c)))
    simp [this]
omit X in
theorem shl_spec (v : U64) (k : Usize) (hk : k.val < 64) (hv : v.val ≤ 1) : (v <<< k : Result U64) ⦃ m => m.val = v.val * 2 ^ k.val ⦄ := by
  step as ⟨m, hm, hm'⟩
  rw [hm, Nat.shiftLeft_eq, U64.size, U64.numBits_def, UScalarTy.U64_numBits_eq]
  refine Nat.mod_eq_of_lt ?_
  have : 2 ^ k.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  nlinarith
theorem cancelling_spec (hX : Computes φ) (h : IsLink x G) (d : Array U8 64#usize) (s : Usize) (hs : s.val ≤ 64) :
    stage.cancelling x d s ⦃ r => nats r.val = upTo s.val (cancelling φ G (bytes d.val)) ⦄ := by
  unfold stage.cancelling
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX h "cancel") fun f hf => spec_bind (part_spec hX hf _) fun g hg => ?_
  refine link_words hX d s (by omega) (fun m hm => ?_) hg
  obtain ⟨lm, hm⟩ := of_upTo hm
  unfold stage.cancelling_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × U64) => y.1.val.length = s.val ∧
    (∀ j < k, (y.1.val[j]!).val = cancelling φ G (bytes d.val) j) ∧ (∀ j, k ≤ j → y.1.val[j]! = m.val[j]!) ∧
    y.2.val = (List.range k).foldl (fun a j => a ^^^ above j (G.word φ "cancel" (bytes d.val) j)) 0) _ _ _ _ (by simp)
    ⟨lm, by simp, by simp, rfl⟩ ?_ ?_
  · rintro k it it' ⟨v, sum⟩ hk e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [stage.cancelling_loop.body, e, bind_tc_ok, lift, under_eq, and_ones]
    refine spec_bind (vec_at _ _ (by omega)) fun w hw => spec_bind (above_spec k (by omega) w) fun a ha => ?_
    refine spec_bind (shl_spec _ k (by omega) (by decide)) fun b hb => spec_bind (vec_put _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb'⟩ => ?_
    rw [hw, h3 _ le_rfl, hm _ hk, ← h3 _ le_rfl, ← hw] at ha
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb', h1], fun j hj => ?_, fun j hj => ?_, ?_⟩
    · dsimp only
      rw [hb', set_at _ _ _ (by omega)]
      split
      · rename_i c
        have : ((w &&& a) ||| (sum &&& b)).val = (w &&& a).val ||| (sum.val &&& b.val) := by simp
        rw [this, ha, h4, hb, c]; simp [cancelling]
      · exact h2 j (by omega)
    · dsimp only
      rw [hb', set_at _ _ _ (by omega), if_neg (by omega)]; exact h3 j (by omega)
    · have : (sum ^^^ (w &&& a)).val = sum.val ^^^ (w &&& a).val := by simp
      rw [List.range_succ, List.foldl_concat, ← h4, ← ha]; exact this
  · rintro it it' ⟨v, sum⟩ e ⟨h1, h2, -, -⟩
    simp only [stage.cancelling_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nats_upTo h1 h2⟩
theorem vectors_spec (hX : Computes φ) (h : IsLink x G) (group : Usize) (d : Array U8 64#usize) (s : Usize) (hs : s.val ≤ 64) :
    stage.vectors x group d s ⦃ r => nats r.val = upTo s.val (hidden φ G (bytes d.val) group.val) ⦄ := by
  unfold stage.vectors
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX h "hide") fun f hf => spec_bind (part_spec hX hf _) fun g hg => ?_
  refine link_words hX d s (by omega) (fun m hm => ?_) hg
  obtain ⟨lm, hm⟩ := of_upTo hm
  unfold stage.vectors_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => y.val.length = s.val ∧
    (∀ j < k, (y.val[j]!).val = hidden φ G (bytes d.val) group.val j) ∧ ∀ j, k ≤ j → y.val[j]! = m.val[j]!) _ _ _ _ (by simp)
    ⟨lm, by simp, by simp⟩ ?_ ?_
  · rintro k it it' v hk e ⟨h1, h2, h3⟩
    simp only [stage.vectors_loop.body, e, bind_tc_ok, lift, under_eq, and_ones]
    refine spec_bind (vec_at _ _ (by omega)) fun w hw => spec_bind (above_spec k (by omega) w) fun a ha => ?_
    have eb : (core.convert.num.FromU64Bool.from (decide (group = 0#usize))).val = if group.val = 0 then 1 else 0 := by
      by_cases c : group = 0#usize
      · simp [c, core.convert.num.FromU64Bool.from]
      · have : group.val ≠ 0 := fun n => c (UScalar.eq_of_val_eq n)
        simp [c, this, core.convert.num.FromU64Bool.from]
    refine spec_bind (shl_spec _ k (by omega) (by rw [eb]; split <;> omega)) fun b hb =>
      spec_bind (vec_put _ _ (by omega)) fun ⟨_, back⟩ ⟨_, hb'⟩ => ?_
    rw [hw, h3 _ le_rfl, hm _ hk, ← h3 _ le_rfl, ← hw] at ha
    refine (spec_ok _).2 ⟨_, rfl, by simp [hb', h1], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hb', set_at _ _ _ (by omega)]
      split
      · rename_i c
        have : ((w &&& a) ||| b).val = (w &&& a).val ||| b.val := by simp
        rw [this, ha, hb, eb, c, hidden]; split <;> simp
      · exact h2 j (by omega)
    · rw [hb', set_at _ _ _ (by omega), if_neg (by omega)]; exact h3 j (by omega)
  · rintro it it' v e ⟨h1, h2, -⟩
    simp only [stage.vectors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, nats_upTo h1 h2⟩
theorem veil_spec (hX : Computes φ) (h : IsLink x G) (d : Array U8 64#usize) (place kit : Usize) (hp : place.val < 2 ^ 16)
    (hk : kit.val < 2 ^ 16) : stage.veil x d place kit ⦃ r =>
      r.val = number (G.H φ "veil" [bytes d.val, le 2 place.val, le 2 kit.val] 1) ∧ r.val < 256 ⦄ := by
  unfold stage.veil
  simp only [lift, bind_tc_ok, under_eq, and_ones]
  refine spec_bind (stream_lit hX h "veil") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => spec_bind (word_spec hX h1 _) fun f2 h2 =>
    spec_bind (word_spec hX h2 _) fun f3 h3 => spec_bind (secret_spec hX h3 _) fun y hy => spec_bind (array_at _ _ (by simp)) fun b hb => ?_
  rw [word_cast _ hp, word_cast _ hk, to_slice_val] at hy
  have c : (core.convert.num.FromU64U8.from b).val = b.val := by simp
  refine (spec_ok _).2 ⟨?_, by rw [c]; exact b.hBounds⟩
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 y.property
  rw [c, link_H_eq]
  refine Eq.trans ?_ (congrArg number hy)
  rw [hb, hz]; exact (number_one z).symm
theorem stage_key_spec (hX : Computes φ) {y s} (h : IsSigner y s) (l owner : U16) (hl : l.val ∈ s.g.τ.parties) (lb : Array U8 64#usize) :
    stage.key y l owner lb ⦃ r => bytes r.val = s.sealKey φ l.val owner.val (bytes lb.val) ⦄ := by
  unfold stage.key
  simp only [lift, bind_tc_ok]
  refine spec_bind (signer_key_spec h l hl) fun k hk => spec_mono (f_spec hX _ (by decide) _ _ _ _) fun r hr => ?_
  rw [hr, hk, purposes.2.2.2.2.2.1]
  simp [Signer.sealKey]
theorem covered_spec (hX : Computes φ) {y s} (h : IsSigner y s) (l : U16) (hl : l.val ∈ s.g.τ.parties) (hx : IsLink x G)
    (lb : Array U8 64#usize) : stage.covered y l x lb ⦃ r =>
      bytes r.val = xor (s.sealKey φ l.val l.val (bytes lb.val)) (G.H φ "cover" [bytes lb.val] 32) ⦄ := by
  unfold stage.covered
  refine spec_bind (stage_key_spec hX h l l hl lb) fun k hk => ?_
  simp only [kept_eq, lift, bind_tc_ok, if_true, full_mut, full_at]
  refine spec_bind (stream_lit hX hx "cover") fun f hf => spec_bind (part_spec hX hf _) fun f1 h1 => spec_bind (secret_spec hX h1 _) fun w hw => ?_
  refine spec_bind (xor_spec _ _ (by simp)) fun z ⟨z1, z2⟩ => (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (by simpa using z1), z2, to_slice_val, to_slice_val, hk, hw, to_slice_val]; rfl
end Refine.Ogive
