import Refine.RimeEarned.Proof.Pieces.Describe.Base
import Refine.Rime.Proof.Lengths
/-! # Enrolments, and the parts of a description -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Rec
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

omit [rime_earned.Ext] in section
theorem leave {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
/-- The operator ? on a result that matches s. -/
theorem try_gives {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s)
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result (Res γ)}
    {g : β → Except Why δ} (hb : ∀ e, f (.Break (.Err e)) = ok (.Err e))
    (hk : ∀ a b, P a b → s = .ok b → f (.Continue a) ⦃ (Gives Q · (g b)) ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch r >>= f) ⦃ (Gives Q · (s >>= g)) ⦄ := by
  rcases r with a | e <;> rcases s with w | b <;> simp only [gives_ok, gives_err, gives_ok_err, gives_err_ok] at h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]; exact hk a b h rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, hb]; exact (spec_ok _).2 h
theorem ok_bind {α β : Type} (v : α) (f : α → Except Why β) : (Except.ok v >>= f) = f v := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
/-- A result that matches s, where each refusal counts as a fault. -/
theorem fault_cases {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ a b, r = .Ok a ∧ fault s = .ok b ∧ P a b) ∨ ∃ e, r = .Err e ∧ fault s = .error .fault := by
  rcases r with a | e <;> rcases s with w | b
  exacts [h.elim, .inl ⟨a, b, rfl, rfl, h⟩, .inr ⟨e, rfl, rfl⟩, h.elim]
theorem owned_at {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : j < l.length) : (owned l)[j]! = bytes l[j].val := by
  simp [owned, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem le_cast (n : Usize) : le 1 n.val = [byte (UScalar.cast .U8 n)] := by
  refine congrArg (fun x => [x]) (Fin.ext ?_)
  simp [UScalar.cast_val_eq, UScalarTy.numBits]
theorem num_one {l : List U8} {i : ℕ} (h : i < l.length) : num (bytes l) i 1 = l[i].val := by
  rw [num, ← bytes_part, part, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  exact number_one _
theorem slice_eq_part {T : Type} (l : List T) (a b n : ℕ) (h : b = a + n) : List.slice a b l = part l a n := by
  simp [List.slice, part, h]
theorem part_len {T : Type} (l : List T) (a n : ℕ) (h : a + n ≤ l.length) : (part l a n).length = n := by simp [part]; omega
theorem hw_length (φ : Fns) (t l n) : (φ.HW t l n).length = n := by simp [Fns.HW]
end
theorem identity_val : ext.IDENTITY.val = 2592 := by simp [ext.IDENTITY]
theorem kem_val : ext.KEM.val = 1568 := by simp [ext.KEM]
theorem signature_val : ext.SIGNATURE.val = 4627 := by simp [ext.SIGNATURE]
@[step] theorem head_spec : describe.HEAD ⦃ r => r.val = 68 ⦄ := by
  unfold describe.HEAD; step*
@[step] theorem enrolment_len : describe.ENROLMENT ⦃ r => r.val = 4160 ⦄ := by
  have := identity_val; have := kem_val
  unfold describe.ENROLMENT; step*
theorem enrol_spec (C : Computes φ) (s) : describe.enrol s ⦃ (Gives Same · (enrol φ (bytes s.val))) ⦄ := by
  have := usize_big
  unfold describe.enrol
  simp only [lift, wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have hz : b = true ↔ bytes s.val = List.replicate 64 0 := by
    rw [hb, Array.val_to_slice, Array.val_to_slice, ← bytes_inj]
    exact iff_of_eq (congrArg _ (by simp [bytes, byte]))
  cases b
  case true => rw [enrol, need_neg (not_not.2 (hz.1 rfl))]; exact (spec_ok _).2 rfl
  have hz : bytes s.val ≠ List.replicate 64 0 := fun c => by simpa using hz.2 c
  rw [if_neg (by simp)]
  refine spec_bind (C.subSeed s _) fun w hw => spec_bind (C.identity w) fun vk ⟨lv, hv⟩ => ?_
  refine spec_bind (C.subSeed64 s _) fun w1 hw1 => spec_bind (C.ek w1) fun v ⟨le, he⟩ => ?_
  have lv : vk.val.length ≤ 2592 := lv
  have le : v.val.length = 1568 := le
  step as ⟨n, hn⟩
  step as ⟨i1, h1⟩
  have hn : n.val = (vk.val ++ v.val).length := by simpa using hn
  have e : bytes (vk.val ++ v.val) = φ.identity (identitySeed φ (bytes s.val)) ++ φ.ek (kemSeed φ (bytes s.val)) := by
    rw [bytes_append, hv, he, hw, hw1]; rfl
  have l := congrArg List.length e
  rw [bytes_length] at l
  rw [enrol, need_pos hz, ok_bind]
  dsimp only
  split
  · next c =>
    have : n.val = 4160 := by rw [← h1, ← c]
    rw [need_pos (by omega)]
    exact spec_bind (join_spec _ _ (by simp [Slice.length]; omega)) fun out ho =>
      (spec_ok _).2 ((congrArg bytes (by rw [ho, deref_val, deref_val])).trans e)
  · next c =>
    have : n.val ≠ 4160 := fun h => c (UScalar.eq_of_val_eq (by rw [h, h1]))
    rw [need_neg (by omega)]
    exact (spec_ok _).2 rfl
theorem describe_loop_spec (keys : Slice (alloc.vec.Vec U8)) (out : alloc.vec.Vec U8)
    (h : out.length + (owned keys.val).flatten.length ≤ Usize.max) :
    describe.describe_loop ⟨0#usize, keys.len⟩ keys out ⦃ r => bytes r.val = bytes out.val ++ (owned keys.val).flatten ⦄ := by
  unfold describe.describe_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val = bytes out.val ++ ((owned keys.val).take k).flatten)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < keys.val.length := by simpa using hj
    have hj' : j.val < (owned keys.val).length := by simpa using hj
    have t : (owned keys.val).take (j.val + 1) = (owned keys.val).take j.val ++ [bytes keys.val[j.val].val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hj']; simp [owned]
    have le : ((owned keys.val).take (j.val + 1)).flatten.length ≤ (owned keys.val).flatten.length :=
      (List.Sublist.flatten (List.take_sublist _ _)).length_le
    have lr := congrArg List.length hr
    rw [t] at le
    simp only [List.flatten_append, List.length_append, List.flatten_singleton, bytes_length] at le lr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    have hv : v = keys.val[j.val] := by rw [hv]
    have h : out.val.length + (owned keys.val).flatten.length ≤ Usize.max := h
    refine spec_bind (extend_spec r _ (by rw [deref_val, hv]; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, bytes_append, hr, t, deref_val, hv]; simp
  · intro it it' r e hr
    unfold describe.describe_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at hr
theorem lengths_spec (keys : Slice (alloc.vec.Vec U8)) : describe.whole keys ⦃ b => (b ↔ ∀ k ∈ owned keys.val, k.length = 4160) ⦄ := by
  unfold describe.whole describe.whole_loop
  refine spec_mono (lengths_loop keys 4160 _ (fun j it it' b h e => ?_) fun it it' b e => by
    simp only [describe.whole_loop.body, e, bind_tc_ok]; rfl) fun _ h => h.trans lengths_owned
  simp only [describe.whole_loop.body, e, bind_tc_ok]
  step as ⟨v, hv⟩
  refine spec_bind enrolment_len fun n hn => (spec_ok _).2 ?_
  have c : (v.len = n) ↔ v.val.length = 4160 := ⟨fun q => by simpa [hn] using congrArg UScalar.val q, fun q => UScalar.eq_of_val_eq (by simpa [hn] using q)⟩
  simp only [c, ← hv]
theorem written_spec (C : Computes φ) (h : RimeEarned.IsRow x ρ) (e : Slice (alloc.vec.Vec U8)) (he : (owned e.val).flatten.length < 2 ^ 31) :
    describe.describe x e ⦃ (Same · (if ∀ k ∈ owned e.val, k.length = 4160 then written φ ρ (owned e.val) else [])) ⦄ := by
  have := usize_big
  unfold describe.describe
  refine spec_bind (lengths_spec e) fun a ha => ?_
  by_cases c : a = true
  swap
  · rw [if_neg c, if_neg (mt ha.2 c)]; exact (spec_ok _).2 rfl
  rw [if_pos c, if_pos (ha.1 c)]
  clear ha
  simp only [lift, bind_tc_ok]
  refine spec_bind (digest_spec C h) fun a ha => ?_
  refine spec_bind (join_spec _ _ (by simp [Slice.length]; omega)) fun v hv => ?_
  refine spec_mono (describe_loop_spec e v (by
    generalize (owned e.val).flatten.length = n at he; simp [alloc.vec.Vec.length, hv]; omega)) fun r hr => ?_
  have s : le 1 5 = [byte describe.FORM] := by simp [describe.FORM]; rfl
  rw [Same, hr, written, ← ha]
  simp only [List.flatMap_cons, List.flatMap_nil, s, ← h.t, ← h.n, ← h.number, le_cast, le_one]
  simp [hv]
theorem context_val : bytes describe.CONTEXT.val = ascii "rime-wider/keygen" ∧ describe.CONTEXT.length = 17 := by
  unfold describe.CONTEXT
  exact ⟨by rw [Array.val_to_slice]; decide, by simp⟩

/-- The bytes hold N enrolments after the head. -/
structure Laid (y : describe.Description) (N : ℕ) (e : ℕ → Bytes) : Prop where
  (n : y.row.n.val = N ∧ N ≤ 19) (len : 68 + 4160 * N = y.bytes.val.length)
  (cut : ∀ j, e j = part (bytes y.bytes.val) (68 + 4160 * (j - 1)) 4160)
variable {y : describe.Description} {N : ℕ} {e : ℕ → Bytes}
theorem n_spec (h : Laid y N e) : describe.Description.n y ⦃ n => n.val = N ⦄ := by
  have := h.n
  unfold describe.Description.n
  rw [spec_ok, UScalar.cast_val_eq, this.1]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
theorem enrolment_spec (h : Laid y N e) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ N) :
    describe.Description.enrolment y j ⦃ s => bytes s.val = e j.val ∧ s.val.length = 4160 ⦄ := by
  have := h.n; have := h.len; have := y.bytes.property
  unfold describe.Description.enrolment
  simp only [lift, bind_tc_ok]
  have c : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = 4160 * (j.val - 1) := by rw [h3, h2, h1, c]
  step as ⟨i0, h0⟩
  step as ⟨a, ha⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨s, es, ls⟩
  rw [es, slice_eq_part _ _ _ 4160 (by omega), bytes_part, h.cut, ha, h3, h0]
  exact ⟨rfl, part_len _ _ _ (by omega)⟩
theorem kem_spec (h : Laid y N e) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ N) :
    describe.Description.kem y j ⦃ s => bytes s.val = (e j.val).drop 2592 ∧ s.length = 1568 ⦄ := by
  have := identity_val
  unfold describe.Description.kem
  refine spec_bind (enrolment_spec h j hj) fun s ⟨hs, ls⟩ => ?_
  step as ⟨r, er, lr⟩
  exact ⟨by rw [er, bytes_drop, hs, this], by simp only [Slice.length] at lr ⊢; omega⟩
theorem identity_spec (h : Laid y N e) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ N) :
    describe.Description.identity y j ⦃ s => bytes s.val = (e j.val).take 2592 ⦄ := by
  have := identity_val
  unfold describe.Description.identity
  refine spec_bind (enrolment_spec h j hj) fun s ⟨hs, ls⟩ => ?_
  step as ⟨r, er, lr⟩
  rw [er, List.slice_zero_j, bytes_take, hs, this]
end Refine.RimeEarned.Pieces.Rec
