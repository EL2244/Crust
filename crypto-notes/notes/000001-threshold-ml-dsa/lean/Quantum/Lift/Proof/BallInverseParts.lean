import Quantum.Lift.Proof.BallInverseShuffle
/-! # The parts of an answer: sign bytes, stream, and the number in the accepted bytes -/
noncomputable section
namespace Common.BallInverse
open Classical Finset Challenge
attribute [local irreducible] ball Ball Challenge.part Nat.choose Nat.factorial

def signsOf (o : Out) : Fin 8 → Byte := fun i => o (Fin.castAdd 248 i)
def streamOf (o : Out) : List Byte := List.ofFn fun i : Fin 248 => o (Fin.natAdd 8 i)
def assemble (z : Fin 8 → Byte) (s : List Byte) : Out := fun i => (List.ofFn z ++ s).getD i 0
def bit (z : Fin 8 → Byte) : ℕ → Bool := bytesToBits (List.ofFn z)
theorem stream_length (o : Out) : (streamOf o).length = 248 := List.length_ofFn
theorem ofFn_parts (o : Out) : List.ofFn o = List.ofFn (signsOf o) ++ streamOf o := by
  refine Eq.trans ?_ (List.ofFn_fin_append (signsOf o) fun i : Fin 248 => o (Fin.natAdd 8 i))
  exact congrArg List.ofFn (Fin.append_castAdd_natAdd (m := 8) (n := 248) (f := o)).symm
theorem ofFn_assemble (z : Fin 8 → Byte) {s : List Byte} (h : s.length = 248) : List.ofFn (assemble z s) = List.ofFn z ++ s := by
  have l : (List.ofFn z ++ s).length = 256 := by rw [List.length_append, List.length_ofFn, h]
  refine List.ext_getElem (by rw [l, List.length_ofFn]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h₂
theorem assemble_parts (o : Out) : assemble (signsOf o) (streamOf o) = o :=
  List.ofFn_injective ((ofFn_assemble _ (stream_length o)).trans (ofFn_parts o).symm)
theorem parts_assemble (z : Fin 8 → Byte) {s : List Byte} (h : s.length = 248) :
    signsOf (assemble z s) = z ∧ streamOf (assemble z s) = s := by
  have e := (ofFn_parts (assemble z s)).symm.trans (ofFn_assemble z h)
  obtain ⟨a, b⟩ := List.append_inj e (by rw [List.length_ofFn, List.length_ofFn])
  exact ⟨List.ofFn_injective a, b⟩
theorem sib_parts (o : Out) : Challenge.sampleInBall (List.ofFn o) =
    (accepted (steps 207 49) (streamOf o)).map (shuffle (bit (signsOf o)) (steps 207 49) 0) := by
  rw [Challenge.sampleInBall, if_pos (by rw [List.length_ofFn]; omega), ofFn_parts, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, sibLoop_eq]
  rfl
theorem suffices_iff (o : Out) : Suffices o ↔ ∃ a, accepted (steps 207 49) (streamOf o) = some a := by
  rw [Suffices, sib_parts]
  cases accepted (steps 207 49) (streamOf o) <;> simp

/-! ## Sign bits -/
theorem bit_eq (z : Fin 8 → Byte) {m : ℕ} (hm : m < 64) : bit z m = (z ⟨m / 8, by omega⟩).val.testBit (m % 8) := by
  rw [bit, bytesToBits, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
theorem bit_set (z : Fin 8 → Byte) (bs : ℕ → Bool) {m : ℕ} (hm : m < 64) :
    bit (setSigns z bs) m = if m < 49 then bs m else bit z m := by
  rw [bit_eq _ hm, bit_eq _ hm]
  simp only [setSigns]
  rw [Nat.testBit_ofBits_lt _ _ (Nat.mod_lt _ (by omega))]
  simp only [Nat.div_add_mod]
theorem bit_ext {z z' : Fin 8 → Byte} (h : ∀ m < 64, bit z m = bit z' m) : z = z' :=
  bits64_bijective.1 (funext fun k => h k k.isLt)
theorem set_back (z : Fin 8 → Byte) (bs bs' : ℕ → Bool) (h : ∀ m < 49, bs' m = bit z m) : setSigns (setSigns z bs) bs' = z :=
  bit_ext fun m hm => by
    rw [bit_set _ _ hm, bit_set _ _ hm]
    split_ifs with c
    · exact h m c
    · rfl

/-! ## The number in the accepted bytes -/
/-- The digits of a quotient and choices. -/
def digits (q : Fin (Nat.choose 256 49)) (k : (m : Fin 49) → Fin (m.val + 1)) : (m : Fin 49) → Fin (208 + m.val) :=
  finPiFinEquiv.symm (Fin.cast radix₁.symm (finProdFinEquiv (q, Fin.cast radix₂ (finPiFinEquiv k))))
def join (q : Fin (Nat.choose 256 49)) (k : (m : Fin 49) → Fin (m.val + 1)) : List Byte :=
  List.ofFn fun m : Fin 49 => ⟨(digits q k m).val, by have := (digits q k m).isLt; omega⟩
theorem steps_get {m : ℕ} (h : m < (steps 207 49).length) : ((steps 207 49)[m]).val = 207 + m := by
  have : m < 49 := by rwa [steps_length] at h
  simp only [steps, List.getElem_map, List.getElem_range', one_mul]
  exact idx_val (by omega)
theorem join_le (q) (k) : List.Forall₂ (· ≤ ·) (join q k) (steps 207 49) := by
  refine List.forall₂_iff_get.2 ⟨by rw [join, List.length_ofFn, steps_length], fun m h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem, Fin.le_def, steps_get h₂, join, List.getElem_ofFn]
  have := (digits q k ⟨m, by simpa [join] using h₁⟩).isLt
  simp only at this; omega
theorem split_join (q) (k) : split (join q k) = (q, k) := by
  have d : (fun m : Fin 49 => (⟨((join q k).getD m 0).val % (208 + m.val), Nat.mod_lt _ (by omega)⟩ : Fin (208 + m.val))) =
      digits q k := funext fun m => Fin.ext (by
    rw [join, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact m.isLt), List.getElem_ofFn]
    exact Nat.mod_eq_of_lt (digits q k m).isLt)
  simp only [split, d, digits, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply]
theorem join_split {a : List Byte} (h : List.Forall₂ (· ≤ ·) a (steps 207 49)) : join (split a).1 (split a).2 = a := by
  obtain ⟨l, le⟩ := List.forall₂_iff_get.1 h
  have l' : a.length = 49 := l.trans (steps_length ..)
  refine List.ext_getElem (by rw [join, List.length_ofFn, l']) fun m h₁ h₂ => Fin.ext ?_
  have := le m h₂ (l ▸ h₂)
  simp only [List.get_eq_getElem, Fin.le_def, steps_get (l ▸ h₂)] at this
  simp only [join, List.getElem_ofFn, digits, split, Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self, Prod.mk.eta,
    Equiv.symm_apply_apply]
  rw [List.getD_eq_getElem _ _ h₂]
  exact Nat.mod_eq_of_lt (by omega)
def choices (k : (m : Fin 49) → Fin (m.val + 1)) (m : ℕ) : ℕ := if h : m < 49 then (k ⟨m, h⟩).val else 0
theorem choices_le (k) : ∀ m < 49, choices k m ≤ m := fun m h => by
  rw [choices, dif_pos h]; exact Nat.lt_succ_iff.1 (k ⟨m, h⟩).isLt
theorem sample_some (c : Fin 256 → ℤ) {o : Out} {a : List Byte} (h : accepted (steps 207 49) (streamOf o) = some a) :
    sample c o = assemble (setSigns (signsOf o) fun m => (back 49 c (choices (split a).2)).2.getD m false)
      (refill (steps 207 49) (streamOf o) (back 49 c (choices (split a).2)).1) := by
  unfold streamOf at h
  unfold sample
  simp only [h]
  rfl
end Common.BallInverse
