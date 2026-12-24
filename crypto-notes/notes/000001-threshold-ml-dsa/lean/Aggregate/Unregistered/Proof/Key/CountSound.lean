import Aggregate.Unregistered.Proof.Key.CountFlag

namespace Aggregate.Circuit.Unregistered.Count

open Aggregate.Circuit.Unregistered

theorem refs_zero (f : ℕ → Bool) : refs f 0 = 0 := rfl

theorem refs_succ (f : ℕ → Bool) (n : ℕ) : refs f (n + 1) = refs f n + (f n).toNat := by
  unfold refs
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : f n <;> simp [h]

theorem refs_mono (f : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : refs f a ≤ refs f b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [refs_succ]; omega

def prev (v : Var → Bool) (j a : ℕ) : Bool := if 0 < a then v (.cnt j (a - 1)) else false

theorem eval_before (v : Var → Bool) (j a : ℕ) : Lin.eval v ⟨before j a, false⟩ = prev v j a := by
  unfold before prev
  split_ifs <;> simp [Lin.eval]

theorem eval_cons_before (v : Var → Bool) (j a : ℕ) :
    Lin.eval v ⟨.cnt j a :: before j a, false⟩ = (v (.cnt j a) ^^ prev v j a) := by
  rw [← eval_before]; rfl

def Step (f : Bool) (o n : ℕ → Bool) : Prop :=
  f = (n 0 ^^ o 0) ∧ (o 0 && !n 0) = (n 1 ^^ o 1) ∧ (o 1 && !n 1) = (n 2 ^^ o 2) ∧ (o 2 && !n 2) = (n 3 ^^ o 3) ∧
    (o 3 && !n 3) = (n 4 ^^ o 4) ∧ (o 4 && !n 4) = false

theorem rows_iff_step (v : Var → Bool) (a : ℕ) :
    (∀ j < 6, (cCnt j a).Ok v) ↔
      Step (v (.p4 a 1) && !v (.p4 a 0)) (fun j => prev v j a) (fun j => v (.cnt j a)) := by
  have h : ∀ P : ℕ → Prop, (∀ j < 6, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := fun P =>
    ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega)⟩,
      fun ⟨h0, h1, h2, h3, h4, h5⟩ j hj => by interval_cases j <;> assumption⟩
  rw [h]
  norm_num [cCnt, ok_mk, Step, eval_before, eval_cons_before]

set_option synthInstance.maxSize 4096 in
theorem step_bits : ∀ N < 32, ∀ f n0 n1 n2 n3 n4 : Bool,
    (f = (n0 ^^ N.testBit 0) ∧ (N.testBit 0 && !n0) = (n1 ^^ N.testBit 1) ∧ (N.testBit 1 && !n1) = (n2 ^^ N.testBit 2) ∧
      (N.testBit 2 && !n2) = (n3 ^^ N.testBit 3) ∧ (N.testBit 3 && !n3) = (n4 ^^ N.testBit 4) ∧
      (N.testBit 4 && !n4) = false) ↔
    (N + f.toNat < 32 ∧ n0 = (N + f.toNat).testBit 0 ∧ n1 = (N + f.toNat).testBit 1 ∧ n2 = (N + f.toNat).testBit 2 ∧
      n3 = (N + f.toNat).testBit 3 ∧ n4 = (N + f.toNat).testBit 4) := by
  decide +kernel

theorem step_iff (N : ℕ) (hN : N < 32) (f : Bool) (o n : ℕ → Bool) (ho : ∀ j < 5, o j = N.testBit j) :
    Step f o n ↔ N + f.toNat < 32 ∧ ∀ j < 5, n j = (N + f.toNat).testBit j := by
  unfold Step
  rw [ho 0 (by omega), ho 1 (by omega), ho 2 (by omega), ho 3 (by omega), ho 4 (by omega), step_bits N hN]
  refine and_congr_right fun _ => ⟨fun ⟨h0, h1, h2, h3, h4⟩ j hj => ?_, fun h =>
    ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩⟩
  interval_cases j <;> assumption

theorem cap_bits : ∀ N < 32,
    (((N.testBit 4 && N.testBit 3) && N.testBit 0) = false ∧ ((N.testBit 4 && N.testBit 3) && N.testBit 1) = false ∧
      ((N.testBit 4 && N.testBit 3) && N.testBit 2) = false) ↔ N ≤ 24 := by
  decide +kernel

theorem prev_bits (v : Var → Bool) (h : Sys v) : ∀ a ≤ 280,
    refs (ref v) a < 32 ∧ ∀ j < 5, prev v j a = (refs (ref v) a).testBit j
  | 0, _ => ⟨by rw [refs_zero]; omega, fun j _ => by simp [prev, refs_zero]⟩
  | a + 1, ha => by
    obtain ⟨h1, h2⟩ := prev_bits v h a (by omega)
    have hs := (rows_iff_step v a).1 fun j hj => h.cnt j hj a (by omega)
    rw [flag v a (h.l1 a (by omega)) (h.l2 a (by omega)) (h.l3 a (by omega)) (h.l4 a (by omega)),
      step_iff _ h1 _ _ _ h2, ← refs_succ] at hs
    exact ⟨hs.1, fun j hj => by simpa [prev] using hs.2 j hj⟩

end Aggregate.Circuit.Unregistered.Count

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Count Count

theorem count_sound : CountSound := by
  intro v h
  have hb : ∀ j < 5, ∀ a < 280, v (.cnt j a) = (refs (ref v) (a + 1)).testBit j := fun j hj a ha => by
    simpa [prev] using (prev_bits v h (a + 1) (by omega)).2 j hj
  refine ⟨hb, ?_⟩
  have hh := h.high
  have l0 := h.low 0 (by omega)
  have l1 := h.low 1 (by omega)
  have l2 := h.low 2 (by omega)
  simp only [cHigh, cLow, ok_mk, eval_pos, eval_nil] at hh l0 l1 l2
  rw [← hh] at l0 l1 l2
  rw [hb 4 (by omega) 279 (by omega), hb 3 (by omega) 279 (by omega)] at l0 l1 l2
  rw [hb 0 (by omega) 279 (by omega)] at l0
  rw [hb 1 (by omega) 279 (by omega)] at l1
  rw [hb 2 (by omega) 279 (by omega)] at l2
  exact (cap_bits _ (prev_bits v h 280 le_rfl).1).1 ⟨l0, l1, l2⟩

end Aggregate.Circuit.Unregistered
