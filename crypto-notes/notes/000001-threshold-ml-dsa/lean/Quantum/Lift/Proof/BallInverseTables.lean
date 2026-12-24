import Quantum.Lift.Proof.BallInverseParts
/-! # The program on tables, and a vector outside the challenges -/
noncomputable section
namespace Common.BallInverse
open Classical Finset Challenge
theorem backTable_eq (n : ℕ) : ∀ (v : Vector ℤ 256) k, backTable n v k = back n (fun p => v[p]) k := by
  induction n with
  | zero => intro v k; rfl
  | succ n ih => intro v k; simp only [backTable, back, ih]; simp
attribute [local irreducible] back backTable split steps accepted refill setSigns List.ofFn in
theorem asTables : AsTables := fun c o i => by
  have e : (fun p : Fin 256 => (Vector.ofFn c)[p]) = c := funext fun p => by simp
  unfold bytes BallInverse.sample
  simp only [backTable_eq, e]
  cases accepted (steps 207 49) (List.ofFn fun i : Fin 248 => o (Fin.natAdd 8 i)) with
  | none =>
    show (List.ofFn o).getD i 0 = o i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  | some a => rfl
theorem back_signs (n : ℕ) : ∀ (c : Fin 256 → ℤ) (k : ℕ → ℕ), (∀ p, c p ≠ -1) → ∀ b ∈ (back n c k).2, b = false := by
  induction n with
  | zero => intro c k _ b hb; simp [back] at hb
  | succ n ih =>
    intro c k hc b hb
    simp only [back, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · refine ih _ k (fun p => ?_) b hb
      rw [swapOut_apply]; split_ifs
      · decide
      · exact hc _
      · exact hc _
    · rw [hb]; exact decide_eq_false (hc _)
def two : Fin 256 → ℤ := fun _ => 2
def oneBit : Out := fun i => if i.val = 0 then 1 else 0
theorem never (o' : Out) : BallInverse.sample two o' ≠ oneBit := by
  intro e
  have s : (accepted (steps 207 49) (streamOf oneBit)).isSome := by decide +kernel
  cases h : accepted (steps 207 49) (streamOf o') with
  | none =>
    have : BallInverse.sample two o' = o' := by
      unfold streamOf at h
      unfold BallInverse.sample
      simp only [h]
    rw [this] at e
    rw [← e, h] at s
    cases s
  | some a =>
    rw [sample_some two h] at e
    have b0 : bit (setSigns (signsOf o') fun m => (back 49 two (choices (split a).2)).2.getD m false) 0 = false := by
      rw [bit_set _ _ (by omega), if_pos (by omega)]
      rcases hl : (back 49 two (choices (split a).2)).2 with _ | ⟨x, l⟩
      · rfl
      · exact back_signs 49 two _ (fun p => by unfold two; decide) x (by rw [hl]; exact List.mem_cons_self ..)
    have e0 := congrFun e 0
    rw [bit_eq _ (by omega)] at b0
    generalize (setSigns (signsOf o') fun m => (back 49 two (choices (split a).2)).2.getD m false) = z at e0 b0
    have : assemble z (refill (steps 207 49) (streamOf o') (back 49 two (choices (split a).2)).1) 0 = z 0 := by
      unfold assemble; simp [List.ofFn_succ]
    rw [this] at e0
    have b1 : (z 0).val.testBit 0 = false := b0
    rw [e0] at b1
    revert b1; decide
theorem needsBall : NeedsBall := by
  intro h
  have h := h two oneBit
  have g : given (unif Out) (Common.sampleInBall · = two) = unif Out := by
    unfold given
    rw [dif_neg]
    rintro ⟨x, hx, -⟩
    have e : Common.sampleInBall x 0 = 2 := congrFun hx 0
    rcases sampleInBall_trit x 0 with t | t | t <;> rw [t] at e <;> cases e
  have z : (unif Out).map (BallInverse.sample two) oneBit = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨x, -, hx⟩
    exact never x hx
  rw [g, z, ENNReal.toReal_zero] at h
  have p : 0 < (unif Out oneBit).toReal :=
    ENNReal.toReal_pos (by simp) (PMF.apply_ne_top _ _)
  have q : (0 : ℝ) < 1 - 1 / 2 ^ 400 := by
    have : (1 : ℝ) / 2 ^ 400 < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by simp))
    linarith
  exact absurd h (not_le.2 (mul_pos q p))
end Common.BallInverse
