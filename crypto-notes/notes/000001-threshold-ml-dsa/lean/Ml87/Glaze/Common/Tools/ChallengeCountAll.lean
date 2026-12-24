import Ml87.Glaze.Common.Tools.ChallengeCount
-- A copy of `Common.Tools.ChallengeCountAll` at the constants of ML-DSA-87.

/-! # Counts of streams for SampleInBall, for the whole loop -/

open Finset

namespace Common.Challenge

attribute [local irreducible] ball part
set_option linter.constructorNameAsVariable false

theorem sum_step_fixed (F : (Fin 256 → ℤ) → ℕ) (m : ℕ) (i j : Fin 256) (hj : j ≤ i) :
    ∑ c ∈ part m i.val, ∑ b : Bool, F (swapIn i j b c) =
      ∑ c' ∈ (part (m + 1) (i.val + 1)).filter (fun c' => c' j ≠ 0), F c' := by
  rw [← sum_product' (f := fun c b => F (swapIn i j b c))]
  refine sum_nbij' (fun p => swapIn i j p.2 p.1) (fun c' => (swapOut i j c', decide (c' j = -1)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, b⟩ hp
    rw [mem_product] at hp
    rw [mem_filter]
    exact ⟨swapIn_mem_part b hp.1 hj, by simp [swapIn_apply, sgn_ne_zero]⟩
  · intro c' hc'
    rw [mem_filter, mem_part] at hc'
    obtain ⟨⟨h1, h2, h3⟩, h0⟩ := hc'
    rw [mem_product, mem_part]
    refine ⟨⟨fun k => ?_, ?_, fun k hk => ?_⟩, mem_univ _⟩
    · simp only [swapOut_apply]
      split_ifs
      · simp
      · exact h1 i
      · exact h1 k
    · have hw := weight_swapIn (i := i) (j := j) (c := swapOut i j c') (decide (c' j = -1))
        (by simp [swapOut_apply])
      rw [swapIn_swapOut i j c' (h1 j) h0, h2] at hw
      simpa using hw.symm
    · simp only [swapOut_apply]
      by_cases hki : k = i
      · simp [hki]
      · have hlt : i.val < k.val := lt_of_le_of_ne hk fun e => hki (Fin.ext e.symm)
        have hkj : k ≠ j := by
          intro e; have := Fin.le_def.mp hj; subst e; omega
        rw [if_neg hki, if_neg hkj]
        exact h3 k hlt
  · rintro ⟨c, b⟩ hp
    rw [mem_product, mem_part] at hp
    refine Prod.ext (swapOut_swapIn i j b c (hp.1.2.2 i le_rfl)) ?_
    cases b <;> simp [swapIn_apply, sgn]
  · intro c' hc'
    rw [mem_filter, mem_part] at hc'
    exact swapIn_swapOut i j c' (hc'.1.1 j) hc'.2
  · intro p _
    rfl

theorem sum_step (F : (Fin 256 → ℤ) → ℕ) (m : ℕ) (i : Fin 256) :
    ∑ c ∈ part m i.val, ∑ j ∈ Iic i, ∑ b : Bool, F (swapIn i j b c) =
      (m + 1) * ∑ c' ∈ part (m + 1) (i.val + 1), F c' := by
  rw [sum_comm, sum_congr rfl fun j hj => sum_step_fixed F m i j (mem_Iic.mp hj)]
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun c' hc' => ?_
  rw [mem_part] at hc'
  rw [← sum_filter, sum_const, smul_eq_mul, ← hc'.2.1]
  congr 1
  unfold weight
  congr 1
  ext k
  simp only [mem_filter, mem_Iic, mem_univ, true_and, and_iff_right_iff_imp]
  intro hk
  by_contra hlt
  exact hk (hc'.2.2 k (Fin.lt_def.mp (not_le.mp hlt)))

theorem sum_sumAll (G : (Fin 256 → ℤ) → ℕ) (n : ℕ) :
    ∀ a m : ℕ, a + n ≤ 256 →
      ∑ c ∈ part m a, sumAll G (steps a n) c =
        (m + 1).ascFactorial n * ∑ c' ∈ part (m + n) (a + n), G c' := by
  induction n with
  | zero => intro a m _; simp [steps, sumAll]
  | succ n ih =>
    intro a m han
    have ha : (idx a).val = a := idx_val (by omega)
    have h1 := sum_step (sumAll G (steps (a + 1) n)) m (idx a)
    rw [ha] at h1
    rw [steps_succ]
    simp only [sumAll]
    rw [h1, ih (a + 1) (m + 1) (by omega), ← mul_assoc, Nat.succ_ascFactorial, Nat.ascFactorial_succ]
    have e1 : m + 1 + n = m + (n + 1) := by omega
    have e2 : a + 1 + n = a + (n + 1) := by omega
    rw [e2]
    congr 2
    rw [e1]

theorem steps_val : (steps 196 60).map Fin.val = List.range' 196 60 := by decide +kernel

/-- The exact distribution: for any G, the sum of G(SampleInBall) over all streams of 8 + L bytes. -/
theorem sum_sampleInBall (G : Option (Fin 256 → ℤ) → ℕ) (L : ℕ) :
    ∑ f : Fin (8 + L) → Byte, G (sampleInBall (List.ofFn f)) =
      okCount L (List.range' 196 60) * (2 ^ 4 * Nat.factorial 60) * ∑ c ∈ ball 60, G (some c) +
        256 ^ 8 * failCount L (List.range' 196 60) * G none := by
  rw [sum_ofFn_add 8 L fun s => G (sampleInBall s)]
  have h1 : ∀ (z : Fin 8 → Byte) (g : Fin L → Byte),
      sampleInBall (List.ofFn z ++ List.ofFn g) =
        sibLoop (bytesToBits (List.ofFn z)) (steps 196 60) 0 (List.ofFn g) := by
    intro z g
    have hl : (List.ofFn z).length = 8 := List.length_ofFn
    unfold sampleInBall
    rw [if_pos (by rw [List.length_append, hl]; omega), List.take_left' hl, List.drop_left' hl]
  simp only [h1, sum_sibLoop, steps_val]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]
  have h2 : ∀ z : Fin 8 → Byte,
      sumPos (bytesToBits (List.ofFn z)) (fun c => G (some c)) (steps 196 60) 0 =
        (fun y : Fin 60 → Bool => sumPos' (fun c => G (some c)) (steps 196 60) (List.ofFn y) 0)
          (fun k => bytesToBits (List.ofFn z) k) := by
    intro z
    rw [sumPos_eq _ _ 60 196 0 le_rfl]
    have e : (fun k : Fin 60 => bytesToBits (List.ofFn z) (196 + k.val + 60 - 256)) =
        fun k : Fin 60 => bytesToBits (List.ofFn z) k := by
      funext k
      have : 196 + k.val + 60 - 256 = k.val := by omega
      rw [this]
    rw [e]
  have h3 := sum_sumAll (fun c => G (some c)) 60 196 0 le_rfl
  rw [part_zero, sum_singleton, Nat.zero_add, Nat.zero_add, Nat.one_ascFactorial] at h3
  have h4 : part 60 (196 + 60) = ball 60 := part_full 60
  rw [sum_congr rfl fun z _ => h2 z,
    sum_signs fun y => sumPos' (fun c => G (some c)) (steps 196 60) (List.ofFn y) 0, sum_sumPos', h3, h4]
  ring

/-! ## Evaluating the failure count -/

/-- One byte of the recursion, for all suffixes of the step list at once. -/
def dpStep : List ℕ → List ℕ → List ℕ
  | i :: is, x :: xs => ((255 - i) * x + (i + 1) * xs.headD 0) :: dpStep is xs
  | _, _ => []

def dp (is : List ℕ) : ℕ → List ℕ
  | 0 => is.map fun _ => 1
  | L + 1 => dpStep is (dp is L)

def failTails (L : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: is => failCount L (i :: is) :: failTails L is

theorem failTails_headD (L : ℕ) (is : List ℕ) : (failTails L is).headD 0 = failCount L is := by
  cases is <;> simp [failTails, failCount]

theorem dp_eq (is : List ℕ) (L : ℕ) : dp is L = failTails L is := by
  induction L with
  | zero => induction is with
    | nil => rfl
    | cons i is ih => simp only [dp, List.map_cons, failTails, failCount] at ih ⊢; rw [ih]
  | succ L ihL =>
    rw [dp, ihL]
    clear ihL
    induction is with
    | nil => rfl
    | cons i is ih => simp only [failTails, dpStep, failCount, failTails_headD, ih]

theorem failCount_eq_dp (L : ℕ) (is : List ℕ) : failCount L is = (dp is L).headD 0 := by
  rw [dp_eq, failTails_headD]


end Common.Challenge
