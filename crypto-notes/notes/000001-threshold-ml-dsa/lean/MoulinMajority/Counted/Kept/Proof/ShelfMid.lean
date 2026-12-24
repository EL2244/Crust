import MoulinMajority.Counted.Kept.Proof.ShelfCall
open Cost Moulin MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Kept.Gen
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Cost.Circuit Cost.Circuit.Ab' Cost.Circuit.Lazy MoulinMajority.Counted.Forgery.Ans
variable {L : Lent} {a g b i j u v : ℕ} {N : Val}

abbrev midAb (N : Val) (b i j u v : ℕ) : Ab' := node (node (kn (num i)) (kn (num j))) (node (node (Ab'.span 1 u) (Ab'.span 1 v))
  (node (node (Ab'.span 1 513) (Ab'.span 1 1)) (node (Ab'.nat (v + 553) 1) (tb N (Ab'.span 1 b)))))
abbrev keyOf (b u v : ℕ) : Ab' := node (Ab'.nat 4 4) (node (Ab'.nat b 0) (node (Ab'.span 1 u) (Ab'.span 1 (v + 553))))
abbrev outAb (b u v : ℕ) : Ab' := node (node (laneAb (keyOf b u v) 10240) (laneAb (keyOf b u v) 268425216))
  (node (kn (num 1)) (node (Ab'.span 1 b) (node (Ab'.span 1 u) (Ab'.nat (v + 553) 1))))
theorem apart (h : i ≠ j) : Apart (Nat.beq i j) := ⟨Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)⟩
theorem tie_no (h : ¬ (i = 113 ∧ j = 1121)) : Gt' L a g tie (midAb N b i j u v) zero (i.size + 40 + if i = 113 then j.size else 0) := by
  unfold tie
  by_cases c : i = 113
  · subst c
    have := gt_eq₂ (L := L) (a := a) (g := g) (i := j) (j := 1121) (h := apart fun e => h ⟨rfl, e⟩)
    have := gt_eq_same (L := L) (a := a) (g := g) (v := num 113)
    exact Gt'.le inferInstance (by simp +ground only [Val.size, if_true]; omega)
  · have := gt_eq₂ (L := L) (a := a) (g := g) (i := i) (j := 113) (h := apart c)
    exact Gt'.le inferInstance (by simp +ground only []; omega)
theorem tail_wide : Gt' L a g Ans.tailC (node (Ab'.nat 584 1) (kn (num P))) (Ab'.nat 1 1) 3000 :=
  (Gt'.into (by unfold Ans.tailC; infer_instance) (nat_le (by decide +kernel) (by decide +kernel))).le (by decide +kernel)
theorem tie_yes : Gt' L a g tie (midAb N b 113 1121 113 33) (Ab'.nat 1 1) 3400 := by
  unfold tie
  have : Gt' L a g Ans.tailC (node (Ab'.nat (min (33 + 553) 584) (min 1 584)) (kn (num P))) (Ab'.nat 1 1) 3000 :=
    tail_wide
  exact Gt'.le (Gt'.into inferInstance (nat_le (by decide) (by decide))) (by simp +ground only [Val.size])
theorem mid_no {m : ℕ} (hb : b ≤ 300) (hu : u ≤ 1088) (hv : v ≤ 1088) (t : Gt' L a g tie (midAb N b i j u v) zero m) : ∃ n, Gt' L a g mid (midAb N b i j u v) (outAb b u v) n ∧
    n ≤ m + i.size + i.size / 64 + 960 + 3 * b + u + v + (520 + b + 2 * a) * a := by
  refine ⟨_, Gt'.into inferInstance ?_, ?_⟩
  · simp +ground only []
    repeat' first | exact .refl _ | apply nodes | exact nat_le (by omega) (by omega) | exact Ab'.span_le (by omega) (by omega) | exact span_in (by omega)
  · simp +ground only []
    generalize e₁ : reads _ a = k₁
    have h₁ := reads_le e₁ (k' := 520 + b) (by omega)
    clear e₁
    omega
theorem mid_yes (hb : b ≤ 300) : ∃ n, Gt' L a g mid (midAb N b 113 1121 113 33) (outAb b 113 33) n ∧ n ≤ 5000 + 4 * b + (520 + b + 2 * a) * a := by
  have := tie_yes (L := L) (a := a) (g := g) (N := N) (b := b)
  have := gt_eq₂ (L := L) (a := a) (g := g) (i := 113) (j := 129) (h := ⟨rfl⟩)
  refine ⟨_, Gt'.into inferInstance ?_, ?_⟩
  · simp +ground only []
    repeat' first | exact .refl _ | apply nodes | exact nat_le (by omega) (by omega) | exact Ab'.span_le (by omega) (by omega) | exact span_in (by omega)
  · simp +ground only []
    generalize e₁ : reads _ a = k₁
    have h₁ := reads_le e₁ (k' := 520 + b) (by omega)
    clear e₁
    omega

variable {p : ℕ} {T : Ab'}
abbrev carryAb (p : ℕ) : Ab' := node (node (Ab'.span p p) (Ab'.span 1 1)) (Ab'.span 552 552)
abbrev finAb (N : Val) (b i j u v : ℕ) (C T : Ab') : Ab' := node (node (kn (pair (num 0) (pair (num i) (num j))))
  (node zero (node (Ab'.span 1 u) (Ab'.span 1 v)))) (node C (node (tb N (Ab'.span 1 b)) T))
theorem gt_long (hp₀ : 1 ≤ p) (hp : p ≤ 513) (hv : v ≤ 1088) : Gt' L a g (.ite carry long brief) (finAb N b i j u v (carryAb p) T) (midAb N b i j u v) (v + 1163) := by
  refine (Gt'.into inferInstance ?_).le ?_
  · repeat' first | exact .refl _ | apply nodes | exact known_pair | exact Ab'.span_le (by omega) (by omega) | exact span_in (by omega)
  · simp +ground only []; omega
theorem gt_brief (hv : v ≤ 1088) (hj : j ≤ 1088) : Gt' L a g (.ite carry long brief) (finAb N b i j u v zero T) (midAb N b i j u v) 2600 := by
  have : j.size ≤ 11 := Nat.size_le.2 (by omega)
  refine (Gt'.into inferInstance ?_).le ?_
  · simp +ground only []
    repeat' first | exact .refl _ | apply nodes | exact known_pair | exact nat_le (by omega) (by omega) | exact Ab'.span_le (by omega) (by omega)
  · simp +ground only []; omega
theorem gt_first : Gt' L a g step (node (node (kn (num i)) (Ab'.span 1088 1088)) (node zero zero))
    (node (node (node (Ab'.span 1 513) (Ab'.span 1 1)) (Ab'.span 552 552)) (node (Ab'.span 1088 1088) zero)) 1200 := by
  refine (Gt'.into inferInstance ?_).le ?_
  · simp +ground only []
    repeat' first | exact .refl _ | apply nodes | exact Ab'.span_le (by omega) (by omega)
  · simp +ground only []
theorem gt_later : Gt' L a g step (node (node (kn (num i)) (Ab'.span 1088 1088)) (node (carryAb p) zero))
    (node (carryAb p) (node (Ab'.span 1088 1088) (node (Ab'.span 1 1089) zero))) 1717 := by
  refine (Gt'.into inferInstance ?_).le ?_
  · simp +ground only []
    repeat' first | exact .refl _ | apply nodes | exact Ab'.span_le (by omega) (by omega)
  · simp +ground only []
end MoulinMajority.Counted.Kept.Gen
