import Quantum.Hybrid.Proof.Run
import Quantum.Hybrid.Statement
/-! # The three walks joined -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk
open Compressed Quantum.Hybrid
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] {f : C → V → T} {γ : ℝ} {c d n : ℕ}

/-- The arithmetic of the first two walks. -/
theorem join_two {y₂ y₁ l₁ e₁ x z : ℝ} (h₂ : 0 ≤ y₂) (h₁ : 0 ≤ y₁) (hx : 0 ≤ x) (hz : 0 ≤ z) (he₁ : 0 ≤ e₁) (a₂ : √y₂ ≤ x)
    (b₁ : l₁ ≤ y₂) (c₁ : e₁ ≤ z ^ 2) (a₁ : √y₁ ≤ x + √(e₁ + 2 * √(l₁ * e₁))) : y₂ + y₁ ≤ (√5 * x + z) ^ 2 := by
  have s₂ : y₂ ≤ x ^ 2 := by rw [← Real.sq_sqrt h₂]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) a₂ 2
  have r₁ : √(l₁ * e₁) ≤ x * z := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_right (b₁.trans s₂) he₁).trans (mul_le_mul_of_nonneg_left c₁ (sq_nonneg _))⟩
  have t₁ : √(e₁ + 2 * √(l₁ * e₁)) ≤ x + z := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg x]⟩
  have s₁ : y₁ ≤ (2 * x + z) ^ 2 := by
    rw [← Real.sq_sqrt h₁]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  have five : (2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have sq5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [mul_nonneg hx hz, mul_le_mul_of_nonneg_right five (mul_nonneg hx hz)]
theorem cost_le {l e a y : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hy : 0 ≤ y) (b : l ≤ a ^ 2) (c : e ≤ y ^ 2) :
    √(e + 2 * √(l * e)) ≤ √(y ^ 2 + 2 * y * a) := by
  have r : √(l * e) ≤ a * y := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_right b he).trans (mul_le_mul_of_nonneg_left c (sq_nonneg _))⟩
  exact Real.sqrt_le_sqrt (by nlinarith)
theorem tri_nonneg (n : ℕ) : (0 : ℝ) ≤ n * (n - 1) / 2 := by
  rcases n with _ | n
  · simp
  · push_cast; have := Nat.cast_nonneg (α := ℝ) n; nlinarith
/-- The factor scales with γ and with the norm of the state. -/
theorem factor_mul (c d n : ℕ) {g : ℝ} (hg : 0 ≤ g) : factor c d n * g =
    (2 * √(2 * d * c * (c + n) * g) + √(√((n * c + n * (n - 1) / 2) * g) ^ 2 + 2 * √((n * c + n * (n - 1) / 2) * g) *
      (√5 * (2 * √(2 * d * c * (c + n) * g)) + √(n * c * g)))) ^ 2 := by
  have := tri_nonneg n
  simp only [factor, Real.sqrt_mul' _ hg]
  set x := 2 * √(2 * (d : ℝ) * c * (c + n)); set y := √((n : ℝ) * c + n * (n - 1) / 2); set z := √((n : ℝ) * c)
  have e : (y * √g) ^ 2 + 2 * (y * √g) * (√5 * (2 * (√(2 * (d : ℝ) * c * (c + n)) * √g)) + z * √g) =
      (y ^ 2 + 2 * y * (√5 * x + z)) * g := by
    have s := Real.sq_sqrt hg
    simp only [x]; linear_combination (y ^ 2 + 2 * y * (√5 * (2 * √(2 * (d : ℝ) * c * (c + n))) + z)) * s
  rw [e, Real.sqrt_mul' _ hg, ← mul_assoc 2, ← add_mul, mul_pow, Real.sq_sqrt hg]
theorem scale (ψ : B → ℂ) (c d n : ℕ) (hγ : 0 ≤ γ) : 2 * √(2 * d * c * (c + n) * γ) * √(nrm (start ψ : St B C V)) =
    2 * √(2 * d * c * (c + n) * (γ * nrm (start ψ : St B C V))) := by
  rw [mul_assoc 2, ← Real.sqrt_mul (by positivity), mul_assoc _ γ]
/-- The weight, over all classical calls, of the values that make a first clash. -/
theorem clash_weight (t : Run B C V) (ψ : B → ℂ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => false) (start ψ) c d n 0) : let g := γ * nrm (start ψ : St B C V)
    t.total (fun Rc j Ψ => weight Rc j (outside f (fun _ _ => True) (meets f (fun _ => True) j)) Ψ) (start ψ) (fun _ => none) ≤
      (√5 * (2 * √(2 * d * c * (c + n) * g)) + √(n * c * g)) ^ 2 := by
  intro g
  let far (Rc : DB C V) (j : C) (E : DB C V) : Set V := meets f (fun _ => True) j E \ loose f Rc j E
  have W₂ := walk_squares t ψ hγ hf both (fun _ => False) (fun _ _ _ => ∅) (loose f) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ h => h.elim) (fun Rc j E hj hE _ h => ⟨by simp, fun u hu => clashOn_put hE (by simpa [loose] using hu) fun a q => ⟨hj, q⟩,
      fun u hu => by
        rcases hu.new with ⟨a, ha, b, hb, -, -, r₁, r₂, r₃⟩ | ⟨a, -, ⟨-, r | r⟩, -⟩
        · exact absurd ⟨a, ha, b, hb, r₁, r₂, (put_none r₃.1).2, (put_none r₃.2).2⟩ h
        · exact absurd rfl (put_none r.1).1
        · exact absurd rfl (put_none r.2).1, by simp [chance]⟩) hs hc
  have W₁ := walk_squares t ψ hγ hf some' (fun _ => False) (loose f) far (fun _ => c * γ) (fun _ => by positivity)
    (fun _ _ h => h.elim) (fun Rc j E hj hE hL h => ⟨Set.disjoint_sdiff_right, fun u hu => by
        rcases hu with hu | hu
        · exact clashOn_put hE hu fun _ _ => .inl hj
        · exact clashOn_put hE hu.1 fun _ _ => .inl hj,
      fun u hu => by
        rcases hu.new with ⟨a, ha, b, hb, -, -, r₁, r₂, r₃⟩ | ⟨a, ha, ⟨-, r⟩, he⟩
        · exact absurd ⟨a, ha, b, hb, r₁, r₂, r₃.imp (fun r => (put_none r).2) fun r => (put_none r).2⟩ h
        · refine ⟨a, ha, ?_, he⟩
          rcases r with (r | r) | (r | r)
          exacts [absurd rfl (put_none r).1, (put_none r).2, (put_none r).2, absurd rfl (put_none r).1],
      chance_meets hγ hf hE hL⟩) hs hc
  have tn {φ : DB C V → C → St B C V → ℝ} (h : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) := total_nonneg h t (start ψ) fun _ => none
  have tw (L : DB C V → C → DB C V → Set V) := tn fun Rc j Ψ => weight_nonneg' Rc j (L Rc j) Ψ
  have e₁ := total_count (c * γ) 0 (by positivity) le_rfl t hs _ (fun _ => none) c d n 0 hc
  simp only [mul_zero, add_zero] at e₁
  simp only [zero_mul, total_nil, mul_zero, Real.sqrt_zero, add_zero] at W₂
  have gN : 0 ≤ g := mul_nonneg hγ (nrm_nonneg _)
  rw [scale ψ c d n hγ] at W₂ W₁
  refine le_trans ?_ (join_two (tw fun Rc j => outside f (both Rc) (loose f Rc j))
    (tw fun Rc j => outside f (some' Rc) (far Rc j)) (by positivity) (Real.sqrt_nonneg _)
    (tn fun _ _ Ψ => mul_nonneg (by positivity) (nrm_nonneg Ψ))
    ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (win_nonneg _ t _ _))).trans W₂)
    (total_le (fun Rc j Ψ => ?_) t _ _) (e₁.trans (le_of_eq ?_))
    ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (win_nonneg _ t _ _))).trans W₁))
  · rw [← one_mul (Run.total (fun Rc j Ψ => weight Rc j (outside f (some' Rc) (far Rc j)) Ψ) _ _ _), ← total_lin]
    refine total_le (fun Rc j Ψ => weight_cover Rc j (fun E u hu => ?_) Ψ) t _ _
    by_cases h : ClashOn f (fun _ _ => True) E
    · simp [outside, h] at hu
    · have h' (P) : ¬ ClashOn f P E := fun ⟨a, ha, b, hb, r₁, r₂, _⟩ => h ⟨a, ha, b, hb, r₁, r₂, trivial⟩
      simp only [outside, h', if_false] at hu ⊢
      by_cases l : u ∈ loose f Rc j E
      exacts [.inl l, .inr ⟨hu, l⟩]
  · have := weight_cover Rc j (L := outside f (some' Rc) (loose f Rc j)) (L₁ := outside f (both Rc) (loose f Rc j))
      (L₂ := fun _ => ∅) (fun E u hu => ?_) Ψ
    · simpa [weight] using this
    · by_cases h : ClashOn f (some' Rc) E
      · simp [outside, h] at hu
      · have h' : ¬ ClashOn f (both Rc) E := fun ⟨a, ha, b, hb, r₁, r₂, r₃⟩ => h ⟨a, ha, b, hb, r₁, r₂, .inl r₃.1⟩
        exact .inl (by simpa [outside, h, h'] using hu)
  · rw [Real.sq_sqrt (by positivity)]; simp only [g]; ring
/-- From weights to chances. -/
theorem chance_of_win (t : Run B C V) (ψ : B → ℂ) (F : DB C V → Prop) {e : ℝ} (he : 0 ≤ e) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (h : t.win F (start ψ) (fun _ => none) ≤ e * nrm (start ψ : St B C V)) : t.chance ψ F ≤ e := by
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hn : nrm (start ψ : St B C V) = Fintype.card (C → V) * ∑ b, ‖ψ b‖ ^ 2 := by
    simp [nrm, start, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  show t.win F (start ψ) (fun _ => none) / Fintype.card (C → V) ≤ _
  rw [div_le_iff₀ hM]
  refine h.trans ?_
  rw [hn]
  exact mul_le_mul_of_nonneg_left (by nlinarith) he
theorem hybrid_run (t : Run B C V) (ψ : B → ℂ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => false) (start ψ) c d n 0) :
    t.chance ψ (Clash f) ≤ factor c d n * γ := by
  have W₀ := walk_squares t ψ hγ hf (fun _ _ _ => True) (Clash f) (fun _ => meets f fun _ => True) (fun _ _ _ => ∅)
    (fun Rc => c * γ + held Rc * γ) (fun _ => by positivity)
    (fun _ _ h hw => by obtain ⟨a, ha, b, hb, r₁, r₂⟩ := clash_within hw h; exact ⟨a, ha, b, hb, r₁, r₂, trivial⟩)
    (fun Rc j E hj hE hL h => ⟨by simp, fun u hu => clashOn_put hE (by simpa using hu) fun _ q => q,
      fun u hu => by
        rcases hu.new with ⟨a, ha, b, hb, -, -, r⟩ | ⟨a, ha, -, he⟩
        · exact absurd ⟨a, ha, b, hb, r⟩ h
        · exact ⟨a, ha, trivial, he⟩, by
        refine (chance_meets (s := c + held Rc) hγ hf hE ?_).trans (le_of_eq (by push_cast; ring))
        have sub : {x | E x ≠ none ∧ True} ⊆ {x | E x ≠ none ∧ Rc x = none} ∪ ↑(univ.filter fun x => Rc x ≠ none) := fun x hx => by
          by_cases h : Rc x = none
          · exact .inl ⟨hx.1, h⟩
          · exact .inr (by simpa using h)
        refine (Set.encard_le_encard sub).trans ((Set.encard_union_le _ _).trans ?_)
        rw [Set.encard_coe_eq_coe_finsetCard]
        push_cast
        exact add_le_add hL le_rfl⟩) hs hc
  have tn {φ : DB C V → C → St B C V → ℝ} (h : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) := total_nonneg h t (start ψ) fun _ => none
  have h0 : held (fun _ => none : DB C V) = 0 := by simp [held]
  have e₀ := total_count (c * γ) γ (by positivity) hγ t hs _ (fun _ => none) c d n 0 hc
  simp only [h0, Nat.cast_zero, zero_mul, add_zero] at e₀
  have tri := tri_nonneg n
  have gN : 0 ≤ γ * nrm (start ψ : St B C V) := mul_nonneg hγ (nrm_nonneg _)
  rw [scale ψ c d n hγ] at W₀
  refine chance_of_win t ψ _ (mul_nonneg (sq_nonneg _) hγ) hψ ?_
  rw [mul_assoc, factor_mul c d n gN, ← Real.sq_sqrt (win_nonneg (Clash f) t (start ψ) fun _ => none)]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (le_add_of_nonneg_right
    (tn fun _ _ _ => weight_nonneg' _ _ _ _))).trans (W₀.trans (add_le_add le_rfl (cost_le
      (tn fun _ _ Ψ => mul_nonneg (by positivity) (nrm_nonneg Ψ)) (by positivity) (Real.sqrt_nonneg _)
      (clash_weight t ψ hγ hf hs hc) (e₀.trans (le_of_eq ?_)))))) 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) gN)]; ring
end Common.Walk
