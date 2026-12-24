import Ml87.Quantum.Proof.OpensSize
-- A copy of `Quantum.Proof.OpensGain` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What steps at addresses, folds of them and classical calls do to the sizes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Finset Function
variable {Y J K C B B' B'' : Type} [Fintype Y] [Fintype J] [Fintype K] [Nonempty K] [Fintype B] [Fintype B'] [Fintype B'']

/-- The sizes address by address, where β j is the size of the steps at j. -/
structure Gain (ok : Finset J → Prop) (β : J → ℝ) (Φ Φ' : Fam J K Y B) (Ψ Ψ' : Fam J K Y B') : Prop where
  n : nn Ψ ≤ nn Φ
  n' : nn Ψ' ≤ nn Φ'
  x : ∀ j, fn (j ∈ ·) Ψ ≤ fn (j ∈ ·) Φ + β j * nn Φ
  x' : ∀ j, fn (j ∈ ·) Ψ' ≤ fn (j ∈ ·) Φ' + β j * nn Φ'
  e : fn ok (Ψ - Ψ') ≤ fn ok (Φ - Φ') + ∑ j, (β j ^ 2 * nn Φ' + β j * (fn (j ∈ ·) Φ + fn (j ∈ ·) Φ'))
variable {ok : Finset J → Prop} {Φ Φ' : Fam J K Y B}
theorem gain_app {β : J → ℝ} (hβ : ∀ j, 0 ≤ β j) {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) :
    Gain ok β Φ Φ' (app O Φ) (app O Φ') := by
  refine ⟨fn_app _ h _, fn_app _ h _, fun j => (fn_app _ h _).trans ?_, fun j => (fn_app _ h _).trans ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (hβ j) (fn_nonneg _ _))
  · exact le_add_of_nonneg_right (mul_nonneg (hβ j) (fn_nonneg _ _))
  · rw [app_sub]
    exact (fn_app _ h _).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => add_nonneg
      (mul_nonneg (sq_nonneg _) (fn_nonneg _ _)) (mul_nonneg (hβ j) (add_nonneg (fn_nonneg _ _) (fn_nonneg _ _)))))
theorem Gain.trans {β γ : J → ℝ} {Ψ Ψ' : Fam J K Y B'} {Ω Ω' : Fam J K Y B''} (h : Gain ok β Φ Φ' Ψ Ψ')
    (g : Gain ok γ Ψ Ψ' Ω Ω') (hγ : ∀ j, 0 ≤ γ j) (d : ∀ j, β j = 0 ∨ γ j = 0) : Gain ok (β + γ) Φ Φ' Ω Ω' := by
  refine ⟨g.n.trans h.n, g.n'.trans h.n', fun j => ?_, fun j => ?_, ?_⟩
  · have := g.x j; have := h.x j; have := mul_le_mul_of_nonneg_left h.n (hγ j)
    simp only [Pi.add_apply]; linarith
  · have := g.x' j; have := h.x' j; have := mul_le_mul_of_nonneg_left h.n' (hγ j)
    simp only [Pi.add_apply]; linarith
  · refine g.e.trans ((add_le_add h.e le_rfl).trans ?_)
    rw [add_assoc, ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
    rcases d j with e | e
    · have a1 := h.x j; have a2 := h.x' j
      simp only [Pi.add_apply, e, zero_add, zero_mul, add_zero] at a1 a2 ⊢
      have := mul_le_mul_of_nonneg_left h.n' (sq_nonneg (γ j))
      have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (hγ j)
      nlinarith
    · simp [e]
theorem Gain.agg {β : J → ℝ} {a : ℝ} {Ψ Ψ' : Fam J K Y B'} (h : Gain ok β Φ Φ' Ψ Ψ') (ha : 0 ≤ a)
    (hs : ∑ j, β j ^ 2 ≤ a ^ 2) : Agg ok ok a Φ Φ' Ψ Ψ' := by
  have hr : rt β ≤ a := Real.sqrt_le_iff.2 ⟨ha, hs⟩
  have sp {Φ : Fam J K Y B} {Ψ : Fam J K Y B'} (hx : ∀ j, fn (j ∈ ·) Ψ ≤ fn (j ∈ ·) Φ + β j * nn Φ) :
      spr Ψ ≤ spr Φ + a * nn Φ := by
    rw [spr_rt, spr_rt]
    refine (rt_le (v := β) (fn_nonneg (fun _ => True) Φ) (fun _ => fn_nonneg _ _) fun j => (hx j).trans (by rw [mul_comm])).trans ?_
    rw [mul_comm a]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (fn_nonneg _ _))
  refine ⟨h.n, h.n', sp h.x, sp h.x', h.e.trans ?_⟩
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  have a1 := dot_le β fun j => fn (j ∈ ·) Φ
  have a2 := dot_le β fun j => fn (j ∈ ·) Φ'
  rw [← spr_rt] at a1 a2
  have := mul_le_mul_of_nonneg_right hs (fn_nonneg (fun _ => True) Φ')
  have := mul_le_mul_of_nonneg_right hr (spr_nonneg Φ)
  have := mul_le_mul_of_nonneg_right hr (spr_nonneg Φ')
  unfold nn at *
  linarith
/-- The size of a step on n keys. -/
def bs (K : Type) [Fintype K] (n : ℕ) : ℝ := 2 * √(n / Fintype.card K : ℝ)
theorem bs_nonneg (n : ℕ) : 0 ≤ bs K n := by unfold bs; positivity
theorem bs_sq (n : ℕ) : bs K n ^ 2 = 4 * n / Fintype.card K := by
  unfold bs; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
variable {c : Ctx J K Y C}
theorem gain_step (ad : Address) (hc : c.Ok) {j n} {O : Maps J K Y B B'} {O₀} (hO : Reads c j n O O₀) (h : Split c Φ)
    (h' : Good c Φ') : Gain c.ok (fun i => if i = j then bs K n else 0) Φ Φ' (stepR c j O Φ) (stepI c j n O O₀ Φ') := by
  by_cases hj : j ∈ c.shown
  · simp only [stepR, stepI, if_pos hj]
    exact gain_app (fun i => by split_ifs; exacts [bs_nonneg n, le_rfl]) hO.1
  obtain ⟨a1, a2, a3, a4⟩ := ad Y J K C B B' c j n O O₀ Φ Φ' hc hj hO h h'
  refine ⟨(a1 _ fun _ => Iff.rfl).1, (a1 _ fun _ => Iff.rfl).2, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases e : i = j
    · subst e; rw [if_pos rfl]; exact a2
    · rw [if_neg e, zero_mul, add_zero]; exact (a1 (i ∈ ·) fun T => by simp [e]).1
  · by_cases e : i = j
    · subst e; rw [if_pos rfl]; exact a3
    · rw [if_neg e, zero_mul, add_zero]; exact (a1 (i ∈ ·) fun T => by simp [e]).2
  · rw [sum_eq_single j (fun i _ e => by simp [e]) (by simp), if_pos rfl, ← add_assoc]; exact a4

def foldR (c : Ctx J K Y C) (O : J → Maps J K Y B B) (L : List J) (Φ : Fam J K Y B) : Fam J K Y B :=
  L.foldl (fun Φ j => stepR c j (O j) Φ) Φ
def foldI (c : Ctx J K Y C) (n : J → ℕ) (O : J → Maps J K Y B B) (O₀ : J → (B → ℂ) →ₗ[ℂ] (B → ℂ)) (L : List J)
    (Φ : Fam J K Y B) : Fam J K Y B := L.foldl (fun Φ j => stepI c j (n j) (O j) (O₀ j) Φ) Φ
variable {n : J → ℕ} {O : J → Maps J K Y B B} {O₀ : J → (B → ℂ) →ₗ[ℂ] (B → ℂ)}
theorem fold_keeps (kp : Keeps) (hc : c.Ok) (hO : ∀ j, Reads c j (n j) (O j) (O₀ j)) (L : List J) :
    ∀ Φ : Fam J K Y B, (Split c Φ → Split c (foldR c O L Φ)) ∧ (Good c Φ → Good c (foldI c n O O₀ L Φ)) ∧
      ∑ T, foldR c O L Φ T = fun w => L.foldl (fun v j => O j w v) ((∑ T, Φ T) w) := by
  induction L with
  | nil => exact fun Φ => ⟨id, id, rfl⟩
  | cons j L ih =>
    intro Φ
    obtain ⟨a1, a2, a3⟩ := (kp Y J K C B B c Φ hc).1 j (n j) (O j) (O₀ j) (hO j)
    refine ⟨fun h => (ih _).1 (a1 h), fun h => (ih _).2.1 (a2 h), ?_⟩
    have := (ih (stepR c j (O j) Φ)).2.2
    rw [a3] at this
    exact this
theorem fold_gain (ad : Address) (kp : Keeps) (hc : c.Ok) (hO : ∀ j, Reads c j (n j) (O j) (O₀ j)) (L : List J)
    (hL : L.Nodup) : ∀ Φ Φ' : Fam J K Y B, Split c Φ → Good c Φ' →
    Gain c.ok (fun i => if i ∈ L then bs K (n i) else 0) Φ Φ' (foldR c O L Φ) (foldI c n O O₀ L Φ') := by
  induction L with
  | nil => exact fun Φ Φ' _ _ => ⟨le_rfl, le_rfl, fun j => by simp [foldR], fun j => by simp [foldI], by simp [foldR, foldI]⟩
  | cons j L ih =>
    intro Φ Φ' h h'
    obtain ⟨hj, hL⟩ := List.nodup_cons.1 hL
    have g := (gain_step ad hc (hO j) h h').trans (ih hL _ _ (((kp Y J K C B B c Φ hc).1 j _ _ _ (hO j)).1 h)
      (((kp Y J K C B B c Φ' hc).1 j _ _ _ (hO j)).2.1 h')) (fun i => by split_ifs; exacts [bs_nonneg _, le_rfl])
      fun i => by
        by_cases e : i = j
        · subst e; simp [hj]
        · simp [e]
    have e : (fun i => if i ∈ j :: L then bs K (n i) else 0) =
        (fun i => if i = j then bs K (n j) else 0) + fun i => if i ∈ L then bs K (n i) else 0 := by
      funext i
      by_cases e : i = j
      · subst e; simp [hj]
      · simp [e]
    rw [e]; exact g
theorem fold_twin (kp : Keeps) (tw : Twinned) {c₁ c₀ : Ctx J K Y C} (h₁ : c₁.Ok) (h₀ : c₀.Ok) (hm : Match c₁ c₀)
    (hO : ∀ j, Reads c₁ j (n j) (O j) (O₀ j)) (L : List J) : ∀ Φ₁ Φ₀ : Fam J K Y B, Good c₁ Φ₁ → Good c₀ Φ₀ →
    Agree c₁ c₀ Φ₁ Φ₀ → Agree c₁ c₀ (foldI c₁ n O O₀ L Φ₁) (foldI c₀ n O O₀ L Φ₀) := by
  have hO' (j) : Reads c₀ j (n j) (O j) (O₀ j) := by have := hO j; unfold Reads at *; rwa [← hm.1]
  induction L with
  | nil => exact fun _ _ _ _ h => h
  | cons j L ih =>
    intro Φ₁ Φ₀ g₁ g₀ h
    exact ih _ _ (((kp Y J K C B B c₁ Φ₁ h₁).1 j _ _ _ (hO j)).2.1 g₁) (((kp Y J K C B B c₀ Φ₀ h₀).1 j _ _ _ (hO' j)).2.1 g₀)
      ((tw Y J K C B B c₁ c₀ Φ₁ Φ₀ h₁ h₀ hm g₁ g₀ h).1 j _ _ _ (hO j))
end Quantum.Opened
