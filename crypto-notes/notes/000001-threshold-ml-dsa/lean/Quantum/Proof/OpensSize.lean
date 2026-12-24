import Quantum.Proof.OpensParts
/-! # Sizes of families, and the number slack that no step raises -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Opened
open Classical Finset Function
variable {Y J K C B B' ι : Type} [Fintype Y] [Fintype J] [Fintype K] [Fintype B] [Fintype B'] [Fintype ι]

/-- The root of a sum of squares. -/
def rt (u : ι → ℝ) : ℝ := √(∑ i, u i ^ 2)
theorem rt_nonneg (u : ι → ℝ) : 0 ≤ rt u := Real.sqrt_nonneg _
theorem rt_sq (u : ι → ℝ) : rt u ^ 2 = ∑ i, u i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
theorem dot_le (u v : ι → ℝ) : ∑ i, u i * v i ≤ rt u * rt v := by
  unfold rt
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ _ _)
theorem rt_le {w u v : ι → ℝ} {a : ℝ} (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ u i + a * v i) :
    rt w ≤ rt u + a * rt v := by
  have hu := rt_nonneg u; have hv := rt_nonneg v
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc ∑ i, w i ^ 2 ≤ ∑ i, (u i ^ 2 + 2 * a * (u i * v i) + a ^ 2 * v i ^ 2) :=
        sum_le_sum fun i _ => (pow_le_pow_left₀ (h0 i) (h i) 2).trans (le_of_eq (by ring))
    _ = rt u ^ 2 + 2 * a * ∑ i, u i * v i + a ^ 2 * rt v ^ 2 := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, rt_sq, rt_sq]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (dot_le u v) (show 0 ≤ 2 * a by positivity)]

theorem sq_nonneg' (f : Vc J K Y B) : 0 ≤ sq f := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
/-- The norm with a weight on each set. -/
def wn (ω : Finset J → ℝ) (Φ : Fam J K Y B) : ℝ := √(∑ T, ω T * sq (Φ T))
theorem fn_eq (p : Finset J → Prop) (Φ : Fam J K Y B) : fn p Φ = wn (fun T => if p T then 1 else 0) Φ := by
  unfold fn wn; congr 1; exact sum_congr rfl fun T _ => by by_cases h : p T <;> simp [h]
theorem spr_eq (Φ : Fam J K Y B) : spr Φ = wn (fun T => T.card) Φ := rfl
theorem wn_le {ω ω' : Finset J → ℝ} {Φ : Fam J K Y B} {Ψ : Fam J K Y B'}
    (h : ∑ T, ω' T * sq (Ψ T) ≤ ∑ T, ω T * sq (Φ T)) : wn ω' Ψ ≤ wn ω Φ := Real.sqrt_le_sqrt h
theorem wn_sq {ω : Finset J → ℝ} (h : ∀ T, 0 ≤ ω T) (Φ : Fam J K Y B) : wn ω Φ ^ 2 = ∑ T, ω T * sq (Φ T) :=
  Real.sq_sqrt (sum_nonneg fun T _ => mul_nonneg (h T) (sq_nonneg' _))
theorem wn_res {ω : Finset J → ℝ} (h : ∀ T, 0 ≤ ω T) (Φ : Fam J K Y (ι × B)) : wn ω Φ = rt fun i => wn ω (res i Φ) := by
  unfold rt
  simp only [wn_sq h]
  unfold wn; congr 1
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← mul_sum]; congr 1
  unfold sq res
  rw [sum_comm (s := (univ : Finset ι))]
  exact sum_congr rfl fun w _ => Fintype.sum_prod_type _
theorem ite_nonneg' (p : Finset J → Prop) (T : Finset J) : (0 : ℝ) ≤ if p T then 1 else 0 := by split_ifs <;> norm_num
theorem fn_res (p : Finset J → Prop) (Φ : Fam J K Y (ι × B)) : fn p Φ = rt fun i => fn p (res i Φ) := by
  simp only [fn_eq]; exact wn_res (ite_nonneg' p) Φ
theorem spr_res (Φ : Fam J K Y (ι × B)) : spr Φ = rt fun i => spr (res i Φ) := wn_res (fun _ => Nat.cast_nonneg _) Φ
theorem fn_nonneg (p : Finset J → Prop) (Φ : Fam J K Y B) : 0 ≤ fn p Φ := Real.sqrt_nonneg _
theorem spr_nonneg (Φ : Fam J K Y B) : 0 ≤ spr Φ := Real.sqrt_nonneg _
theorem spr_rt (Φ : Fam J K Y B) : spr Φ = rt fun j => fn (j ∈ ·) Φ := by
  unfold rt
  simp only [fn_eq, wn_sq (ite_nonneg' _)]
  unfold spr; congr 1
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_mul]; congr 1
  have e : (T.card : ℝ) = ∑ j, if j ∈ T then (1 : ℝ) else 0 := by simp
  rw [e]; exact sum_congr rfl fun j _ => by congr
theorem sq_app {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) (Φ : Fam J K Y B) (T) : sq (app O Φ T) ≤ sq (Φ T) :=
  sum_le_sum fun w _ => h w _
theorem wn_app {ω : Finset J → ℝ} (hω : ∀ T, 0 ≤ ω T) {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) (Φ : Fam J K Y B) :
    wn ω (app O Φ) ≤ wn ω Φ := wn_le (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (sq_app h Φ T) (hω T))
theorem fn_app (p : Finset J → Prop) {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) (Φ : Fam J K Y B) :
    fn p (app O Φ) ≤ fn p Φ := by simp only [fn_eq]; exact wn_app (ite_nonneg' p) h Φ
theorem spr_app {O : Maps J K Y B B'} (h : ∀ w, Shrinks (O w)) (Φ : Fam J K Y B) : spr (app O Φ) ≤ spr Φ :=
  wn_app (fun _ => Nat.cast_nonneg _) h Φ
theorem app_sub (O : Maps J K Y B B') (Φ Φ' : Fam J K Y B) : app O Φ - app O Φ' = app O (Φ - Φ') := by
  funext T w; simp [app]

/-- The norm of the whole family. -/
abbrev nn (Φ : Fam J K Y B) : ℝ := fn (fun _ => True) Φ
def poly (b n n' x x' e : ℝ) : ℝ := (x + b * n) ^ 2 + (e + b * (x + x') + b ^ 2 * (n / 2 + n')) * (n + n')
def slack (ok : Finset J → Prop) (b : ℝ) (Φ Φ' : Fam J K Y B) : ℝ :=
  poly b (nn Φ) (nn Φ') (spr Φ) (spr Φ') (fn ok (Φ - Φ'))
/-- What a step of size a does to the five sizes. -/
structure Agg (ok ok' : Finset J → Prop) (a : ℝ) (Φ Φ' : Fam J K Y B) (Ψ Ψ' : Fam J K Y B') : Prop where
  n : nn Ψ ≤ nn Φ
  n' : nn Ψ' ≤ nn Φ'
  x : spr Ψ ≤ spr Φ + a * nn Φ
  x' : spr Ψ' ≤ spr Φ' + a * nn Φ'
  e : fn ok' (Ψ - Ψ') ≤ fn ok (Φ - Φ') + a ^ 2 * nn Φ' + a * (spr Φ + spr Φ')
theorem poly_step {a b n n' x x' e m m' y y' f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : 0 ≤ m) (h2 : 0 ≤ m') (h3 : 0 ≤ y)
    (h4 : 0 ≤ y') (h5 : 0 ≤ f) (g1 : m ≤ n) (g2 : m' ≤ n') (g3 : y ≤ x + a * n) (g4 : y' ≤ x' + a * n')
    (g5 : f ≤ e + a ^ 2 * n' + a * (x + x')) : poly b m m' y y' f ≤ poly (b + a) n n' x x' e := by
  unfold poly
  have hn : 0 ≤ n := h1.trans g1
  have hn' : 0 ≤ n' := h2.trans g2
  refine add_le_add (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left g1 hb]) 2)
    (mul_le_mul ?_ (add_le_add g1 g2) (by positivity) ?_)
  · nlinarith [mul_le_mul_of_nonneg_left g3 hb, mul_le_mul_of_nonneg_left g4 hb, mul_nonneg (mul_nonneg ha hb) hn',
      mul_le_mul_of_nonneg_left g1 (sq_nonneg b), mul_le_mul_of_nonneg_left g2 (sq_nonneg b), mul_nonneg (sq_nonneg a) hn]
  · nlinarith [mul_le_mul_of_nonneg_left g3 hb, mul_le_mul_of_nonneg_left g4 hb, mul_nonneg (mul_nonneg ha hb) hn',
      mul_nonneg (sq_nonneg b) hn, mul_nonneg (sq_nonneg b) hn', mul_nonneg (sq_nonneg a) hn, mul_nonneg hb h3,
      mul_nonneg hb h4]
theorem Agg.slack_le {ok ok' : Finset J → Prop} {a b : ℝ} {Φ Φ' : Fam J K Y B} {Ψ Ψ' : Fam J K Y B'}
    (h : Agg ok ok' a Φ Φ' Ψ Ψ') (ha : 0 ≤ a) (hb : 0 ≤ b) : slack ok' b Ψ Ψ' ≤ slack ok (b + a) Φ Φ' :=
  poly_step ha hb (fn_nonneg _ _) (fn_nonneg _ _) (spr_nonneg _) (spr_nonneg _) (fn_nonneg _ _) h.n h.n' h.x h.x' h.e
theorem poly_sum {b : ℝ} (hb : 0 ≤ b) (n n' x x' e : ι → ℝ) :
    ∑ i, poly b (n i) (n' i) (x i) (x' i) (e i) ≤ poly b (rt n) (rt n') (rt x) (rt x') (rt e) := by
  have e1 (n n' x x' e : ℝ) : poly b n n' x x' e = x * x + 3 * b * (x * n) + 3 / 2 * b ^ 2 * (n * n) + e * n + e * n' +
      b * (x * n') + b * (x' * n) + b * (x' * n') + 3 / 2 * b ^ 2 * (n * n') + b ^ 2 * (n' * n') := by unfold poly; ring
  simp only [e1, sum_add_distrib, ← mul_sum]
  have hb2 := sq_nonneg b
  have := dot_le x x; have := dot_le x n; have := dot_le n n; have := dot_le e n; have := dot_le e n'
  have := dot_le x n'; have := dot_le x' n; have := dot_le x' n'; have := dot_le n n'; have := dot_le n' n'
  gcongr
/-- The parts of a pair of families on a product share its slack. -/
theorem kids (ok : Finset J → Prop) {b : ℝ} (hb : 0 ≤ b) (Ψ Ψ' : Fam J K Y (ι × B)) :
    ∑ i, slack ok b (res i Ψ) (res i Ψ') ≤ slack ok b Ψ Ψ' := by
  unfold slack nn
  rw [fn_res _ Ψ, fn_res _ Ψ', spr_res Ψ, spr_res Ψ', fn_res ok (Ψ - Ψ')]
  exact poly_sum hb _ _ _ _ _
/-- A step on each part is a step on the whole. -/
theorem agg_of_res {ok ok' : Finset J → Prop} {a : ℝ} (ha : 0 ≤ a) {Φ Φ' : Fam J K Y (ι × B)} {Ψ Ψ' : Fam J K Y (ι × B')}
    (h : ∀ i, Agg ok ok' a (res i Φ) (res i Φ') (res i Ψ) (res i Ψ')) : Agg ok ok' a Φ Φ' Ψ Ψ' := by
  have le {w u : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ u i) : rt w ≤ rt u := by
    simpa using rt_le (v := u) le_rfl h0 (fun i => by simpa using h i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold nn; rw [fn_res _ Ψ, fn_res _ Φ]; exact le (fun _ => fn_nonneg _ _) fun i => (h i).n
  · unfold nn; rw [fn_res _ Ψ', fn_res _ Φ']; exact le (fun _ => fn_nonneg _ _) fun i => (h i).n'
  · unfold nn; rw [spr_res Ψ, spr_res Φ, fn_res _ Φ]; exact rt_le ha (fun _ => spr_nonneg _) fun i => (h i).x
  · unfold nn; rw [spr_res Ψ', spr_res Φ', fn_res _ Φ']; exact rt_le ha (fun _ => spr_nonneg _) fun i => (h i).x'
  · unfold nn; rw [fn_res ok' (Ψ - Ψ'), fn_res ok (Φ - Φ'), spr_res Φ, spr_res Φ', fn_res _ Φ']
    have s1 := rt_le (w := fun i => fn ok' (res i (Ψ - Ψ'))) (u := fun i => fn ok (res i (Φ - Φ')))
      (v := fun i => a * nn (res i Φ') + (spr (res i Φ) + spr (res i Φ'))) ha (fun _ => fn_nonneg _ _)
      fun i => (h i).e.trans (le_of_eq (by show _ = fn ok (res i Φ - res i Φ') + _; ring))
    have s2 := rt_le (w := fun i => a * nn (res i Φ') + (spr (res i Φ) + spr (res i Φ')))
      (u := fun i => spr (res i Φ) + spr (res i Φ')) (v := fun i => nn (res i Φ')) ha
      (fun i => add_nonneg (mul_nonneg ha (fn_nonneg _ _)) (add_nonneg (spr_nonneg _) (spr_nonneg _)))
      fun i => le_of_eq (by ring)
    have s3 := rt_le (w := fun i => spr (res i Φ) + spr (res i Φ')) (u := fun i => spr (res i Φ))
      (v := fun i => spr (res i Φ')) zero_le_one (fun i => add_nonneg (spr_nonneg _) (spr_nonneg _)) fun i => by simp
    unfold nn at s1 s2
    nlinarith [mul_le_mul_of_nonneg_left s2 ha, mul_le_mul_of_nonneg_left s3 ha]
end Quantum.Opened
