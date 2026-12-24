import MoulinTables.Proof.Plan
import MoulinCores.Proof.Gauss

/-! # Sums of noise over panels, the draw in two steps, and even images, for any ring, scale and row -/
noncomputable section
namespace MoulinTables.Flat
open Common Common.Gauss Function Classical
open Finset hiding image
open MoulinCores (Good ripple slight evenFactor smoothFactor one_le_ripple ripple_pow_le conv_ripple conv_indep₂ bind_gauss each_bind
  ratioLe_split ratioLe_split' factor_le')
open scoped ENNReal

/-! ## Sums -/
theorem sum_succ {β : Type} [AddCommMonoid β] {n : ℕ} (f : Fin (n + 1) → PMF β) :
    (each (n + 1) f).map (fun y => ∑ j, y j) = conv (f 0) ((each n fun j => f j.succ).map fun y => ∑ j, y j) :=
  ext_mean fun g => by
    simp only [each, conv, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
theorem sum_zero {β : Type} [AddCommMonoid β] (f : Fin 0 → PMF β) : (each 0 f).map (fun y => ∑ j, y j) = pure 0 :=
  ext_mean fun g => by simp only [each, mean_map, mean_pure', univ_eq_empty, sum_empty]
theorem each_zero (n : ℕ) : (each n fun _ => (pure 0 : PMF ℤ)) = pure 0 := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    refine ext_mean fun g => ?_
    simp only [each, ih, mean_bind', mean_pure']
    exact congrArg g (funext fun i => by cases i using Fin.cases <;> rfl)
theorem indep_zero : indep₂ (fun _ => pure 0) (fun _ => pure 0) = pure 0 :=
  ext_mean fun g => by rw [mean_indep₂, each_zero, each_zero, mean_pure', mean_pure', mean_pure']; rfl
/-- A sum of independent pairs is independent place by place. -/
theorem sum_indep : ∀ (n : ℕ) (a : Fin n → Fin (5 * 256) → PMF ℤ) (b : Fin n → Fin (6 * 256) → PMF ℤ),
    (each n fun j => indep₂ (a j) (b j)).map (fun y => ∑ j, y j) =
      indep₂ (fun i => (each n (a · i)).map fun y => ∑ j, y j) fun i => (each n (b · i)).map fun y => ∑ j, y j
  | 0, a, b => by simp only [sum_zero, indep_zero]
  | n + 1, a, b => by simp only [sum_succ, sum_indep n, conv_indep₂]
/-- One place: the members that meet `P` draw around their centres, and the others add nothing. -/
theorem sum_place {σ : ℝ} (hσ : 75 ≤ σ) : ∀ (n : ℕ) (P : Fin n → Prop) [DecidablePred P] (c : Fin n → ℝ),
    let d := (each n fun j => if P j then gauss σ (c j) else pure 0).map fun y => ∑ j, y j
    let h : ℕ := ∑ j, if P j then 1 else 0; let u := ∑ j, if P j then c j else 0
    (h = 0 ∧ d = pure 0 ∧ u = 0) ∨ (0 < h ∧ RatioLe (ripple ^ n) d (gauss (√h * σ) u))
  | 0, _, _, _ => .inl ⟨rfl, sum_zero _, rfl⟩
  | n + 1, P, _, c => by
    have ih := sum_place hσ n (fun j => P j.succ) fun j => c j.succ
    intro d₀ h₀ u₀
    rw [show d₀ = _ from sum_succ _, show h₀ = _ from Fin.sum_univ_succ _, show u₀ = _ from Fin.sum_univ_succ _]
    clear d₀ h₀ u₀
    dsimp only at ih ⊢
    generalize (∑ j : Fin n, if P j.succ then 1 else 0 : ℕ) = h at *
    generalize (∑ j : Fin n, if P j.succ then c j.succ else 0) = u at *
    generalize PMF.map _ _ = d at *
    have left (d : PMF ℤ) : conv (pure 0) d = d := ext_mean fun g => by simp only [conv, mean_bind', mean_pure', zero_add]
    have right (d : PMF ℤ) : conv d (pure 0) = d := ext_mean fun g => by simp only [conv, mean_bind', mean_pure', add_zero]
    by_cases e : P 0
    · simp only [if_pos e]
      refine .inr ⟨by omega, ?_⟩
      rcases ih with ⟨rfl, rfl, rfl⟩ | ⟨hh, ih⟩
      · exact .of_eq (by simp [right]) (one_le_pow₀ one_le_ripple)
      · have one : (1 : ℝ) ≤ √h := Real.one_le_sqrt.2 (by exact_mod_cast hh)
        have := ((RatioLe.refl (gauss σ (c 0))).conv ih).trans (conv_ripple (a := σ) (b := √h * σ) (c := √(1 + h : ℕ) * σ) hσ (by nlinarith)
          (by positivity) (by simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring) (c 0) u).1
        rwa [one_mul, ← pow_succ] at this
    · simp only [if_neg e, zero_add, left]
      exact ih.imp id fun h => ⟨h.1, h.2.mono (pow_le_pow_right₀ one_le_ripple n.le_succ)⟩
theorem sum_panel {σ : ℝ} (hσ : 75 ≤ σ) {n : ℕ} {H : Finset (Fin n)} (hH : H.Nonempty) (c : Fin n → ℝ) :
    RatioLe (ripple ^ n) ((each n fun j => if j ∈ H then gauss σ (c j) else pure 0).map fun y => ∑ j, y j) (gauss (√(#H) * σ) (∑ j ∈ H, c j)) := by
  have := sum_place hσ n (· ∈ H) c
  simp only [sum_ite_mem, univ_inter, ← card_eq_sum_ones] at this
  rcases this with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hH.card_pos.ne'
  · exact h
/-- The centres of the honest members sum to the grid point and the known offset, up to a multiple of `q`. -/
theorem centres_sum {ι : Type} (n k : ℕ) (H : Finset ι) (unit base : ι → ZMod (2 ^ n)) (move : ι → ℝ) (h : ∑ j ∈ H, unit j = 1) (x : ℤ) :
    ∃ t : ℤ, ∑ j ∈ H, (q * (unit j * k * x + base j).val / 2 ^ n + move j : ℝ) =
      k * q / 2 ^ n * x + (q * (∑ j ∈ H, base j).val / 2 ^ n + ∑ j ∈ H, move j) + (q * t : ℤ) := by
  have d : ((2 ^ n : ℕ) : ℤ) ∣ ∑ j ∈ H, ((unit j * k * x + base j).val : ℤ) - k * x - (∑ j ∈ H, base j).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, sum_add_distrib, ← sum_mul, h]
    ring
  obtain ⟨t, e⟩ := d
  refine ⟨t, ?_⟩
  have e' := congrArg (Int.cast : ℤ → ℝ) e
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat] at e' ⊢
  rw [sum_add_distrib, ← sum_div, ← mul_sum, sub_eq_iff_eq_add.1 (sub_eq_iff_eq_add.1 e')]
  field_simp
  ring
/-- All members of all panels, around centres that sum to `u` up to multiples of `q`. -/
theorem sum_panels {σ : ℝ × ℝ} (h1 : 75 ≤ σ.1) (h2 : 75 ≤ σ.2) {n : ℕ} (hn : n ≤ 256) {H₁ : Fin (5 * 256) → Finset (Fin n)}
    {H₂ : Fin (6 * 256) → Finset (Fin n)} (n1 : ∀ i, (H₁ i).Nonempty) (n2 : ∀ i, (H₂ i).Nonempty) (c₁ : Fin n → Vec 5 ℝ) (c₂ : Fin n → Vec 6 ℝ)
    (u₁ : Vec 5 ℝ) (u₂ : Vec 6 ℝ) (e1 : ∀ i, ∃ t : ℤ, ∑ j ∈ H₁ i, c₁ j i = u₁ i + (q * t : ℤ)) (e2 : ∀ i, ∃ t : ℤ, ∑ j ∈ H₂ i, c₂ j i = u₂ i + (q * t : ℤ)) :
    RatioLe slight ((each n fun j => indep₂ (fun i => if j ∈ H₁ i then gauss σ.1 (c₁ j i) else pure 0)
        fun i => if j ∈ H₂ i then gauss σ.2 (c₂ j i) else pure 0).map fun y => (modq (∑ j, y j).1, modq (∑ j, y j).2))
      ((indep₂ (fun i => gauss (√(#(H₁ i)) * σ.1) (u₁ i)) fun i => gauss (√(#(H₂ i)) * σ.2) (u₂ i)).map fun y => (modq y.1, modq y.2)) := by
  choose t₁ e1 using e1
  choose t₂ e2 using e2
  have r := (ratioLe_indep₂ (fun i => sum_panel h1 (n1 i) (c₁ · i)) fun i => sum_panel h2 (n2 i) (c₂ · i)).map fun y : Pair => (modq y.1, modq y.2)
  rw [← sum_indep, PMF.map_comp, ← pow_mul, ← pow_mul, ← pow_add] at r
  refine (r.mono (ripple_pow_le (by omega))).trans (k' := 1) (.of_eq ?_ le_rfl) |>.mono (mul_one _).le
  have nz {m : ℕ} {H : Finset (Fin n)} (hH : H.Nonempty) {s : ℝ} (hs : 75 ≤ s) : √(#H : ℝ) * s ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast hH.card_pos)) (by linarith)
  have z {m : ℕ} (y t : Vec m ℤ) : modq (y + fun i => q * t i) = modq y := funext fun i => by
    simp only [modq, Pi.add_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  refine ext_mean fun g => ?_
  simp only [mean_map, mean_indep₂, e1, e2]
  rw [← each_gauss_map_add (fun i => nz (m := 0) (n1 i) h1) u₁ fun i => q * t₁ i, ← each_gauss_map_add (fun i => nz (m := 0) (n2 i) h2) u₂ fun i => q * t₂ i]
  simp only [mean_map, z]

/-! ## Two steps against one -/
variable {r : Row} {v : Moves}
theorem smooth_ge (r : Row) : 75 ^ 2 ≤ r.smooth₁ ∧ 75 ^ 2 ≤ r.smooth₂ := by
  cases r <;> norm_num [Row.smooth₁, Row.smooth₂, Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, q]
/-- The summed noise in one draw, around the grid point of `x`. -/
def spread (v : Moves) (r : Row) (x : Pair) : PMF Pair :=
  indep₂ (fun i => gauss (v.dev.1 i) (r.step₁ * x.1 i + v.offset.1 i)) fun i => gauss (v.dev.2 i) (r.step₂ * x.2 i + v.offset.2 i)
theorem response_eq : v.response r = r.table.bind (spread v r) := rfl
theorem rest_ge (w : v.Wide r) : (∀ i, √32 * 1183 ≤ √(v.dev.1 i ^ 2 - r.smooth₁)) ∧ ∀ i, 1183 ≤ √(v.dev.2 i ^ 2 - r.smooth₂) := by
  have e : (√32 * 1183 : ℝ) ^ 2 = 32 * 1183 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact ⟨fun i => Real.le_sqrt_of_sq_le (by linarith [(w.1 i).2]), fun i => Real.le_sqrt_of_sq_le (by linarith [(w.2 i).2])⟩
theorem twoSteps_eq (w : v.Wide r) (x : Pair) : (smoothed r v.offset x).bind (v.rest r) =
    indep₂ (fun i => conv (gauss √r.smooth₁ (r.step₁ * x.1 i + v.offset.1 i)) (gauss √(v.dev.1 i ^ 2 - r.smooth₁) 0))
      fun i => conv (gauss √r.smooth₂ (r.step₂ * x.2 i + v.offset.2 i)) (gauss √(v.dev.2 i ^ 2 - r.smooth₂) 0) := by
  have a (i) : √(v.dev.1 i ^ 2 - r.smooth₁) ≠ 0 := (lt_of_lt_of_le (by positivity) ((rest_ge w).1 i)).ne'
  have b (i) : √(v.dev.2 i ^ 2 - r.smooth₂) ≠ 0 := (lt_of_lt_of_le (by positivity) ((rest_ge w).2 i)).ne'
  simp only [← bind_gauss (a _), ← bind_gauss (b _)]
  refine ext_mean fun g => ?_
  rw [mean_indep₂, ← each_bind, ← each_bind, mean_bind, smoothed, mean_indep₂]
  simp only [Moves.rest, mean_indep₂, mean_bind]
  exact congrArg _ (funext fun z => mean_comm _ _ _)
/-- The noise in one draw, and in two steps through the smoothed value, in both orders. -/
theorem twoSteps (w : v.Wide r) (x : Pair) : RatioLe slight (spread v r x) ((smoothed r v.offset x).bind (v.rest r)) ∧
    RatioLe slight ((smoothed r v.offset x).bind (v.rest r)) (spread v r x) := by
  obtain ⟨a, b⟩ := rest_ge w
  obtain ⟨s1, s2⟩ := smooth_ge r
  have s32 : (75 : ℝ) ≤ √32 * 1183 := by nlinarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 32 by norm_num)]
  have one {s d m : ℝ} (hs : 75 ^ 2 ≤ s) (d0 : 0 ≤ d) (hm : 0 < m) (hd : s + m ≤ d ^ 2) (h : 75 ≤ √(d ^ 2 - s)) (u : ℝ) :=
    conv_ripple (a := √s) (Real.le_sqrt_of_sq_le hs) h (c := d) (lt_of_le_of_ne d0 (by rintro rfl; nlinarith))
      (by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring) u 0
  have c1 (i) := one s1 (w.1 i).1 (by norm_num) (w.1 i).2 (s32.trans (a i)) (r.step₁ * x.1 i + v.offset.1 i)
  have c2 (i) := one s2 (w.2 i).1 (by norm_num) (w.2 i).2 (le_trans (by norm_num) (b i)) (r.step₂ * x.2 i + v.offset.2 i)
  simp only [add_zero] at c1 c2
  have le : ripple ^ 1280 * ripple ^ 1536 ≤ slight := by rw [← pow_add]; exact ripple_pow_le (by norm_num)
  rw [twoSteps_eq w]
  exact ⟨(ratioLe_indep₂ (fun i => (c1 i).2) fun i => (c2 i).2).mono le, (ratioLe_indep₂ (fun i => (c1 i).1) fun i => (c2 i).1).mono le⟩
theorem rest_even (w : v.Wide r) {A : Mat} (g : Good A) (z : Pair) :
    RatioLe evenFactor ((v.rest r z).map (image A)) (unif _) ∧ RatioLe evenFactor (unif _) ((v.rest r z).map (image A)) :=
  g.smooths (fun i => √(v.dev.1 i ^ 2 - r.smooth₁), fun i => √(v.dev.2 i ^ 2 - r.smooth₂)) (fun i => z.1 i, fun i => z.2 i)
    (rest_ge w).1 (rest_ge w).2
/-- The image first, and then the noise on its coset in two steps. -/
def imageFirst (v : Moves) (r : Row) (A : Mat) (x : Pair) : PMF (Vec 6 Fq × Pair) :=
  (smoothed r v.offset x).bind fun z => (unif _).bind fun Ω => (given (v.rest r z) (image A · = Ω)).map (Ω, ·)
theorem spread_flat (w : v.Wide r) {A : Mat} (g : Good A) (x : Pair) :
    RatioLe (slight * evenFactor) ((spread v r x).map fun y => (image A y, y)) (imageFirst v r A x) := by
  refine ((twoSteps w x).1.map _).trans ?_
  rw [PMF.map_bind]
  exact .bind_right _ fun z _ => ratioLe_split (rest_even w g z).1
theorem flat_spread (w : v.Wide r) {A : Mat} (g : Good A) (x : Pair) :
    RatioLe (evenFactor * slight) (imageFirst v r A x) ((spread v r x).map fun y => (image A y, y)) := by
  refine RatioLe.trans ?_ ((twoSteps w x).2.map _)
  rw [PMF.map_bind]
  exact .bind_right _ fun z _ => ratioLe_split' (rest_even w g z).2

/-- **One Commit.** Let the sums of the noise modulo `q` have the distribution `d`, near that of one draw. A fresh mask, the two sums that show and the mask
itself are within `e_s` of uniform sums with the noise drawn on its coset. -/
theorem commit_ratio (w : v.Wide r) {A : Mat} (g : Good A) (x : Pair) {d : PMF (Vec 5 Fq × Vec 6 Fq)}
    (h : RatioLe slight d ((spread v r x).map fun y => (modq y.1, modq y.2))) :
    RatioLe (.ofReal smoothFactor) ((unif (Vec 5 Fq)).bind fun μ => d.map fun y => ((y.1 - μ, y.2 + A.app μ), μ))
      ((unif (Vec 5 Fq)).bind fun e => (imageFirst v r A x).map fun y => ((e, y.1 - A.app e), modq y.2.1 - e)) := by
  have e : ((unif (Vec 5 Fq)).bind fun μ => d.map fun y => ((y.1 - μ, y.2 + A.app μ), μ)) =
      (unif (Vec 5 Fq)).bind fun e => d.map fun y => ((e, A.app y.1 + y.2 - A.app e), y.1 - e) := ext_mean fun φ => by
    simp only [mean_bind, mean_map]
    rw [mean_comm, mean_comm (unif _)]
    refine congrArg _ (funext fun y => ?_)
    rw [← mean_unif_equiv (Equiv.subLeft y.1)]
    simp only [Equiv.subLeft_apply, sub_sub_cancel, app_sub]
    exact congrArg _ (funext fun e => by rw [show y.2 + (A.app y.1 - A.app e) = A.app y.1 + y.2 - A.app e by abel])
  rw [e]
  refine (RatioLe.bind_right _ fun e _ => (h.map _).trans (k' := slight * evenFactor) ?_).mono
    (le_trans (le_of_eq (by ring)) (factor_le' (n := 2) (by norm_num)))
  have := (spread_flat w g x).map fun y => ((e, y.1 - A.app e), modq y.2.1 - e)
  rw [PMF.map_comp] at this ⊢
  exact this
/-- A deviation that reaches `75² · 256` over at most 256 members is at least 75. -/
theorem dev_ge {σ V : ℝ} {h : ℕ} (h0 : 0 ≤ σ) (hh : h ≤ 256) (hV : 1200 ^ 2 ≤ V) (l : V ≤ h * σ ^ 2) : 75 ≤ σ := by
  have : (h : ℝ) ≤ 256 := by exact_mod_cast hh
  nlinarith [sq_nonneg σ, mul_le_mul_of_nonneg_right this (sq_nonneg σ)]
/-- **One Commit, from the members' draws,** for rings `2^n₁` and `2^n₂` and scales `k₁` and `k₂` that give the steps of the row. The sets `H₁ i` and `H₂ i` hold the
honest members of the panels. -/
theorem members_ratio {N n₁ n₂ k₁ k₂ : ℕ} (hN : N ≤ 256) {σ : ℝ × ℝ} (h1 : 75 ≤ σ.1) (h2 : 75 ≤ σ.2) (s1 : r.step₁ = k₁ * q / 2 ^ n₁)
    (s2 : r.step₂ = k₂ * q / 2 ^ n₂) {H₁ : Fin (5 * 256) → Finset (Fin N)} {H₂ : Fin (6 * 256) → Finset (Fin N)}
    (unit₁ base₁ : Fin N → Vec 5 (ZMod (2 ^ n₁))) (unit₂ base₂ : Fin N → Vec 6 (ZMod (2 ^ n₂))) (move₁ : Fin N → Vec 5 ℝ) (move₂ : Fin N → Vec 6 ℝ)
    (n1 : ∀ i, (H₁ i).Nonempty) (n2 : ∀ i, (H₂ i).Nonempty) (u1 : ∀ i, ∑ j ∈ H₁ i, unit₁ j i = 1) (u2 : ∀ i, ∑ j ∈ H₂ i, unit₂ j i = 1)
    (ho : v.offset = (fun i => q * (∑ j ∈ H₁ i, base₁ j i).val / 2 ^ n₁ + ∑ j ∈ H₁ i, move₁ j i,
      fun i => q * (∑ j ∈ H₂ i, base₂ j i).val / 2 ^ n₂ + ∑ j ∈ H₂ i, move₂ j i))
    (hd : v.dev = (fun i => √(#(H₁ i)) * σ.1, fun i => √(#(H₂ i)) * σ.2)) (w : v.Wide r) {A : Mat} (g : Good A) (x : Pair) :
    RatioLe (.ofReal smoothFactor) ((unif (Vec 5 Fq)).bind fun μ => (each N fun j => indep₂
        (fun i => if j ∈ H₁ i then gauss σ.1 (q * (unit₁ j i * k₁ * x.1 i + base₁ j i).val / 2 ^ n₁ + move₁ j i) else pure 0)
        fun i => if j ∈ H₂ i then gauss σ.2 (q * (unit₂ j i * k₂ * x.2 i + base₂ j i).val / 2 ^ n₂ + move₂ j i) else pure 0).map
          fun y => ((modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + A.app μ), μ))
      ((unif (Vec 5 Fq)).bind fun e => (imageFirst v r A x).map fun y => ((e, y.1 - A.app e), modq y.2.1 - e)) := by
  have := commit_ratio w g x (by
    rw [spread, ho, hd, s1, s2]
    exact sum_panels h1 h2 hN n1 n2 _ _ _ _ (fun i => centres_sum n₁ k₁ _ (unit₁ · i) (base₁ · i) (move₁ · i) (u1 i) (x.1 i))
      fun i => centres_sum n₂ k₂ _ (unit₂ · i) (base₂ · i) (move₂ · i) (u2 i) (x.2 i))
  simpa only [PMF.map_comp, comp_def] using this

end MoulinTables.Flat
