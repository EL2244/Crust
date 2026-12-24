import QuantumEngine.LayerInstance
/-! collision_bound and game_gap_bound, for a uniform function H : X → Y and cut : Y → Dg. -/
open Finset QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
variable {W X Y Dg : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Dg]

/-- Keeping a part of the value has p = 1/|Dg|. -/
theorem uniform_cut {R : Type} [Fintype R] [DecidableEq (Dg × R)] [Nonempty (Dg × R)] :
    Flat (Prod.fst : Dg × R → Dg) (1 / Fintype.card Dg) := flat_fst
/-- Queries that let the answer act on W through a group law (XOR into a register, controlled or not) have Grp. -/
theorem uniform_standard [AddGroup Y] {𝒮 : Stage W X Y} (σ : ℕ → Y → W → W) (e : ∀ t y, 𝒮.n t y = pm (σ t y))
    (k : ∀ t y w, 𝒮.ad t (σ t y w) = 𝒮.ad t w) (a : ∀ t y y' w, σ t y (σ t y' w) = σ t (y + y') w) : 𝒮.Grp :=
  grp_of_add σ e k a
/-- Non-vacuity: any superposition of inputs, one standard query, the digest is the cut of the answer. -/
theorem uniform_instance [AddGroup Y] (cut : Y → Dg) (i : X × Y → ℂ) (hi : ∀ w, i w ≠ 0 → w.2 = 0) :
    (ask X Y).Grp ∧ Pre cut ((ask X Y).out i) (fun w (_ : Fin 1) => cut w.2) fun w _ => w.1 := ask_works cut i hi

section single
variable {cut : Y → Dg} {p : ℝ} (f : Flat cut p) {𝒮 𝒯 : Stage W X Y} {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1)
include f hi
/-- The collision bound, for every p. -/
theorem collision_bound (g : 𝒮.Grp) (x x' : W → X) : colPr (𝒮.out i) cut x x' ≤ 4 / 3 * (𝒮.q + 2) ^ 3 * p :=
  (Stage.col_le g.bal hi f x x').trans ((col_arith (by norm_num) (Nat.cast_nonneg _) f.p0).trans_eq (by norm_num))
/-- The same for any unitary controlled by the value. -/
theorem collision_bound_any (x x' : W → X) : colPr (𝒮.out i) cut x x' ≤ 22 / 9 * (𝒮.q + 2) ^ 3 * p :=
  (Stage.col_le 𝒮.bal hi f x x').trans ((col_arith (by norm_num) (Nat.cast_nonneg _) f.p0).trans_eq (by norm_num))
variable {k : ℕ} (k0 : 0 < k) (small : k * p ≤ 1 / 2 ^ 16) {dg : W → Fin k → Dg} {tup : W → Fin k → X}
  (pre : Pre cut (𝒮.out i) dg tup) (acc : W → Prop)
include k0 small pre
/-- The bound on the gap between the two games.  The digests are measured in both games, the k registers in one. -/
theorem game_gap_bound (g : 𝒮.Grp) (g' : 𝒯.Grp) {β u : ℝ} (hβ : β = √((4 * 𝒮.q ^ 3 / 3 + 2 * k) * p))
    (hu : u = 1.75 * (𝒯.q + 1) * √(k * p)) :
    |accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)| ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 ∧
    β ^ 2 + 6 * β * u + 3 * u ^ 2 ≤ (2 * 𝒮.q ^ 3 + 68 * k * (𝒯.q + 1) ^ 2) * p := by
  have r := r_arith (c := 2 * 1 ^ 2 + 1) (ρ := 1.75) (e := 2) (mul_nonneg (Nat.cast_nonneg k) f.p0) small
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu' : u = (𝒯.q + 1) * (1.75 * √(k * p)) := by rw [hu]; ring
  exact ⟨clp_le acc pre f g.bal g'.bal hi (p_small k0 f.p0 small) (by positivity) r.1 r.2 (by rw [hβ]; congr 1; ring) hu',
    (sum_arith (m := 68) (by positivity) (Nat.cast_nonneg k) f.p0 (Nat.cast_nonneg _) (by norm_num) hβ hu').trans_eq
      (by ring)⟩
/-- The same for any unitaries controlled by the value. -/
theorem game_gap_bound_any : |accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒮.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)|
    ≤ (11 / 3 * 𝒮.q ^ 3 + 120 * k * (𝒯.q + 1) ^ 2) * p := by
  have r := r_arith (c := 2 * (3 / 2) ^ 2 + 1) (ρ := 2.36) (e := 3) (mul_nonneg (Nat.cast_nonneg k) f.p0) small
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (clp_le acc pre f 𝒮.bal 𝒯.bal hi (p_small k0 f.p0 small) (by positivity) r.1 r.2 rfl rfl).trans
    ((sum_arith (m := 120) (by positivity) (Nat.cast_nonneg k) f.p0 (Nat.cast_nonneg _) (by norm_num) rfl rfl).trans_eq
      (by ring))
end single

/-- Non-vacuity for layers: q standard queries at distinct addresses. -/
theorem uniform_layer {Z : Type} [Fintype Z] [AddGroup Y] (q : ℕ) (a : ℕ → Z → X)
    (h : ∀ z, ∀ j < q, ∀ j' < q, a j z = a j' z → j = j') : (par (Y := Y) q a).Lay ∧ (par (Y := Y) q a).Grp := par_works q a h
section layers
variable {cut : Y → Dg} {p : ℝ} (f : Flat cut p) {𝒟 𝒯 : Deep W X Y} {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) {w : ℕ}
  (hw : ∀ j < 𝒟.q, 𝒟.wd j ≤ w) {a : ℝ}
include f hi hw
/-- collision_bound for layers of width at most w, depth D = 𝒟.q and t = 𝒟.tot 𝒟.q queries; no query is added. -/
theorem collision_bound_layers (g : ∀ t, (𝒟.lay t).Grp)
    (ha : a = min √(3 * 𝒟.σ ^ 2 * (𝒟.tot 𝒟.q + w) * p) √(4 / 3 * w ^ 2 * (𝒟.q + 2) ^ 3 * p)) (x x' : W → X) :
    colPr (𝒟.out i) cut x x' ≤ (a + 4 * √(p / 2)) ^ 2 ∧
    colPr (𝒟.out i) cut x x' ≤ 3 * (𝒟.σ + √2) ^ 2 * (𝒟.tot 𝒟.q + w + 2) * p :=
  ⟨Deep.col_le (fun t => (g t).bal) hi f (ha ▸ le_min ((𝒟.a_one (by norm_num) f.p0 hw).trans_eq (by norm_num))
      ((𝒟.a_two (by norm_num) f.p0 hw).trans_eq (by norm_num))) x x',
    (Deep.col_le (fun t => (g t).bal) hi f ((𝒟.a_one (by norm_num) f.p0 hw).trans_eq (by norm_num)) x x').trans
      (two_more (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity) f.p0)⟩
variable {k : ℕ} (k0 : 0 < k) (p1 : p ≤ 1 / 6) (small : ∀ t < 𝒯.q, 𝒯.wd t * (k * p) ≤ 1 / 2 ^ 16)
  {dg : W → Fin k → Dg} {tup : W → Fin k → X} (pre : Pre cut (𝒟.out i) dg tup) (acc : W → Prop) {β u : ℝ}
  (hβ : β = √(a ^ 2 + 2 * k * p))
include k0 p1 small pre hβ
/-- game_gap_bound for layers. -/
theorem game_gap_bound_layers (g : ∀ t, (𝒟.lay t).Grp) (g' : ∀ t, (𝒯.lay t).Grp)
    (ha : a = min √(3 * 𝒟.σ ^ 2 * (𝒟.tot 𝒟.q + w) * p) √(4 / 3 * w ^ 2 * (𝒟.q + 2) ^ 3 * p))
    (hu : u = 3.03 * (𝒯.σ + 1) * √(k * p)) :
    |accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)|
      ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 :=
  Deep.clp_le (fun t => (g t).bal) hi f (ha ▸ le_min ((𝒟.a_one (by norm_num) f.p0 hw).trans_eq (by norm_num))
    ((𝒟.a_two (by norm_num) f.p0 hw).trans_eq (by norm_num))) (fun t => (g' t).bal) acc pre k0 p1 small (by norm_num)
    (by norm_num) hβ hu
/-- The same for any unitaries controlled by the values. -/
theorem game_gap_layers_any (ha : a = √(5.5 * 𝒟.σ ^ 2 * (𝒟.tot 𝒟.q + w) * p)) (hu : u = 4.09 * (𝒯.σ + 1) * √(k * p)) :
    |accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)|
      ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 :=
  Deep.clp_le (fun t => (𝒟.lay t).bal) hi f ((𝒟.a_one (by norm_num) f.p0 hw).trans_eq (by rw [ha]; norm_num))
    (fun t => (𝒯.lay t).bal) acc pre k0 p1 small (by norm_num) (by norm_num) hβ hu
end layers

end EngineResults
