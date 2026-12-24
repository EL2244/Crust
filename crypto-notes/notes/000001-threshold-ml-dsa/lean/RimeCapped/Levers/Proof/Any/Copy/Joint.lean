import RimeCapped.Levers.Proof.Any.Copy.Laws
/-! # Any T of N: opening a slot, closing it and a summed response, in both parts -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix Common Levers.Row
open scoped ENNReal MatrixOrder
variable {G : Sharing} {κ : Choice} {g : Ledger G} {c : Challenge} {h : ℕ}

/-- The pool at the ledger g, from a standard normal vector. -/
def poolOf (x : Centre) (g : Ledger G) (ξ : Centre) : Centre := (noised (pool (part1 G.ρ) g) x.1 ξ.1, noised (pool (part2 G.ρ) g) x.2 ξ.2)
/-- Both precisions of the pool are positive semidefinite. -/
abbrev Solid (g : Ledger G) : Prop := (pool (part1 G.ρ) g).PosSemidef ∧ (pool (part2 G.ρ) g).PosSemidef
/-- The diagonal of h Σ(I) - e diag(V₁°, V_B). -/
def widened (h : ℕ) (e : ℝ) (I : G.ρ.Places) : Centre := (fun i => h * G.ρ.var1 i - e * G.ρ.V0, fun p => h * var I p - e * G.ρ.VB)
theorem measurable_poolOf (x : Centre) (g : Ledger G) : Measurable (poolOf x g) :=
  ((measurable_noised _ _).comp measurable_fst).prodMk ((measurable_noised _ _).comp measurable_snd)
theorem poolOf_empty (F : Levers.Fit G.ρ κ) (x ξ : Centre) : poolOf x ((0, []) : Ledger G) ξ = noisy (pooled G) x ξ := by
  rw [poolOf, pool, pool, Part.shared_empty, Part.shared_empty, noised_smul_one (mul_nonneg (Nat.cast_nonneg _) F.part1.pool),
    noised_smul_one (mul_nonneg (Nat.cast_nonneg _) F.part2.pool)]
  rfl
theorem measurable_parted {n : ℕ} (X : Part G.ρ n) (S : Square n) (x : Vec n ℝ) :
    Measurable (uncurry fun ξ ω => (noised S x ξ - X.cut S (noised S x ξ) ω, X.cut S (noised S x ξ) ω)) :=
  have m := (measurable_noised S x).comp (measurable_fst (β := Vec n ℝ))
  (m.sub (measurable_cut X S m measurable_snd)).prodMk (measurable_cut X S m measurable_snd)

theorem open_joint (F : Levers.Fit G.ρ κ) (h : Solid (g.1 + 1, g.2)) (x : Centre) {H : Centre × Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ, ∫⁻ ω, H (poolOf x g ξ - cutOf g (poolOf x g ξ) ω, cutOf g (poolOf x g ξ) ω) ∂standard ∂standard =
      ∫⁻ ξ, ∫⁻ ω, H (poolOf x (g.1 + 1, g.2) ξ, slotOf G.ρ x ω) ∂standard ∂standard := by
  simp only [Solid, pool, Part.shared_opened] at h
  have := lift_plain (μ := normal 5 1) (ν := normal 6 1) (G := fun v => H ((v.1.1, v.2.1), v.1.2, v.2.2))
    (measurable_parted (part1 G.ρ) _ x.1) (measurable_paired _ _ x.1) (measurable_parted (part2 G.ρ) _ x.2) (measurable_paired _ _ x.2)
    (fun H hH => Part.cut_law F.part1 h.1 x.1 hH) (fun H hH => Part.cut_law F.part2 h.2 x.2 hH)
    (hH.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  simp only [poolOf, pool, cutOf, slotOf, Prod.mk_sub_mk, Part.shared_opened]
  exact this
theorem close_joint (F : Levers.Fit G.ρ κ) (h : Solid g) (hg : 1 ≤ g.1) (x : Centre) {H : Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ, ∫⁻ ω, H (poolOf x g ξ + slotOf G.ρ x ω) ∂standard ∂standard = ∫⁻ ξ, H (poolOf x (g.1 - 1, g.2) ξ) ∂standard := by
  simp only [poolOf, slotOf, pool, Part.shared_closed _ _ _ hg]
  exact add_joint h.1 (PosSemidef.one.smul F.part1.p_nonneg) h.2 (PosSemidef.one.smul F.part2.p_nonneg) x hH

theorem release_slot (F : Levers.Fit G.ρ κ) (hc : Peak G.ρ.P c) (h1 : 1 ≤ h) (I : G.ρ.Places) (x φ shift : Centre) (z : Pair)
    {H : Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ∫⁻ ω', .ofReal (bell (widened h G.ρ.η I) (cast z - (centreOf G.ρ c φ (slotOf G.ρ x ω) ω' + shift))) *
      H (slotOf G.ρ x ω - takenOf h I c φ shift z) ∂standard ∂standard =
    .ofReal (bell (widened h 0 I) (cast z - (turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ + shift))) *
      ∫⁻ ω, H (noised ((part1 G.ρ).p • 1 - ((part1 G.ρ).summed h).charge I c) x.1 ω.1,
        noised ((part2 G.ρ).p • 1 - ((part2 G.ρ).summed h).charge I c) x.2 ω.2) ∂standard := by
  have seen {n : ℕ} (X : Part G.ρ n) (x φ u w : Vec n ℝ) (z : Vec n ℤ) : Measurable (uncurry fun ω ω' : Vec n ℝ =>
      ENNReal.ofReal (∏ i, dens (w i) (z i - (X.centre c φ (noised (X.p • 1) x ω) ω' + u) i))) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => (measurable_dens _).comp (((measurable_pi_apply i).comp
      ((X.measurable_centre c φ ((measurable_noised _ x).comp measurable_fst) measurable_snd).add_const u)).const_sub _))
  have := lift_one (seen (part1 G.ρ) x.1 φ.1 shift.1 (fun i => h * (part1 G.ρ).var I i - (part1 G.ρ).D) z.1)
    ((part1 G.ρ).measurable_rest x.1 _) (measurable_noised _ x.1)
    (seen (part2 G.ρ) x.2 φ.2 shift.2 (fun i => h * (part2 G.ρ).var I i - (part2 G.ρ).D) z.2) ((part2 G.ρ).measurable_rest x.2 _)
    (measurable_noised _ x.2) (fun _ => Part.summed_law F.part1 hc h1 I x.1 φ.1 shift.1 z.1)
    (fun _ => Part.summed_law F.part2 hc h1 I x.2 φ.2 shift.2 z.2) hH
  have e0 : widened h 0 I = (fun i => h * (part1 G.ρ).var I i, fun i => h * (part2 G.ρ).var I i) := by simp [widened, part1, part2]
  have e2 : turn 1 1 c φ = (scale c φ.1, scale c φ.2) := by simp [turn]
  simp only [e0, e2, ofReal_bell]
  exact this
theorem release_joint (F : Levers.Fit G.ρ κ) (hs : Solid g) (hg : 1 ≤ g.1) (hc : Peak G.ρ.P c) (h1 : 1 ≤ h) (I : G.ρ.Places)
    (x φ shift : Centre) (z : Pair) {H : Centre → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ξ, ∫⁻ ω, ∫⁻ ω', .ofReal (bell (widened h G.ρ.η I) (cast z - (centreOf G.ρ c φ (slotOf G.ρ x ω) ω' + shift))) *
      H (poolOf x g ξ + slotOf G.ρ x ω - takenOf h I c φ shift z) ∂standard ∂standard ∂standard =
    .ofReal (bell (widened h 0 I) (cast z - (turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ + shift))) *
      ∫⁻ ξ, H (poolOf x (g.1 - 1, (h, I, c) :: g.2) ξ) ∂standard := by
  simp only [add_sub_assoc (poolOf x g _)]
  rw [lintegral_congr fun ξ => release_slot F hc h1 I x φ shift z (H := fun W => H (poolOf x g ξ + W))
    (hH.comp (measurable_const_add _)), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  simp only [poolOf, pool, Part.shared_answered _ _ _ _ hg]
  exact add_joint hs.1 ((F.part1.summed h1).rest_psd hc I) hs.2 ((F.part2.summed h1).rest_psd hc I) x hH
end RimeCapped.Levers.Any
