import Glaze.Falls.Proof.Samples

/-! # A play that meets the count on samples, and controls

One place modulo the prime `p` of 44 bits, with `ce` the prime of 132 bits, is enough. The direction is uniform modulo `p`. -/

noncomputable section

namespace Glaze.Falls.Witness

open Finset Samples
open scoped ENNReal

/-- The prime of 44 bits. -/
abbrev P : ℕ := 240 * 2 ^ 13 * 8380417 + 1
/-- The prime of 132 bits. -/
abbrev Ce : ℕ := 2 ^ 132 - 10239

/-- A uniform direction, with the secret that `os` picks for it. -/
def draw (os : ZMod P → ℤ) : PMF (ZMod P × (Unit → ℤ)) := (PMF.uniformOfFintype (ZMod P)).map fun d => (d, fun _ => os d)

theorem draw_mass (os : ZMod P → ℤ) (d : ZMod P) : (draw os).map Prod.fst d ≤ (P : ℝ≥0∞)⁻¹ := by
  rw [draw, PMF.map_comp, show (Prod.fst ∘ fun d : ZMod P => (d, fun _ : Unit => os d)) = id from rfl, PMF.map_id,
    PMF.uniformOfFintype_apply, ZMod.card]

theorem draw_all (os : ZMod P → ℤ) (E : Set (ZMod P × (Unit → ℤ))) (h : ∀ d, (d, fun _ => os d) ∈ E) :
    (draw os).toOuterMeasure E = 1 := by
  rw [draw, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_one_iff]
  exact fun d _ => h d

theorem rounds (d : ZMod P) (a b : ℤ) (h : a * b = -(Ce * d.val)) : Rounds P Ce 0 (fun _ : Unit => a) (fun _ => b) d :=
  ⟨0, by norm_num, by norm_num, by simp [h]⟩

theorem inv_lt : (P : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast (by norm_num : 1 < P))

/-- The bound is met. The sample is 0 and the vector is `-ce`, so the secret `os` rounds to `os`. The sampler has 311 values, each
direction has mass `1/p`, and a simulator that shows the direction as its secret passes with chance `311/p`. -/
theorem count_met :
    let sampler : Finset (Unit → ℤ) := (range 311).image fun (x : ℕ) _ => (x : ℤ)
    sampler.card = 311 ∧ (∀ d, (draw fun d => d.val).map Prod.fst d ≤ (P : ℝ≥0∞)⁻¹) ∧
    (draw fun d => d.val).toOuterMeasure {z | z.2 ∈ sampler ∧ Rounds P Ce 0 (fun _ => -Ce) z.2 z.1} = 311 * (P : ℝ≥0∞)⁻¹ := by
  classical
  intro sampler
  refine ⟨(card_image_of_injective _ fun x y h => Nat.cast_injective (congrFun h ())).trans (card_range _), draw_mass _, ?_⟩
  rw [draw, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply, ZMod.card, div_eq_mul_inv]
  refine congrArg (· * (P : ℝ≥0∞)⁻¹) ((congrArg Nat.cast (Eq.trans ?_ (Fintype.card_fin 311))).trans Nat.cast_ofNat)
  refine Fintype.card_congr ⟨fun d => ⟨d.1.val, ?_⟩, fun x => ⟨(x.val : ZMod P), ?_, rounds _ (-Ce) (x.val : ZMod P).val (by ring)⟩, fun d => ?_, fun x => ?_⟩
  · obtain ⟨x, hx, e⟩ := mem_image.1 d.2.1
    have : x = d.1.val := Nat.cast_injective (congrFun e ())
    exact this ▸ mem_range.1 hx
  · exact mem_image.2 ⟨x, mem_range.2 x.2, funext fun _ => congrArg Nat.cast (ZMod.val_cast_of_lt (n := P) (x.2.trans (by norm_num))).symm⟩
  · exact Subtype.ext (ZMod.natCast_zmod_val d.1)
  · exact Fin.ext (ZMod.val_cast_of_lt (n := P) (x.2.trans (by norm_num)))

/-- Control: with no test that the secret lies in the set of the sampler, this simulator always passes. -/
theorem sampler_needed : (draw fun d => d.val).toOuterMeasure {z | Rounds P Ce 0 (fun _ => -Ce) z.2 z.1} = 1 :=
  draw_all _ _ fun d => rounds d (-Ce) d.val (by ring)

/-- Control: if the shown value does not fix the direction, a sampler of one value passes always, over the bound `1/p`. -/
theorem values_needed : (∀ d, (draw fun _ => 0).map Prod.fst d ≤ (P : ℝ≥0∞)⁻¹) ∧
    1 * (P : ℝ≥0∞)⁻¹ < (draw fun _ => 0).toOuterMeasure {z | z.2 ∈ ({0} : Finset (Unit → ℤ)) ∧ Rounds P Ce 0 (fun _ => -Ce) z.2 0} := by
  refine ⟨draw_mass _, ?_⟩
  rw [draw_all, one_mul]
  exacts [inv_lt, fun d => And.intro (mem_singleton_self _) (rounds 0 (-Ce) 0 (by simp))]

/-- Control: if the vector may be written after the direction is drawn, a sampler of one value passes always, over the bound `1/p`. -/
theorem vectors_needed : (∀ d, (draw fun _ => 1).map Prod.fst d ≤ (P : ℝ≥0∞)⁻¹) ∧
    1 * (P : ℝ≥0∞)⁻¹ < (draw fun _ => 1).toOuterMeasure
      {z | z.2 ∈ ({1} : Finset (Unit → ℤ)) ∧ Rounds P Ce 0 (fun _ => -(Ce * z.1.val)) z.2 z.1} := by
  refine ⟨draw_mass _, ?_⟩
  rw [draw_all, one_mul]
  exacts [inv_lt, fun d => And.intro (mem_singleton_self _) (rounds d (-(Ce * d.val)) 1 (by ring))]

/-- Control: the mass of bad states counts. In a state where the direction is fixed a sampler of one value passes always. -/
theorem bad_counts : (PMF.pure ((0 : ZMod P), fun _ : Unit => (0 : ℤ))).toOuterMeasure
    {z | z.2 ∈ ({0} : Finset (Unit → ℤ)) ∧ Rounds P Ce 0 (fun _ => -Ce) z.2 z.1} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff, PMF.support_pure, Set.singleton_subset_iff]
  exact And.intro (mem_singleton_self _) (rounds 0 (-Ce) 0 (by simp))

/-- An honest sample, with a noise in `[-ce/2, ce/2)`, rounds to its value. -/
theorem honest_rounds {Entry : Type} [Fintype Entry] (p ce : ℕ) (va os : Entry → ℤ) (w : ZMod p) (er : ℤ)
    (h : -(ce : ℤ) ≤ 2 * er ∧ 2 * er < ce) : Rounds p ce (∑ e, va e * os e + ce * w.val + er) va os w :=
  ⟨er, h.1, h.2, by rw [add_assoc, add_sub_cancel_left]⟩

end Glaze.Falls.Witness

end
