import RangeKeys.Statement.DrawBack
import RangeKeys.Proof.Sampler
/-! # The uniform draw on a preimage is the draw back -/
noncomputable section
namespace RangeKeys.Sampler
open Common ShortLived Classical
open scoped ENNReal

theorem unif_subtype {β : Type} [Fintype β] [Nonempty β] (p p' : β → Prop) (e : ∀ b, p' b ↔ p b) {_ : Fintype {b // p' b}}
    {_ : Nonempty {b // p' b}} : (unif {b // p' b}).map Subtype.val = given (unif β) p := by
  obtain rfl : p' = p := funext fun b => propext (e b)
  have n0 : (Fintype.card {b // p' b} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have c0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have m : (unif β).toOuterMeasure {x | p' x} = Fintype.card {b // p' b} / Fintype.card β := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]; congr!
  have m0 : (unif β).toOuterMeasure {x | p' x} ≠ 0 := by
    rw [m]; exact (ENNReal.div_pos n0 (ENNReal.natCast_ne_top _)).ne'
  ext x
  rw [given_apply m0, PMF.map_apply, m]
  by_cases h : p' x
  · rw [tsum_eq_single ⟨x, h⟩ fun b ne => if_neg fun z => ne (Subtype.ext z.symm)]
    simp only [h, if_true, PMF.uniformOfFintype_apply]
    rw [ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl c0), div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel c0 (ENNReal.natCast_ne_top _), one_mul]
  · simp only [h, if_false, zero_mul, ENNReal.tsum_eq_zero]
    exact fun b => if_neg fun z : x = b.1 => h (z ▸ b.2)
theorem backs (G : Setting) (r : Row) (n : ℕ) (e : Label G) (x : Pair) (hx : ∃ b, (dealing G r n).shape e.2.2 b = x) :
    Backs G r n e x := by
  show (unif (Full.Giving (dealing G r n) e.2.2 x)).map Subtype.val = _
  refine (unif_subtype (β := Blocks) ((dealing G r n).shape e.2.2 · = x) _
    fun b => or_iff_left fun no : ∀ b', (dealing G r n).shape e.2.2 b' ≠ x => hx.elim no).trans ?_
  simp only [dealing] at hx ⊢
  split
  · rename_i h; simp only [h, if_true] at hx; exact (back_eq _ _ x hx).symm
  · rename_i h; simp only [h, if_false] at hx; exact (back_eq _ _ x hx).symm
theorem in_range {G : Setting} {X : Full.Dealing G} (h : X.Fit) {a : Lot G} {x : Pair} (hx : x ∈ (lotLaw a).support) :
    ∃ b, X.shape a b = x := by
  rw [← h a, PMF.support_map] at hx
  obtain ⟨b, -, e⟩ := hx
  exact ⟨b, e⟩
theorem forward (G : Setting) (X : Full.Dealing G) (h : X.Fit) (a : Lot G) :
    (lotLaw a).bind (fun x => (unif (Full.Giving X a x)).map fun b => (x, b.1)) = (unif X.Bits).map fun b => (X.shape a b, b) := by
  have d := disint (unif X.Bits) (X.shape a)
  rw [h a] at d
  have e : (lotLaw a).bind (fun x => (unif (Full.Giving X a x)).map fun b => (x, b.1)) =
      (lotLaw a).bind (fun x => (given (unif X.Bits) (X.shape a · = x)).map fun b => (X.shape a b, b)) := by
    refine ext_mean fun φ => ?_
    rw [mean_bind, mean_bind]
    refine mean_congr _ fun x hx => ?_
    have hx' := in_range h hx
    have u : (unif (Full.Giving X a x)).map Subtype.val = given (unif X.Bits) (X.shape a · = x) :=
      unif_subtype (β := X.Bits) (X.shape a · = x) _ fun b => or_iff_left fun no : ∀ b', X.shape a b' ≠ x => hx'.elim no
    rw [← u, mean_map, mean_map, mean_map]
    refine mean_congr _ fun b _ => ?_
    have : X.shape a b.1 = x := b.2.resolve_right fun no => hx'.elim no
    simp only [this]
  rw [e, ← PMF.map_bind, d]
theorem gives : Gives :=
  ⟨backs, fun G r hr n e x hx => backs G r n e x (in_range (fits G r hr n) hx), fun G X h e => forward G X h e.2.2⟩
end RangeKeys.Sampler
