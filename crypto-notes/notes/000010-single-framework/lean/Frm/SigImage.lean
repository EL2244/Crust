import Frm.SigFit
namespace Frm.Sig
open Skel Skel.Dist Classical Lean.Grind
variable {K X Y In HX HY : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

theorem fit_image (hn : S.uX.Nodup) (hu : ∀ x, x ∈ S.uX) {im : List Y} (hi : im.Nodup) (hm : ∀ r, r ∈ im ↔ ∃ d, S.φ d = r)
    (he : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m') : S.Fit (im.length : Rat)⁻¹ where
  ne h := by have := hu 0; rw [h] at this; cases this
  shift := shift_all (K := K) hn hu
  spread r := by
    have nn : (0 : Rat) ≤ (im.length : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
    let p : Y → Rat := fun r => (unif S.uX).E fun d => if S.φ d = r then 1 else 0
    have same : ∀ d, p (S.φ d) = p 0 := fun d => by
      show (unif S.uX).E _ = _
      rw [← shift_all (K := K) hn hu d fun z => if S.φ z = S.φ d then (1 : Rat) else 0]
      refine E_congr _ fun z => ?_
      have : S.φ (z + d) = S.φ d ↔ S.φ z = 0 := by
        rw [phi_add, Mod.add_comm (K := K)]
        exact ⟨fun h => cancel (K := K) (a := S.φ d) (by rw [h, Mod.add_comm (K := K), Mod.zero_add (K := K)]),
          fun h => by rw [h, Mod.add_comm (K := K), Mod.zero_add (K := K)]⟩
      simp only [this]
    have tot : (im.length : Rat) * p 0 ≤ 1 := by
      rw [← lsum_const, ← lsum_congr (f := p) fun r hr => by obtain ⟨d, rfl⟩ := (hm r).1 hr; exact same d, ← E_lsum]
      exact E_le_const _ (by decide) fun d _ => le_of_eq' (lsum_ite_eq hi ((hm _).2 ⟨d, rfl⟩) fun _ => 1)
    have e : (unif S.uX).Pr (fun d => decide (S.φ d = r)) = p r := E_congr _ fun d => by by_cases c : S.φ d = r <;> simp [ind, c]
    rw [e]
    by_cases c : ∃ d, S.φ d = r
    · obtain ⟨d, rfl⟩ := c
      have pos : (im.length : Rat) ≠ 0 := by
        have := List.length_pos_of_mem ((hm _).2 ⟨d, rfl⟩)
        exact_mod_cast Nat.ne_of_gt this
      have := Rat.mul_le_mul_of_nonneg_left tot nn
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel _ pos, Rat.one_mul, Rat.mul_one, ← same d] at this
    · exact E_le_const _ nn fun d _ => by rw [if_neg fun v => c ⟨d, v⟩]; exact nn
  inj := he
end Frm.Sig
