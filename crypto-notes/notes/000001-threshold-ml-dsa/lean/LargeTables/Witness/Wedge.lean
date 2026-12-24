import LargeTables.Proof.Supply.WedgeSound

/-! # The premises of the wedge can be met among 100 holders -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical

/-- Among 100 holders with f = 33 and 17 slots, one deal holds 49 = M - f' - 2 words, for any aim of the second step: the code is that of SecondStep. -/
theorem wedge_ok {W : Type} [AddCommGroup W] (k : Ring (Fin 100) (Fin 17)) (h : k.Shape) (used : h.used = univ)
    (aim : (Fin 17 → k.P) × (Fin 100 → W) →+ Fin 17 → k.P) (idem : ∀ m z, aim (aim (m, z), z) = aim (m, z)) :
    ∃ (w : Wedge k W Unit) (code : AddSubgroup (Fin 100 → k.P × W)), w.Ok 33 code 0 ∧ #w.words = 49 ∧ w.used = univ ∧
      ∀ y, y ∈ code ↔ k.Fits univ 49 (y · |>.1) ∧ h.values univ (y · |>.1) = aim (h.values univ (y · |>.1), (y · |>.2)) := by
  have deg : h.deg 33 = 49 := by rw [Ring.Shape.deg, used]; rfl
  have add (a b : Fin 100 → k.P × W) : h.values univ ((a + b) · |>.1) = h.values univ (a · |>.1) + h.values univ (b · |>.1) := h.values_add ..
  have zero : h.values univ (fun _ => (0 : k.P)) = 0 := funext fun s => by simp [Ring.Shape.values, Ring.extend_zero]
  let code : AddSubgroup (Fin 100 → k.P × W) :=
    { carrier := {y | k.Fits univ 49 (y · |>.1) ∧ h.values univ (y · |>.1) = aim (h.values univ (y · |>.1), (y · |>.2))}
      zero_mem' := ⟨(Ring.Has.zero _ _ _).fits, zero.trans ((map_zero aim).symm.trans (congrArg (fun x => aim (x, _)) zero.symm))⟩
      add_mem' := fun {a b} ha hb => ⟨((ha.1.has (by simp)).add (hb.1.has (by simp))).fits, by
        rw [add]; exact (congrArg₂ (· + ·) ha.2 hb.2).trans (map_add aim _ _).symm⟩
      neg_mem' := fun {a} ha => ⟨(ha.1.has (by simp)).neg.fits, by
        have e : h.values univ ((-a) · |>.1) = -h.values univ (a · |>.1) := eq_neg_of_add_eq_zero_left (by rw [← add, neg_add_cancel]; exact zero)
        rw [e]; exact (congrArg Neg.neg ha.2).trans (map_neg aim _).symm⟩ }
  obtain ⟨meet, meets, keeps⟩ := Proof.secondStep _ _ W k 33 h (univ.filter (·.val < 33)) aim code (used ▸ univ_nonempty) (by decide)
    (by rw [deg]; simp) (fun _ s hs => absurd (used ▸ mem_univ s) hs) idem fun y => by rw [deg]; rfl
  refine ⟨⟨0, univ.filter fun j => 1 ≤ j.val ∧ j.val ≤ 50, univ.filter (50 < ·.val), univ, univ.filter (·.val < 33), meet⟩, code,
    ⟨univ_nonempty, by dsimp only; decide, by simp, by dsimp only; decide, fun c hc => ?_, meets, fun y hy => hy.1, fun s v _ j hj => (keeps s v j).2 hj⟩, by dsimp only; decide, rfl, fun _ => Iff.rfl⟩
  simp only [mem_filter, mem_univ, true_and, ne_eq, Fin.ext_iff, Fin.val_zero] at hc ⊢
  exact ⟨by omega, by omega, fun i _ a b => by omega⟩

end LargeTables.Witness
