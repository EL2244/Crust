import MoulinTracked.Proof.Lines18.HasseC
import MoulinTracked.Proof.Lines18.SpecHasse

open Finset

namespace MoulinTracked.Proof.Lines18

lemma U_paley (i j : Fin H) : U i j = Hasse.paley 670399 i j := by
  simp only [U, Hasse.paley, Fin.ext_iff]

theorem fourColumns : FourColumns := fun i j k l hij hik hil hjk hjl hkl => by
  have le : ∀ m : Fin H, m.val ≤ 670399 := fun m => Nat.le_of_lt_succ m.2
  have h := Hasse.four_columns (p := 670399) (by norm_num) (N := 1637) (by norm_num) (by norm_num) (le i) (le j) (le k)
    (le l) (Fin.val_ne_of_ne hij) (Fin.val_ne_of_ne hik) (Fin.val_ne_of_ne hil) (Fin.val_ne_of_ne hjk)
    (Fin.val_ne_of_ne hjl) (Fin.val_ne_of_ne hkl)
  rw [← Fin.sum_univ_eq_sum_range (fun c => Hasse.paley 670399 c i * Hasse.paley 670399 c j *
    Hasse.paley 670399 c k * Hasse.paley 670399 c l)] at h
  simp only [U_paley]
  exact h

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

end MoulinTracked.Proof.Lines18
