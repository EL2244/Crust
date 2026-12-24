import Frm.DlTop
import Frm.LssParity
namespace Frm.Dl
open Lean.Grind Arith Frm.Lss
variable {F X O : Type} [Field F] [Mod F X] [Mod F O] [FinT F] [FinT X] {f : Nat}

/-- **The setting of MAC openings is met with all parties but one corrupt**, over each finite field with f + 1 distinct nonzero points. -/
theorem mac_setting {pt : Fin (f + 1) → F} (nz : ∀ i, pt i ≠ 0) (inj : ∀ i j, i ≠ j → pt i ≠ pt j) :
    Mac.Setting f pt (Ev.linBox (O := O) F (fun j => decide (j ≠ 0)) (· = List.finRange (f + 1)) (0 : X)) (List.finRange (f + 1))
      (univ F) (univ X) :=
  ⟨nz, inj, ⟨List.nodup_finRange _, List.mem_finRange⟩, by
    have := others_len (List.mem_finRange (0 : Fin (f + 1)))
    rw [List.length_finRange] at this
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.length (List.filter_congr fun j _ => ?_))) (Nat.le_of_succ_le_succ this)
    exact decide_eq_decide.2 Iff.rfl,
   fun W (e : W = _) => by subst e; exact ⟨List.nodup_finRange _, by simp⟩, fun _ _ h => h, ⟨nodup_univ, mem_univ⟩, nodup_univ, mem_univ⟩

end Frm.Dl
