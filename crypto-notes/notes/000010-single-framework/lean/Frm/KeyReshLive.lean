import Frm.LssLiveAll
import Frm.KeyStd
namespace Frm.Key
open Comp Lean.Grind
variable {Pt Pb L X O A C M K : Type}

theorem tags_live (cor : Pt → Bool) (n : Nat) : Live (tags (M := M) cor) any anyA any (fun _ => 0) n :=
  Live.plain (mass_pure _) (fun _ q => by cases q <;> exact mass_pure _) (fun _ _ => mass_pure _) n

variable {okA : A → Prop} {c : A → Nat} {n : Nat}

variable [CommRing K] [Mod K X] [Mod K O]
theorem tot_pubOf (i : Pt) (g : Nat) : Tot any anyA (pubOf i g : LP Pt Pb L X O _) fun _ => True :=
  ⟨trivial, fun a _ => by dsimp only; split <;> trivial⟩
theorem tot_loadAll (i : Pt) : ∀ l, Tot any anyA (loadAll i l : LP Pt Pb L X O _) fun _ => True
  | [] => trivial
  | g :: l => (tot_pubOf i g).bind fun o _ => by split; exact tot_loadAll i l; trivial
/-- **Resharing stops only where its MPC layer stops.** -/
theorem reshare_live (e : Code K X O) (cor nw : Pt → Bool) (Q : List Pt → Prop)
    {R : Res (BH Pt (RL Pt L X O) X O) (BB Pb O) A C} (l : Live R any anyA okA c n) :
    Live (withResh e cor nw Q R) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)) n :=
  (l.par (tags_live cor n)).on (reshare e cor nw Q) (fun t q _ => by
    refine Tot.map (R := fun _ => True) (Tot.left ?_) fun _ _ => trivial
    cases q <;> simp only [above]
    · split; trivial; exact Lss.tot_call _
    · split
      · split; exact (tot_loadAll _ _).map fun _ _ => trivial; exact Lss.tot_call _
      · trivial
    · exact (Lss.tot_call _).map fun _ _ => trivial) fun t q _ => by
    simp only [reshare]; split
    · trivial
    · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
      obtain ⟨i, W | W | ⟨W, p, d⟩⟩ := q <;> simp only [step] <;> split
      · trivial
      · exact (Tot.left (Lss.tot_call _)).map fun _ _ => trivial
      · trivial
      · refine (Tot.left (Lss.tot_call _)).bind fun a _ => ?_
        split
        · refine (Tot.left (tot_pubOf _ _)).bind fun o _ => ?_
          split
          · exact (Lss.tot_call _).inR.map fun _ _ => trivial
          · trivial
        · trivial
      · refine (Lss.tot_call _).inR.bind fun b _ => ?_
        split
        · exact (Tot.left (tot_pubOf _ _)).map fun _ _ => trivial
        · trivial
      · trivial

end Frm.Key
