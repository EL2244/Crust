import Frm.LssLaw
namespace Frm.Lss
open Lean.Grind
variable {Pt R K Pb L X O : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {B : BoxPar Pt X O}
  {ps : Pt → St Pt R Pb L X O} {c : Cache Pb X} {v sv : Vis X} {T : List (Pt × Msg Pt R L X O)} {b : BSt Pt Pb L X O}

/-- The opening shares on the dealt rows. -/
noncomputable def Par.trueList (S : Par Pt R K) (v : Vis X) (x : Nat → X) (k : Nat) (r : Req Pt L X O) : Pt → R → O :=
  fun j => S.ent j r fun g => S.share (v.at K (g, k)) (x g) j
theorem Inv.sent (h : Inv S B ps c v T sv b) {j : Pt} {r : Req Pt L X O} (ha : b.Asked j r) :
    (j, r, S.trueList v (c.val B.x0) (S.com j) r j) ∈ T := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨h1, -, -, h4, h5⟩ := h.log _ hw
  simp only at h1 h4 h5
  have : S.trueList v (c.val B.x0) (S.com j) r j = S.ent j r ((ps j).sh.val fun _ => 0) := funext fun k => by
    by_cases hk : k ∈ S.rows j
    · simp only [Par.trueList, Par.ent, Par.share, hk, if_true]; exact (h.core.row h1 h4 hk).symm
    · simp only [Par.trueList, Par.ent, hk, if_false]
  rw [this, h.tags, ← h.core.entry h1 h4, ← h5]; exact List.mem_map_of_mem hw

end Frm.Lss
