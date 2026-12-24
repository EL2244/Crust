import MoulinBinary.JoinTry
import MoulinBinary.PartedStmt
import Moulin.PtTop
/-! The statement on parts on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- The reduction for machine code: that for the program, on the wrapped adversary. -/
noncomputable def reduceP (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) :
    (n k r g : Nat) → KemAdv := Moulin.reduceP (fun e => opened (code e)) room W (wrap tr (A.map (List.map (·.1))))

theorem map_fst (o : List (TryOn ι)) : (o.map (·.1)).map (·.1) = o.map (·.1.1) := List.map_map ..
/-- **The statement on parts, on machine code.** -/
theorem parted_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    PartedOn B code (reduceP tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := parted_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  dsimp only at s
  generalize q + 2 ^ 33 * (n + 129) = a at s ⊢
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  have z := try_via hB (e := .phase) (pts := fun j x => [E2E.partPt j x 0, E2E.partPt j x 1]) nofun hT hW O
    (fun o w l => decide ((∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
      ¬ w.NoGood W ∧ (o.map (·.1.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2)))
    (fun o w l => decide (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
      ¬ w.NoGood W ∧ (o.map (·.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2))
    (fun o _ _ c => have c := of_decide_eq_true c; ⟨c.1, decide_eq_true (map_fst o ▸ c.2)⟩)
    (fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A (start _) h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩
  exact z

end Threshold.Moulin.On
