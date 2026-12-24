import MoulinBinary.JoinTry
import Moulin.LkTop
/-! The statement on encrypted shares of the response on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- The reduction for machine code: that for the program, on the wrapped adversary. -/
noncomputable def reduceL (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) :
    (n k r g : Nat) → KemAdv := Moulin.reduceL (fun e => opened (code e)) room W (wrap tr (A.map (List.map (·.1))))

/-- **The statement on encrypted shares of the response, on machine code.** -/
theorem locked_on (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    LockedOn B code (reduceL tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := locked_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => try_via hB (e := .free) nofun hT hW O
    (fun o w l => decide ((∀ x ∈ o, off B code (.call x.1.1 .free x.1.2.1 x.1.2.2.1, x.2) = 0) ∧
      (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g)))
    (fun _ w l => decide (w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨ ¬ w.NoGood W ∧ ∃ r ns p g, ¬ EncResps W l r ns p g))
    (fun _ _ _ c => (of_decide_eq_true c).imp_right decide_eq_true) (fun _ _ _ c => decide_eq_true (c.imp_right .inl)) A _ h0
    ⟨nofun, fun _ => .nil, nofun, nofun⟩

end Threshold.Moulin.On
