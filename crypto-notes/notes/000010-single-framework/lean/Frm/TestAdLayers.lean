import Frm.TestProg
import Frm.AdTagTop
import Frm.AdPadFree
import Frm.AdPadSum
/-! Tests of the bounds on corruptions and tests in the layers for sums on Shamir shares, from chosen states of a system with two parties. -/
namespace Frm.Test.AdLayers
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Ad Frm.Ad.Pad

abbrev F := Zp 7
abbrev bp : BoxPar (Fin 2) F F := wideBox F 1 1
private theorem degree : Degree F (fun i : Fin 2 => if i = 0 then 2 else 5) bp 1 1 := ⟨by decide, by decide, fun _ h => h, fun _ _ h => h⟩
/-- Every record has the value 3. -/
def src : Src (Fin 2) Unit F Unit Unit := ⟨Unit, .pure (), fun _ _ => .pure (some ((), 3), ()), fun _ _ => .pure ((), ())⟩
private theorem fixed : Fixed src fun _ _ => 3 := ⟨fun _ _ _ h => by cases supp_pure h; exact ⟨rfl, fun _ e => by cases e; rfl⟩, fun _ _ _ _ => rfl⟩
def r : Req (Fin 2) Nat F F := ⟨0, [0, 1], [0], (· 0)⟩
private theorem lin : Lin F [0] fun v : Nat → F => v 0 := ⟨fun _ _ _ => rfl, fun _ _ h => h 0 (by simp)⟩
def rq : Pad.Rq Nat bp := ⟨r, ⟨by decide, by decide⟩, lin, by simp [r]⟩
/-- Both parties have asked. -/
noncomputable def asked : BSt (Fin 2) Unit Nat F F := ⟨put (fun _ => none) 0 (some ((), 3)), [(0, r, 3), (1, r, 3)], []⟩
/-- Keys 2, MACs 5, and n tests made. -/
noncomputable def macs (n : Nat) : (Fin 2 → F) × MS Nat F src 1 := (fun _ => 2, { M := fun _ _ => 5, n := n, b := asked, s := () })

variable {H B E D A C : Type}
abbrev low (a : A) (c : C) : (H ⊕ (E ⊕ A) ⊕ Unit) × Option (B ⊕ (D ⊕ C) ⊕ List (Fin 2)) := adv (.inl (.inr a)) (.inl (.inr c))
abbrev gives (b : Bool) : (H ⊕ (E ⊕ MA (Fin 2) Nat F F Unit) ⊕ Unit) × Option (B ⊕ (D ⊕ MC 1 F (Fin 2) Nat F F Unit) ⊕ List (Fin 2)) :=
  low (.dlv 0 r 3 5) (.bit b)
/-- Two corruptions pass, and the third stops the system. -/
abbrev falls : List (((H ⊕ Fin 2) ⊕ A) × Option ((B ⊕ Unit) ⊕ C)) := [hon (.inr 1) (.inr ()), hon (.inr 0) (.inr ()), (.inl (.inr 1), none)]

local macro "goes" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [Res.sys, Simu.on, $ds,*]
  repeat first
    | exact True.intro
    | refine ⟨_, fun G => by unfolds [$ds,*]; rfl, ?_⟩
    | refine And.intro (fun G => by unfolds [$ds,*]) ?_))
local macro "runs" : tactic => `(tactic| goes [shares, uncapped, plainSums, tagged, sharesSim, taggedSim, engine, Fam.dyn, tagP, Shown, Tagged, Pad.adv, advU, Can,
  Mv.AllN, All, ↓List.forall_mem_cons, beta, ext, Mac.Vs.names, adm, Simu.comp, Pad.sim, Pad.step, macSim, macStep, macAct, Mv.look, Mv.drawn, Mv.dStep, vboxA,
  vbox, Ad.par, mem, BSt.Asked, Cache.val, wideBox, macs, asked, r, rq, lin, lazy, look, Mod.smul])

/-- With f = 2 and d = 3, the third test is made and the fourth is not. With no cap every test is made. -/
theorem shares_bounds (ω ω') : Gives (shares Nat degree fixed 2 3).sys.step ([], (ω, []), macs 2) (gives true :: gives false :: falls) ∧
    Gives (uncapped Nat degree fixed 2).sys.step ([], (ω, []), macs 0) (gives true :: gives true :: falls) ∧
    Gives (plainSums Nat degree fixed 2).sys.step ([], (ω', []), asked, ()) falls := by
  refine ⟨?_, ?_, ?_⟩ <;> runs

/-- The simulator makes the same number of tests. -/
theorem sharesSim_bounds (t) : Gives ((sharesSim Nat Unit Unit degree 3).on (vboxA (·.length ≤ 2) bp src)).sys.step
    ((some t, some (fun _ => 2, fun _ _ => 6, 2, [])), [], asked, ()) [gives true, gives false] := by runs

/-- The calls from a state with the tag 1 from party 1 to party 0, three tests of tags and two tests of MACs made. -/
abbrev tagLines : List ((H ⊕ (E ⊕ GA (Fin 2) (Pad.Rq Nat bp) (Fin 2) ⊕ MA (Fin 2) Nat F F Unit) ⊕ Unit) ×
    Option (B ⊕ (D ⊕ (Option (Fin 2) ⊕ Bool) ⊕ MC 1 F (Fin 2) Nat F F Unit) ⊕ List (Fin 2))) :=
  [low (.inr (.dlv 0 r 3 5)) (.inr (.bit false)), low (.inl (.hand (1, 0, rq) 1)) (.inl (.inr true)), low (.inl (.hand (1, 0, rq) 1)) (.inl (.inr false)),
   low (.inr (.dlv 0 r 3 5)) (.inr (.bit true)), low (.inr (.dlv 0 r 3 5)) (.inr (.bit false))]

/-- With e = 4 and d = 3, a delivery needs the tag, the fourth test of a tag and the third test of a MAC are made, and no further ones.
The simulator does the same. A receiver accepts a right tag that was not shown. -/
theorem tagged_bounds (ω t) :
    let τ (n : Nat) : TT (Fin 2) (Pad.Rq Nat bp) (Fin 2) := (([], n), [((1, 0, rq), 1)])
    Gives (tagged Nat (Fin 2) degree fixed 2 3 4).sys.step ([], (ω, []), τ 3, macs 2) (tagLines ++ falls) ∧
      Gives ((taggedSim Nat (Fin 2) Unit Unit degree 3 4).on (vboxA (·.length ≤ 2) bp src)).sys.step
        ((some t, τ 3, some (fun _ => 2, fun _ _ => 6, 2, [])), [], asked, ()) tagLines ∧
      Gives (tagged Nat (Fin 2) degree fixed 2 3 4).sys.step ([], (ω, []), τ 0, fun _ => 2, { M := fun _ _ => 5, s := () })
        [low (.inl (.hand (1, 0, rq) 1)) (.inl (.inr true))] := by
  refine ⟨?_, ?_, ?_⟩ <;> runs

end Frm.Test.AdLayers
