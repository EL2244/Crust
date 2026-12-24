import Frm.TestSumSteps
import Frm.TestVarRule
import Frm.TestLayWhole
import Frm.LssTagWhole
/-! Tests of clauses in the parties and layers of configurations (approvals before sums, masks, coordinates of MACs, the code of openings and coins). -/
namespace Frm.Test.VarClauses
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Arith Frm.Arr

/-- A party asks for no sum on an input that it has not approved. -/
theorem sum_approved : Says (Sum.schemeS SumSteps.Γ SumSteps.kind pol [7] SumSteps.spy)
    [hon (.approve (3, 6, none)) .unit, hon (.approve (4, 8, none)) .unit, adv (.inl (3, .begin 1 8)) (.inl ()), adv (.inl (4, .begin 1 8)) (.inl ()),
     adv (.inr (.inl ())) (.inr (.inl [4]))] := by
  steps [Sum.schemeS, Sum.runS, Sum.party, Sum.infos, Sum.advance, Sum.vals, SumSteps.spy, oracle, lazy, look, E_one, pol, SumSteps.Γ, SumSteps.kind,
    HP.prog, Approved]

/-- On a slot that names no record, a session has its masks exactly if none of its steps is conditional. -/
theorem masks_iff {pad} (G : Gate (Rule.six .gated) Rat Nat Nat Rat Rat pad) (W V) :
    Masks G Rule.held (Rule.ses 0 W V) ↔ G.kind 1 ≠ .gated := by
  refine ⟨fun h k => ?_, fun h cl φ l g => ?_⟩
  · exact nomatch (h [] (· 0) Nat.one_pos (decide_eq_true k)).1
  · obtain rfl : cl = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.1 l)
    exact absurd (of_decide_eq_true g) h

/-- Two parties, sharings of degree 0, MACs with one coordinate and two deliveries. Party 1 is corrupt. -/
abbrev two : Arr := ⟨⟨false, false, false, false, false, false⟩, .echo, .macs 1 2, 2, 2, 0, 1, 0, 2, false⟩
def world : World two := ⟨[1], [], Nat.le_refl 1, Nat.le_refl 0⟩
def env : Env two Rat Rat Rat where
  pt i := i.val + 1
  inv i := (i.val + 1 : Rat)⁻¹
  unit := show ∀ i : Fin 2, (i.val + 1 : Rat)⁻¹ * (i.val + 1) = 1 by decide +kernel
  apart i j h := ⟨(i.val - j.val : Rat)⁻¹, (show ∀ i j : Fin 2, i ≠ j → (i.val - j.val : Rat)⁻¹ * (i.val + 1 - (j.val + 1)) = 1 by
    decide +kernel) i j h⟩
  keys _ := .pure fun _ _ _ => 3
  eps _ := 0
  coins := .zero
  pad := .zero
  mac := nofun
  flat := nofun
noncomputable abbrev src : Src (Fin 2) Unit Rat (Std.SA (Fin 2)) (Unit ⊕ Bool) := Std.stdSrc (.pure 5) (fun _ => ()) .pure (fun _ => ()) 0
noncomputable abbrev layer : Layer two Unit Unit Unit Rat Rat (Std.SA (Fin 2)) (Unit ⊕ Bool) :=
  macsF two world env src (Dl.stdBorn _ _ _ _ _) [0] 1 2
def rq : Req (Fin 2) (Lab Unit Unit) Rat Rat := ⟨((), (), 0), [0, 1], [], fun _ => 0⟩
abbrev Call := Mac.EA (Fin 2) (Fin 2) (Lab Unit Unit) Rat Rat ((Nat × Fin 2) ⊕ Std.SA (Fin 2))
/-- The list of the value 0 for party 0, with a wrong MAC value in the coordinate t. -/
def list (t : Nat) : Call := .inl (0, rq, fun _ _ => 0, fun _ _ t' => if t' = t then 1 else 0)

private theorem facts : (cor two world 0 = false ∧ cor two world 1 = true) ∧ Lin Rat [] (fun _ : Nat → Rat => (0 : Rat)) ∧
    env.keys 1 = .pure (fun _ _ _ => 3) ∧ (∀ i, Lss.Par.rows (Pt := Fin 2) (R := Fin 2) (sh two world env) i = [i]) ∧
    (∀ i l W y, Lss.Par.ent (Pt := Fin 2) (R := Fin 2) (L := Lab Unit Unit) (X := Rat) (sh two world env) i ⟨l, W, [], fun _ => (0 : Rat)⟩ y = fun _ => 0) ∧
    (∀ l W h, Mac.onB (Pt := Fin 2) (R := Fin 2) (L := Lab Unit Unit) (X := Rat) ⟨l, W, [], fun _ => (0 : Rat)⟩ h = fun _ _ _ => 0) ∧
    (∀ c W, ∃ v : Rat, Lss.Par.Code (Pt := Fin 2) (R := Fin 2) (sh two world env) c W (fun _ _ => 0) v) ∧ ∀ a b : Rat, Mod.smul (self := selfMod) a b = a * b :=
  ⟨by simp [cor, world], ⟨fun _ _ r => show (0 : Rat) = 0 + r * 0 by grind, fun _ _ _ => rfl⟩, rfl, fun _ => rfl,
    fun _ _ _ _ => funext fun _ => ite_self _, fun _ _ _ => rfl,
    fun _ _ => ⟨0, fun _ => 0, fun _ _ _ _ => show (0 : Rat) = 1 * 0 + 0 by grind⟩, fun _ _ => rfl⟩

local macro "runs" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| unfolds [layer, macsF, list, rq, Res.sys, Proto.on, Res.par, Mac.engine, Mac.parties,
  Mac.onCall, Mac.dealer, Mac.dealerAt, Mac.oH, src, Lss.tags, Lss.checkEach, Lss.who, readAll, Std.stdSrc, Arr.par, Big, facts, $ds,*])

/-- With one coordinate, a party tests the MAC values in the coordinate 0 and in no other. -/
theorem coordinates (t G) : ((script [.inl (.opn 0 rq), .inr (list t)]).out layer.R.sys).E G = G [.inl (.bit true), .inr (.inl (t != 0))] := by
  revert G
  dsimp only [layer, macsF]
  intro G
  runs []
  cases t <;> runs [Mac.onList, Mac.MacOk, Fin.forall_fin_two]

/-- The program only runs the echo among both parties. -/
def echo : Prg (Fin 2) Unit Unit Unit Rat Rat Unit Unit := ⟨true, fun _ => [], fun _ _ => some [0, 1], fun _ _ _ _ => .ret none, 0⟩
noncomputable abbrev system := Dl.macsDealt (a := two) world env src (Dl.stdBorn _ _ _ _ _) echo [()] [0] 1 2
/-- The same holds below the parties of a program. -/
theorem coordinates_below (t G) : ((script [.inl (.approve (0, (), none)), .inr (.inl (0, .begin () ())), .inr (.inr (.inl (list t)))]).out system.R.sys).E G =
    G [.inl .unit, .inr (.inl ()), .inr (.inr (.inl (.inl (t != 0))))] := by
  revert G
  dsimp only [system, Dl.macsDealt, formOn]
  intro G
  runs [scheme, run, party, infos, opn, oracle, echo, Prg.name, Arr.pol, Approved]
  cases t <;> runs [Mac.onList, Mac.MacOk, Fin.forall_fin_two]

section
open Frm.Mac.Vs Frm.Dl LayWhole
/-- Three parties with the points 2, 3 and 4 over seven elements. Only party 0 is honest. -/
def bpar : BoxPar (Fin 3) F F := ⟨(· != 0), fun _ => True, fun _ _ => True, 0⟩
def pt (i : Fin 3) : F := if i = 0 then 2 else if i = 1 then 3 else 4
def inv (i : Fin 3) : F := if i = 0 then 4 else if i = 1 then 5 else 2
def zero : Req (Fin 3) Unit F F := ⟨(), [0, 1, 2], [], fun _ => 0⟩
/-- The shares 0, a and b, with no MAC values. -/
def shares (a b : F) (j _ : Fin 3) : Au (Fin 3) 2 F := (if j = 0 then 0 else if j = 1 then a else b, fun _ _ => 0)
private theorem code (q) : (∃ v, (sham 1 pt q []).Code 0 [0, 1, 2] (shares 1 2) v) ∧ ¬ ∃ v, (sham 1 pt q []).Code 0 [0, 1, 2] (shares 0 1) v := by
  refine ⟨⟨(5, fun _ _ => 0), fun _ => (1, fun _ _ => 0), fun j _ k m => ?_⟩, fun ⟨v, ρ, h⟩ => ?_⟩
  · obtain rfl := List.mem_singleton.1 m
    exact Prod.ext ((show ∀ k, (shares 1 2 k k).1 = 1 * 5 + (pt k ^ 1 * 1 + 0) by decide) k)
      (funext fun _ => funext fun _ => show (0 : F) = 1 * 0 + (pt k ^ 1 * 0 + 0) by grind)
  · have a : (0 : F) = 1 * v.1 + (2 ^ 1 * (ρ 0).1 + 0) := congrArg (·.1) (h 0 (by decide) 0 (.head _))
    have b : (0 : F) = 1 * v.1 + (3 ^ 1 * (ρ 0).1 + 0) := congrArg (·.1) (h 1 (by decide) 1 (.head _))
    have c : (1 : F) = 1 * v.1 + (4 ^ 1 * (ρ 0).1 + 0) := congrArg (·.1) (h 2 (by decide) 2 (.head _))
    exact absurd (show (1 : F) = 0 by grind) (by decide)
private theorem parts : Lin F [] (opnR F 2 zero).fn ∧ (opnR F 2 zero).W = [0, 1, 2] ∧ (opnR F 2 zero).G = [] ∧ (∀ q, (sham 1 pt q []).com 0 = 0) ∧
    ∀ q y a b, shares a b 0 = (sham 1 pt q []).ent 0 (opnR F 2 zero) y ↔ True := by
  refine ⟨⟨fun _ _ r => Prod.ext (show (0 : F) = 0 + r * 0 by grind) (funext fun _ => funext fun _ => show (0 : F) = 0 + r * 0 by grind), fun _ _ _ => rfl⟩,
    rfl, rfl, fun _ => rfl, fun _ _ _ _ => iff_true_intro (funext fun k => ?_)⟩
  unfold Lss.Par.ent; split <;> rfl

/-- With degree 1, the mixed layer takes the shares 0, 1, 2 of an opening, which lie on a line at the points, and refuses 0, 0, 1. -/
theorem mixed_code (U : Lists (Fin 3) F F F 2 1) (G) :
    ((script [.inl (.opn 0 zero), .inr (.inr (.inl (.inl (.inl (0, opnR F 2 zero, shares 0 1))))), .inr (.inr (.inl (.inl (.inl (0, opnR F 2 zero, shares 1 2)))))]).out
      (mixed (L := Unit) (fun _ => false) 1 pt inv bpar U (stdBorn (Pt := Fin 3) (.pure (5 : F)) (fun _ => ()) .pure (fun _ => ()) 0) 3).sys).E G =
    (alLaw U.pts U.fld 2).E fun _ => (beLaw (K := F) U.bet).E fun _ =>
      G [.inl (.bit true), .inr (.inr (.inl (.inl (.inl false)))), .inr (.inr (.inl (.inl (.inl true))))] := by
  unfolds [mixed, engineMB, mix, partiesM, Sum.padEnginePair, Sum.summers, Sum.sumH, Sum.sumN, Lss.paH, Lss.paN, Lss.onCall, Lss.onList, Lss.who, Lss.checkEach, highB,
    Res.sys, Proto.on, Res.par, ordinary, dealerG, dealerAt, macBorn, macSrc, stdBorn, Std.stdSrc, Lss.tags, Sum.pairPads, bpar, readAll, parts, code]
end

/-- A sharing among one set needs no coin, so the dealer hands out the key even if coins are never drawn. -/
theorem no_coin (G H) :
    let B : BoxPar Nat Int Int := ⟨fun _ => false, fun _ => True, fun _ _ => True, 0⟩
    ((script [.inr (.inr (.inl (.inr (.give 0))))]).out (Dl.repLayer Int Unit 1 (fun _ => []) B .zero (.pure 5) (fun _ => ()) fun _ => ()).sys).E G =
      G [.inr (.inr (.inl (.inr (.inr true))))] ∧
    ((script [.inr (.inr (.inl (.inr (.give 0))))]).out (Tag.repOpens Int Unit 1 1 (fun _ => []) B .zero (.pure 5) (fun _ => ()) fun _ => ()).sys).E H =
      H [.inr (.inr (.inl (.inr (.inr true))))] := by
  constructor <;> unfolds [Dl.repLayer, Tag.repOpens, Tag.withMacs, Tag.values, Lss.engine, Lss.parties, Lss.tags, Res.sys, Proto.on, Res.par, Dl.dealerG, Dl.dealerAt, Dl.gA,
    Dl.ensure, Dl.stdBorn, Std.stdSrc, Lss.coins]

end Frm.Test.VarClauses
