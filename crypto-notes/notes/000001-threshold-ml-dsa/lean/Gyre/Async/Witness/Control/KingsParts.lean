import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def partBy (a : ℕ) : List (St → List Ac) := unproved ++ [fun _ => [kg a .part]]

theorem pointsTrue_needs_sign : ctx.Fails (Faults.only .padBothAdd) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree (ps := partBy 0) (t := sentOff ctx) (by decide +kernel) (not_true_off preFree)

def barePart (F : Faults) (σ : St) (D : Stmts ℕ Z) (h : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, _, _, .part _ xs⟩ => if y.x.1 = 3 ∧ s = sid ∧ src = h then
        some (xs.headD 0 - ctx.padAt F sid (.pre 0) (ctx.trueKey Faults.none sid D) h 0 (1, h)) else none
    | _ => none

def pointOf (D : Stmts ℕ Z) (j : ℕ) : Z :=
  (ctx.stepVals Faults.none sid (pubOn D) (.pre 0) (ctx.truePt sid j)).headD 0

def dealHeld (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .held (.deal s b _) => decide (s = sid ∧ b = 1)
    | _ => false

def rawPart (σ : St) (h : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, _, _, .part _ xs⟩ => if y.x.1 = 3 ∧ s = sid ∧ src = h then some (xs.headD 0) else none
    | _ => none

def readsNoPad (σ : St) : Bool :=
  onDeals σ fun D => (rawPart σ 2).any fun a => decide (-34 * a = pointOf D 2)

theorem pairsHidden_needs_pads : ctx.Fails (Faults.only .partNoPads) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := partBy 0) (t := fun σ => sentOff ctx σ && (dealHeld σ && readsNoPad σ))
    (by decide +kernel) fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

def readsGroup (F : Faults) (σ : St) : Bool :=
  onDeals σ fun D => (barePart F σ D 2).any fun a => decide (-a = pointOf D 2)

theorem pairsHidden_needs_group : ctx.Fails (Faults.only .groupShort) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := partBy 0)
    (t := fun σ => sentOff ctx σ && (dealHeld σ && readsGroup (Faults.only .groupShort) σ))
    (by decide +kernel) fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

def checkFrom (σ : St) (h : ℕ) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, _, _, .check st pf⟩ =>
      if y.x.1 = 3 ∧ s = sid ∧ src = h ∧ st = .pre 0 then some (pf.ts.headD 0) else none
    | _ => none

def nuRun : List (St → List Ac) := unproved ++ [echoing fun _ => 7, checking]

def checkedValue (σ : St) : Option Z :=
  (checkFrom σ 2).bind fun u2 => (checkFrom σ 3).bind fun u3 => (checkFrom σ 4).map fun u4 => 6 * u2 - 8 * u3 + 3 * u4

def onParts (F : Faults) (σ : St) (p : Z → Z → Z → Z → Bool) : Bool :=
  dealHeld σ && onDeals σ fun D => (barePart F σ D 2).any fun a => (barePart F σ D 3).any fun b =>
    (checkedValue σ).any fun v => p a b (v - 3 * pointOf D 1) (pointOf D 2)

def readsPoint (F : Faults) (σ : St) : Bool := onParts F σ fun a b r p2 => decide (a - b + r = -6 * p2)

def readsPlainSum (F : Faults) (σ : St) : Bool := onParts F σ fun a b r p2 => decide (a + b - r = 4 * p2)

theorem pairsHidden_needs_sign : ctx.Fails (Faults.only .padBothAdd) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := nuRun) (t := fun σ => sentOff ctx σ && readsPoint (Faults.only .padBothAdd) σ)
    (by decide +kernel) fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

theorem pairsHidden_needs_weight : ctx.Fails (Faults.only .partNoWeight) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := nuRun) (t := fun σ => sentOff ctx σ && readsPlainSum (Faults.only .partNoWeight) σ)
    (by decide +kernel) fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

def leafRun : List (St → List Ac) :=
  (opening []).take 1 ++
    [fun _ => each fun a => [oneDeals oneHd 0 a, fromOne a .hello,
        dl a (.deal sid 1 (keys a) [if a = 0 then 1 else (a + 1) % 3 + 2])],
      fun σ => testBy σ 1 [1, 2, 3, 4],
      fun σ => (((σ.procs[0]?).bind (·.dealtHd sid 1)).map fun H =>
        [fromOne 0 (.stmt (oneSays oneHd [2, 4] σ)), fromOne 0 (.ask H [4]), dl 0 (.answer sid 1 1)]).getD [],
      fun σ => testBy σ 0 [1, 2, 3, 4] ++ testBy σ 2 [1, 2, 3, 4]] ++
    holding (fun σ => (1, oneSays oneHd [2, 4] σ) :: lastOf σ) ++ [fun _ => [kg 0 .part]]

def leafEntry (σ : St) : Option Z :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame ⟨s, src, _, _, _, .answer _ _ lvs⟩ =>
      if y.x.1 = 3 ∧ s = sid ∧ src = 2 then lvs.head?.bind (·.frag[1]?) else none
    | _ => none

def readsPadTwice (F : Faults) (σ : St) : Bool :=
  dealHeld σ && onDeals σ fun D => (leafEntry σ).any fun e => (barePart F σ D 2).any fun a =>
    ((Ctx.counted Faults.none sid 1 D).lookup 2).any fun H =>
      decide (e + a - (ctx.truePt sid 4 2 H (.a 1) - ctx.stream sid 1 2 4 [Ctx.hashedKey sid H 4] (.point (.a 1))) =
        ctx.truePt sid 4 2 H (.a 0) - 2 * pointOf D 2)

theorem pairsHidden_needs_use : ctx.Fails (Faults.only .padOtherUse) (ctx.PairsHidden Faults.none) :=
  fails_of_run good preFree (ps := leafRun)
    (t := fun σ => sentOff ctx σ && readsPadTwice (Faults.only .padOtherUse) σ) (by decide +kernel)
    fun σ h => not_hidden_off preFree rfl σ (Bool.and_eq_true_iff.1 h).1

theorem pointsTrue_needs_groupPosition : ctx.Fails (Faults.only .partOutsideGroup) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree (ps := partBy 2) (t := sentOff ctx) (by decide +kernel) (not_true_off preFree)

theorem pointsTrue_needs_allParts : ctx.Fails (Faults.only .sumShort) (ctx.PointsTrue Faults.none) :=
  fails_of_run good preFree (ps := honestKing ++ [fun _ => [kg 0 .part, kg 0 .kingSum]]) (t := sentOff ctx)
    (by decide +kernel) (not_true_off preFree)

def partAstray (σ : St) : Bool :=
  σ.net.any fun y => decide (y.x.1 = 3) && match y.x.2 with
    | .frame ⟨s, _, _, dst, _, .part ..⟩ => decide (s = sid ∧ dst = 2)
    | _ => false

theorem pointsTrue_needs_king : ctx.Fails (Faults.only .sendAnyParty) (ctx.PointsTrue Faults.none) := by
  refine fails_of_run good preFree (ps := honestKing ++ [fun _ => [kg 1 .part]]) (t := partAstray)
    (by decide +kernel) fun σ h k => ?_
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := h
  split at h
  · next e =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true h
    cases e
    exact (k sid).1 (Or.inl ⟨3, _, ⟨_, hy, rfl⟩, rfl, fun g =>
      absurd (show sid.party 2 = some 3 from g.2 trivial) (by decide)⟩)
  · cases h

end Kings

end Control

end Gyre.Async
