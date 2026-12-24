import Gyre.Async.Witness.Control.KingsFiveKit

namespace Gyre.Async

namespace Control

namespace KingsFive

open Gyre.Async.Wit

def all (g : ℕ → List Ac) : List Ac := [0, 1, 2, 3].flatMap g

def fromOne (a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a 3 (.frame ⟨sid, 1, 9, a + 2, a, pay⟩)

def kg (a : ℕ) (y : Sd → Step → Calc ℕ Z) : Ac := ar a (y sid (.pre 0))

def keysOf (a : ℕ) : List (List Z) := keys a ++ [[((7 * a + 6 : ℕ) : Z), ((a + 15 : ℕ) : Z)]]

def oneHd : Header ℕ Z := ctxFive.mkHeader sid 1 [] [2] (keysOf 4) []

def stmts (σ : St) : Stmts ℕ Z :=
  (1, ⟨sid, 1, 1, 9, 1, some ⟨oneHd, true, true⟩ :: ([0, 1, 2].map fun a =>
    ((σ.procs[a]?).bind (·.dealtHd sid 1)).map (⟨·, true, false⟩)) ++ [none]⟩) ::
  [0, 1, 2, 3].filterMap fun a => ((σ.procs[a]?).bind (·.lastSaid sid 1)).map fun st => (a + 2, st)

def dealt : List (St → List Ac) :=
  [fun _ => all fun a => [.start (if a = 3 then 4 else a) 0, .approve a (.committee committee),
      .approve a (.task .keygen 5 none committee committee), .read a 0 (.opn sid), .loc a (.join sid)],
    fun _ => all fun a => [fromOne a (.deal oneHd (Ctx.keyOf (keysOf 4) (a + 2))
      (ctxFive.mkItem sid 1 [] [2] (keysOf 4) [] (a + 2))), Kings.dl a (.deal sid 1 (keysOf a) [(a + 1) % 4 + 2])],
    fun σ => all fun a => (([1, 2, 3, 4].erase (a + 2)).filterMap fun i =>
      ((σ.procs[a]?).bind (·.firstHd sid 1 i)).map fun H => Kings.dl a (.good sid i H)) ++ [Kings.dl a (.state sid 1)],
    fun σ => all fun a => [.read a 0 (.deal sid 1 (stmts σ)), .loc a (.echo sid (.deal 1))],
    fun _ => all fun a => [.loc a (.hold sid (.deal 1))]]

def heard {α : Type} (σ : St) (h : ℕ) (p : Pay ℕ Z → Option α) : Option α :=
  σ.net.findSome? fun y => match y.x.2 with
    | .frame fr => if y.x.1 = 3 ∧ fr.src = h then p fr.pay else none
    | _ => none

def echoed (σ : St) : Option (Digest ℕ Z) := heard σ 3 fun pay => match pay with
  | .digest dg => some dg
  | _ => none

def pointOf (σ : St) (h : ℕ) : Z := (heard σ h fun pay => match pay with
  | .check _ pf => pf.ts.head?
  | _ => none).getD 0

def sumOne (σ : St) : Z := (heard σ 2 fun pay => match pay with
  | .sums _ xs => xs.head?
  | _ => none).getD 0

def found (σ : St) : Z :=
  (((List.range 101).map fun k : ℕ => (k : Z)).find? fun s0 =>
    decide (weighted (Kings.weights [s0, sumOne σ]) [s0, sumOne σ] =
      10 * pointOf σ 3 - 15 * pointOf σ 4 + 6 * pointOf σ 5)).getD 0

def split : List (St → List Ac) :=
  [fun _ => all fun a => [kg a .part],
    fun _ => [kg 0 .kingSum],
    fun _ => [1, 2, 3].flatMap fun a => [fromOne a (.sums (.pre 0) [7]), kg a .digestEcho],
    fun σ => [1, 2, 3].flatMap fun a => ((echoed σ).map fun dg => fromOne a (.digest dg)).toList ++
      [kg a .digestHold, kg a .check],
    fun σ => [fromOne 0 (.sums (.pre 0) [found σ]), kg 0 .digestEcho,
      fromOne 0 (.check (.pre 0) ⟨echoed σ, [], [6 * pointOf σ 3 - 8 * pointOf σ 4 + 3 * pointOf σ 5], []⟩)]]

def taking : St → List Ac := fun _ => [ar 0 (.take sid (.pre 0) [1, 3, 4, 5]), .loc 0 (.out (.give sid 1))]

def pair : Faults := fun g => Faults.only .takeSumsUnheld g || Faults.only .checkAnyDigest g

theorem pointsTrue_needs_heldDigest : ctxFive.Fails pair (ctxFive.PointsTrue Faults.none) ∧
    ctxFive.Fails pair (ctxFive.DecodedTrue Faults.none) :=
  have h : playK ctxFive pair (dealt ++ split ++ [taking]) State.init
      (fun σ => noLuckIn ctxFive σ && (falseTake σ && falseGive σ)) = true := by
    decide +kernel
  ⟨fails_of_run goodFive preFreeFive h fun σ k => not_true_give σ (Bool.and_eq_true_iff.1 k).2,
    fails_of_run goodFive preFreeFive h fun σ k => not_decoded σ (Bool.and_eq_true_iff.1 k).1⟩

end KingsFive

end Control

end Gyre.Async
