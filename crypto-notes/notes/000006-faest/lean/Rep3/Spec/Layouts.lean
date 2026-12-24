import Rep3.Spec.EndToEnd
/-!
# `thm:e2e` for other layouts of the inputs and the opened values

`Programs.lean` postpones the key check and fixes one order of the bits. Parties that run another program, and translate its input and
output locally, send the same messages as without the translation. They still meet the hypothesis `Realised`, so the classical, quantum and
adaptive bounds all apply. The examples are the order printed in `fig:protocol`, and weighted key shares as in the implementation.
The proofs are in `Rep3/EndToEnd/Layout*.lean` and `Final.lean`.

**Not proved:** no listing is exhibited for these two programs, and nothing is claimed about the implementation's other encodings.
-/
namespace Faest.Rep3.E2E
open List (range)

/-- Translations between a program `P` and the program `P'` that is run in its place. They are meant to be efficient. -/
structure Layout where
  /-- a party's input, from `P` to `P'` and back -/
  (put get : Party → Bits → Bits := fun _ => id)
  /-- the opened bits, from `P` to `P'` -/
  write : Bits → Bits := id
  /-- and back; on `none` the party stops -/
  read : Bits → Option Bits := some

def reading {α : Type} (f : α → Option α) : Proc α → Proc α
  | .done a => (f a).elim .stop .done
  | .stop => .stop
  | .round toPrev toNext waitPrev waitNext k => .round toPrev toNext waitPrev waitNext fun a b => reading f (k a b)

namespace Layout
variable (Y : Layout)

structure Relates (P P' : Program) : Prop where
  coins : P'.coins = P.coins
  inputs : ∀ i x, ofBits (P.inputs i) (Y.get i (Y.put i x)) = ofBits _ x
  run : ∀ (x : Party → Bits) coins, let o := P.run (fun i => ofBits _ (Y.get i (x i))) coins
    P'.run (fun i => ofBits _ (x i)) (coins.setWidth _) = ⟨Y.write o.opened, o.given⟩
  read : ∀ x coins v, Y.read (Y.write (P.run x coins).opened) = some v → v = (P.run x coins).opened

def protocol (π : Protocol) : Protocol := fun i ident input own nxt =>
  reading (fun r => (Y.read r.1).map (·, r.2)) (π i ident (Y.put i input) own nxt)

def simulator (sim : Setting → Stream → Simulator) (E : Setting) (σ : Stream) : Simulator where
  supply h := ((sim E σ).supply h).map (Y.get (E.corrupt.getD 0))
  view h out :=
    let v := (sim E σ).view h (out.map fun r => (Y.write r.1, r.2))
    ⟨v.messages, fun i => match v.status i, out.map fun r => Y.read (Y.write r.1) with
      | .output _, some none => .stopped
      | status, _ => status⟩

end Layout

def LayoutsRealise : Prop := ∀ (Y : Layout) P P' π sim B ε, Y.Relates P P' → Realises π P' sim B ε →
  Realises (Y.protocol π) P (Y.simulator sim) B ε

/-- The three-party protocol may run valid listings of related programs. -/
def LayoutsQualify : Prop := ∀ (D : Scenario) (L : Menu D.C) (Y : Job → Layout) (P' : Job → PK D.C.P → Program),
  (∀ job pk, job.Proper → (Y job).Relates (D.program job pk) (P' job pk) ∧ ∀ ident, (L.choice job pk ident).Valid (P' job pk) (L.length job)) →
  Scenario.Realised { D with protocol := fun job pk => (Y job).protocol (Three.protocol (P' job pk).inputs (L.choice job pk)) }
    ⟨L.length, fun job pk => (Y job).simulator (Three.simulator (P' job pk).inputs (L.choice job pk))⟩ (170 / 2 ^ 128)

def SameLayout : Prop := ∀ P, Layout.Relates {} P P

variable (C : Ctx) (H : Query → C.Ans) (pk : PK C.P) (b : Batch)

/-! ## The order of `fig:protocol`: the key check first, and nothing else if it fails -/

def printedOpened {C : Ctx} (R : Presigning C) : Bits :=
  let each (f : Nat → Bits) : Bits := (range R.batch.size).flatMap f
  toBits R.keyCheck.val ++ if R.keyCheck ≠ 0 then [] else
    each (fun j => toBits (R.ivpre j)) ++
    (each (fun j => commitmentBits (R.presig j).pub) ++ (each (fun j => voleHashBits (R.presig j).pub) ++
    ((if R.batch.early then each fun j => bitsK ((trio C).plus (R.presig j).a (R.p j)).toList else []) ++
    each fun j => bitsK (R.maskedShares j))))

def printedProgram : Program := { presignProgram C H pk b with
  run := fun input coins => ⟨printedOpened ⟨H, pk, b, fun i => element C (input i), element C coins⟩, fun _ => []⟩ }

/-- Exchange the first `m` bits with the next `n`. -/
def exchange (m n : Nat) (l : Bits) : Bits := (l.drop m).take n ++ (l.take m ++ (l.drop m).drop n)

def printedLayout : Layout where
  write l := let v := slice l (128 * b.size) C.P.lam; if v = 0 then exchange (128 * b.size) C.P.lam l else toBits v
  read l := if ofBits C.P.lam l = 0 then some (exchange C.P.lam (128 * b.size) l) else none

/-- The translation stops a party exactly when step P2 does. -/
def PrintedOrder : Prop := ∀ C, (∀ H pk b, (printedLayout C b).Relates (presignProgram C H pk b) (printedProgram C H pk b)) ∧
  ∀ R : Presigning C, (printedLayout C R.batch).read (printedOpened R) = if R.keyCheck = 0 then some R.opened else none

/-! ## Key shares times their Lagrange coefficients, after the other inputs -/

def sessionElements : Nat := (10 + b.width C) * b.size

def weigh (i : Party) (x : Nat → C.K) (c : Nat) : C.K :=
  if c < sessionElements C b then x (c + 3) else (trio C).weight b.first.toList i * x (c - sessionElements C b)

def unweigh (i : Party) (x : Nat → C.K) (c : Nat) : C.K :=
  if c < 3 then ((trio C).weight b.first.toList i).inverse * x (sessionElements C b + c)
  else if c < 3 + sessionElements C b then x (c - 3) else 0

def weightedRun (input : Party → Nat → C.K) (coin : Nat → C.K) : Presigning C :=
  ⟨H, pk, b, fun i => if i ∈ b.first.toList then unweigh C b i (input i) else input i, coin⟩

def weightedProgram : Program := { presignProgram C H pk b with
  run := fun input coins => ⟨(weightedRun C H pk b (fun i => element C (input i)) (element C coins)).opened, fun _ => []⟩ }

def onElements (n : Nat) (f : (Nat → C.K) → Nat → C.K) (x : Bits) : Bits := bitsK ((range n).map (f (element C (ofBits (C.P.lam * n) x))))

def weightedLayout : Layout where
  put i x := if i ∈ b.first.toList then onElements C (3 + sessionElements C b) (weigh C b i) x else x
  get i x := if i ∈ b.first.toList then onElements C (3 + sessionElements C b) (unweigh C b i) x else x

/-- The box then just adds the last three elements of the first two signers. -/
def WeightedShares : Prop := ∀ C H pk b, C.P.lam = 128 → (weightedLayout C b).Relates (presignProgram C H pk b) (weightedProgram C H pk b) ∧
  ∀ input coin, (weightedRun C H pk b input coin).triple =
    Vector.ofFn fun c : Fin 3 => GF.sumOver fun p : Fin 2 => input b.first[p] (sessionElements C b + c.val)

end Faest.Rep3.E2E
