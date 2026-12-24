import GyreHelped.Engine.Proof.Carry.Carry
import GyreHelped.Engine.Proof.Carry.Pass
import GyreHelped.Engine.Proof.Carry.Agree
/-! # The link of a cell: how the game on one table stands to the middle game on its draws

For a cell `π` (the game's last state) whose `gp`-th run that counts is `r` (the *planted run*), the proof of `Carries` relates a
run of the game on a table `ω₁` to a run of the middle game on draws `x`. This file states that relation.

* **The shift** (`shiftOf`). An honest sender's hand-off stream to the least honest signer of a label of the planted run is shifted
  by the change of what the sender hands off, so that what it sends is the same in both runs.
* **The states** (`Beside`). The simulator's state in the middle game is the game's state, its table of `G` is empty, and the bare
  layer's keys and records are what the simulator made of them: the keys named at the first take under the planted run, and one
  record for each of the first `n` lanes taken under it, with the values of the hand-off of that number.
* **The link** (`Linked`). What the proof of each move needs of the two tables: they agree outside the planted run; in the
  planted run each move of a process gives the same answer and state on both; the helpers' keys have the same public part; the
  holders' key shares differ by the planted secret's share; the lanes handed off carry the draws; and the key is the planted one.
  `Carries` follows from these and the moves (`carries_of`); the bijection that gives them is built from Hides, Prepares and the
  key's moves. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-! ## Moves and processes -/

/-- The process that a move drives, if it drives one. -/
def Move.proc : Move p L → Option PId
  | .deal n _ | .take n _ _ | .send n | .shown n _ | .echo n | .pass n | .lists n _ | .sealed n _ | .toss n => some n
  | _ => none
/-- The run of a process. -/
def State.procRun (s : State p L) : PId → Option (Run p)
  | .inl n => (s.batches[n]?).map (·.run)
  | .inr n => (s.keys[n]?).map (·.run)

/-! ## The draws as the bare layer reads them -/

section Draws
variable (expandA : Rho → Mat) {n : ℕ}
/-- The key that the middle game plants. -/
def Draws.pk (x : Draws p L n) : (Rho × Mat) × Vec 6 Fq := ((x.2.1, expandA x.2.1), image (expandA x.2.1) x.2.2.1.secret)
/-- The values of the `k`-th hand-off in the bare layer's order (zero past `n`). -/
def drawAt (x : Draws p L n) (k : ℕ) : Bare.Draw := if h : k < n then toBareDraw (x.2.2.2.2 ⟨k, h⟩) else (0, 0, 0)
/-- The whole value that the bare layer hands off for attempt `a` as its `k`-th hand-off, with the holders' keys `K`. -/
def bareTotal (x : Draws p L n) (K : Fin p.N → Fin L.ℓ → L.F) (a : Name p) (k : ℕ) : Layer.Share L p.N :=
  let A := expandA x.2.1
  let d := (a.pub.map (·.2)).getD 0
  let dr := drawAt x k
  let xx := scaled A dr.1 (image A dr.2.2) dr.2.1
  let E := Layer.packE (digits d (rounded d xx dr.2.1))
  (dr.1, xx, E, Layer.packMask (modq dr.2.2.1), fun i => Layer.dot L (K i) (L.pack (E, dr.1, xx)))
end Draws

/-- A share with its tags kept at the signers `S` alone. -/
def onSigners {N : ℕ} (S : Finset (Fin N)) (v : Layer.Share L N) : Layer.Share L N :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, fun i => if i ∈ S then v.2.2.2.2 i else 0)

/-! ## The shift of the hand-off's streams -/

section Shift
variable (expandA : Rho → Mat) (sl : Key.Slots L)
/-- What honest sender `a` hands off for group `g` of a label before its streams, in the state `s`: its points of the group's
outputs and its tags, as the game's hand-off computes them. -/
def sentShare (ω : Table p L) (s : State p L) (lab : Label p) (g : ℕ) (a : Fin p.M) : Layer.Share L p.N :=
  match s.member lab.rid a with
  | some x => match x.signAt expandA ω x.view, helperKey expandA sl ω s a x.run with
    | .pass outs, some key => if h : g < x.task.val then
        (fun o : Circuit.Out p.κ Fq => ((o.xi, o.x, Layer.packE o.e, Layer.packMask (fun i => (o.m i).value), fun i =>
          if i ∈ lab.req.signers then Layer.dot L (fun e => sl.elt (key.levels lab.req.level i e))
            (L.pack (Layer.packE o.e, o.xi, o.x)) else 0) : Layer.Share L p.N)) (outs ⟨g, h⟩)
      else 0
    | _, _ => 0
  | none => 0
/-- The shift of the stream from honest sender `a` to signer `j` for group `g` of a label: for a label of the planted run and the
least honest signer, the change of what the sender hands off between the table `ω₁` and the simulator's table; else none. -/
def shiftOf (gp : ℕ) {n : ℕ} (π : State p L) (ω₁ : Table p L) (x : Draws p L n) (lab : Label p) (g : ℕ) (a : Fin p.M)
    (j : Fin p.N) : Layer.Share L p.N :=
  if π.born[gp]? = some lab.rid.run ∧ a ∉ p.Ch ∧ (lab.req.signers \ p.Cs).min = (j : WithTop (Fin p.N)) then
    sentShare expandA sl ω₁ π lab g a - sentShare expandA sl x.1 π lab g a
  else 0
end Shift

/-! ## The states -/

section Beside
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The keys that the simulator names to the bare layer in the run `r`: the honest holders' from the draws, and the corrupt
holders' as the helpers hold them in the simulator's own run, at 0. -/
def namedK {n : ℕ} (x : Draws p L n) (s : State p L) (r : Run p) : Fin p.N → Fin L.ℓ → L.F := fun i =>
  if i ∈ p.Cs then heldKey expandA sl x.1 s r (p.levels.headD p.κ) i 0 else x.2.2.2.1 i
/-- The record that the bare layer keeps of attempt `a`, handed off as its `k`-th, with the keys `K`, beside the game's state `s`
(all but the replies of round 3, which the bare layer records only when it answers). -/
def bareRec {n : ℕ} (x : Draws p L n) (K : Fin p.N → Fin L.ℓ → L.F) (s : State p L) (a : Name p) (k : ℕ)
    (v3 : Fin p.N → Option (Vec 5 Fq × Vec 6 Fq)) : Layer.NonceRec L p.N :=
  ⟨(a.pub.map (·.2)).getD 0, a.1.req.signers,
    Bare.handShares a.1.req.signers p.Cs (bareTotal expandA x K a k) (fun _ => 0) 0, s.msg1 a, s.e2 a, v3⟩
/-- **The states beside each other.** The simulator's state is the game's, its table of `G` is empty, and the bare layer holds
the keys and records that the simulator made: once a label of the planted run is taken, the named keys; for each of the first `n`
lanes taken under the planted run, in order, a record with the hand-off of that number. -/
structure Beside {n : ℕ} (gp : ℕ) (x : Draws p L n) (s : State p L) (w : MidState p L) : Prop where
  sim : w.1.s = s
  cache : w.1.gcache = fun _ => none
  asked : w.1.asked = w.2.count
  keyed : w.1.keyed = w.2.K.isSome
  named : w.2.K.isSome ↔ ∃ r, s.born[gp]? = some r ∧ ∃ y ∈ s.takes, y.2.1.rid.run = r
  K : ∀ K r, w.2.K = some K → s.born[gp]? = some r → K = namedK expandA sl x s r
  count : w.2.count = (s.born[gp]?.map fun r => min n (s.lanes r).length).getD 0
  recs : ∀ a, w.2.nonces a = ((s.born[gp]?).bind fun r => (((s.lanes r).take n).idxOf? a).bind fun k =>
    w.2.K.map fun K => bareRec expandA x K s a k ((w.2.nonces a).elim (fun _ => none) (·.v3)))
  v3 : ∀ a rec j, w.2.nonces a = some rec → (rec.v3 j).isSome → (s.v3 a j).isSome
end Beside

/-! ## The link -/

section Link
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- **The link** of the table `ω₁` and the draws `x` in the cell `π` with planted run number `gp`. -/
structure Linked (gp n : ℕ) (π : State p L) (ω₁ : Table p L) (x : Draws p L n) : Prop where
  /-- The cell has its planted run. -/
  run : ∃ r, π.born[gp]? = some r
  /-- Outside the planted run the tables agree. -/
  agree : ∀ r, π.born[gp]? ≠ some r → Table.Agree r ω₁ x.1
  /-- In the planted run, each move of a process gives the same answer and state on both tables, with the planting on the
  simulator's. -/
  procs : ∀ r s mv n', π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → mv.proc = some n' →
    s.procRun n' = some r →
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (fun _ _ _ _ v => v) ω₁ mv s)
      (answerWith (Q := Empty) (R := fun _ => Unit) H expandA sl (planting gp (x.pk expandA) x.1) x.1 mv s)
  /-- The helpers' keys of the planted run have one public part on both tables. -/
  helperPub : ∀ r s j, π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π →
    (helperKey expandA sl ω₁ s j r).map (fun o => (o.rho, o.t)) = (helperKey expandA sl x.1 s j r).map (fun o => (o.rho, o.t))
  /-- A signing batch of the planted run passes on both tables alike, with the same public part of each group. -/
  passes : ∀ r s (n' : ℕ) (y : Proc p p.κ), π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π →
    s.batches[n']? = some y → y.run = r →
    ((∃ outs, y.signAt expandA ω₁ y.view = .pass outs) ↔ ∃ outs, y.signAt expandA x.1 y.view = .pass outs) ∧
    ∀ outs₁ outs₂, y.signAt expandA ω₁ y.view = .pass outs₁ → y.signAt expandA x.1 y.view = .pass outs₂ →
      ∀ g, pubOf (outs₁ g) = pubOf (outs₂ g)
  /-- The holders' keys of the planted run: the same public part (the planted key), and shares that differ by the planted
  secret's share less the simulator's own. -/
  holders : ∀ r s i, π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π →
    (holderKey expandA sl ω₁ s i r).map (·.2) = (holderKey expandA sl x.1 s i r).map (·.2) ∧
    ((∃ y ∈ s.takes, y.2.1.rid.run = r) → ∀ k₁ k₂ pub₁ pub₂, holderKey expandA sl ω₁ s i r = some (k₁, pub₁) →
      holderKey expandA sl x.1 s i r = some (k₂, pub₂) → pub₁ = ((x.pk expandA).1.1, (x.pk expandA).2) ∧
      k₁ = k₂ + Bare.vanishing p.Cs' (Layer.point i) •
        ((modq x.2.2.1.secret.1, fun i' => Layer.sigma L (expandA x.2.1) x.2.2.1.secret (namedK expandA sl x s r i')) -
          ownSecret expandA sl x.1 s r))
  /-- Each lane handed off carries its draw: the change of what the senders hand off, read at the lane, is the bare layer's whole
  value (its tags at the signers) less the lane's own value in the simulator's run, at every state on the way to the cell. -/
  lanes : ∀ r s k a, π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → k < n →
    (s.lanes r)[k]? = some a →
    Deal.handoffHeld a.1.req.senders (fun b => if b ∈ p.Ch then 0 else
        sentShare expandA sl ω₁ π a.1 a.2.1 b - sentShare expandA sl x.1 π a.1 a.2.1 b) a.2.2 =
      onSigners a.1.req.signers (bareTotal expandA x (namedK expandA sl x s r) a k) - laneVal expandA sl x.1 s a
  /-- The honest holders' own keys of the planted run: the draw's less the gap between what the simulator's helpers hold and the
  holder's own key (the coordinator can move an honest holder's dealing by a polynomial that is zero at the seeds, which the test
  of form lets pass), once a label of the run is taken. -/
  keys : ∀ r s i l, π.born[gp]? = some r → Reached H expandA sl ω₁ s → Later H expandA sl ω₁ s π → i ∉ p.Cs → l ∈ p.levels →
    (∃ y ∈ s.takes, y.2.1.rid.run = r) →
    ω₁.key r i = x.2.2.2.1 i - (heldKey expandA sl x.1 s r l i 0 - x.1.key r i)
  /-- The cell takes at most `n` lanes under the planted run. -/
  few : ∀ r, π.born[gp]? = some r → (π.lanes r).length ≤ n
  /-- The planted run's key is the planted key. -/
  keyIs : ∀ r, π.born[gp]? = some r → keyOf expandA ω₁ π r = x.pk expandA
end Link
end GyreHelped.Engine
