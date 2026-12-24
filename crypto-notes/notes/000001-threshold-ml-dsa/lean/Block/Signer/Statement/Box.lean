import Moulin.IdealSigner.Statement.Box
import Block.Signer.Statement.Pick
/-! # The ideal signer for blocks, and its two games

This is the functionality of section 5 of `proofs/block-sessions.md`. Key generation and share conversion are those of `Moulin.IdealSigner`, whose header says
what the signer holds and shows. `coin` shows the public signs of a new block, and `block` takes the file, draws the secret signs and makes the
238 attempts. A block keeps the parameter set in its name. The cap of a set counts its coins, also those whose block is never made.

The caller gets more than in the written functionality in four places: a caller past a cap is refused and plays on, no attempt is void, `block` shows the rounding residues of the honest
party, and `test` takes any polynomial. It gets less in two: `coin` needs a kept key, where that section admits it at any time, and the caller names
the other parties' shares of the nonces at `block`, and not at each opening. As in section 8 of `specs/moulin-signing.md`, it cannot rush: it names the message and the other
parties' parts of `w` in the call that shows the honest part, and the proof rests on this order.

In the signing game a message is closed once it was given to `commit`. In the late game it is closed only once a response on it was released. The
limits in the header of `Moulin.IdealSigner.Statement.Released` hold here too. So `b` and the response come in one reply, the cap on attempts counts the
openings of all messages, and no call models an approval, a threshold or a count of signers. -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Run Stage Attempt wide Output ValidKey Fresh)
open MoulinTracked.Rejection (source18)

/-- The public signs of a block. -/
abbrev Signs := MoulinTracked.Lines.p18.Public
/-- The attempts of a block. -/
abbrev Slot := Fin 238
/-- A block is named by a number and its parameter set. -/
abbrev Name := ℕ × Params
/-- Caps on resharings, on attempts whose `w` is opened, and on the coins of each parameter set. -/
structure Caps where (resharings attempts : ℕ) (coins : Params → ℕ)
/-- `n_b`, the sum of the caps on coins. -/
def Caps.blocks (C : Caps) (D : KeySet) : ℕ := ∑ k ∈ D.sets, C.coins k
/-- Run 0 is the key generation, and later runs are resharings. `block` names the file and the other parties' shares `a` of each nonce.
`commit` names the formatted message, the other parties' packed parts of `w` and its public part. -/
inductive Call
  | oracle (z : Oracle)
  | mask (run : ℕ) (sid : Dig) | seed (run : ℕ) | sums (run : ℕ) | publish
  | coin (no : Name) | block (no : Name) (file : Bytes) (a : Slot → Vec 5 Fp × Vec 6 Fp)
  | commit (no : Name) (j : Slot) (msg : Bytes) (rest : Fin 768 → Fp) (pub : Digits)
  | test (no : Name) (j : Slot) (c : Poly) | release (no : Name) (j : Slot)
/-- In order: `s₁` less a wide mask; the late seed; the masked sums; the test bits with the masked `t`; the public signs; the rounding
residues of the honest party; its part of `w`; `v`; and its part of `z` if `b = 1`. -/
abbrev Call.Reply : Call → Type
  | oracle z => z.Answer
  | mask .. => Option (Vec 5 ℤ) | seed _ => Option LateSeed | sums _ => Option (Fin 21 → ℤ)
  | publish => Option ((Bool × Bool) × Vec 6 Fp)
  | coin _ => Option Signs | block .. => Option (Slot → Pair) | commit .. => Option (Vec 6 Fq) | test .. => Option Fp
  | release .. => Option (Option (Vec 5 Fq))
def Call.isOracle : Call → Bool | oracle _ => true | _ => false

/-! ## State -/
/-- `key` is set once the key is published and kept, and `log` lists each message with its `μ`. -/
structure State where
  (runs : List (ℕ × Run)) (published : Bool) (key : Option (PK × Vec 6 Fq)) (blocks : List (Name × (Slot → Attempt)))
  (log : List (Bytes × Bytes)) (coins : List (Name × Signs)) (files : Name → Bytes)
namespace State
def empty : State := ⟨[], false, none, [], [], [], fun _ => []⟩
def setRun (σ : State) (n : ℕ) (x : Run) : State := { σ with runs := σ.runs.map fun b => if b.1 = n then (n, x) else b }
def attempt (σ : State) (no : Name) (j : Slot) : Option Attempt := (σ.blocks.lookup no).map (· j)
def setAttempt (σ : State) (no : Name) (j : Slot) (τ : Attempt) : State :=
  { σ with blocks := σ.blocks.map fun b => if b.1 = no then (no, update b.2 j τ) else b }
def addBlock (σ : State) (no : Name) (file : Bytes) (τ : Slot → Attempt) : State :=
  { σ with blocks := σ.blocks ++ [(no, τ)], files := update σ.files no file }
/-- A run may start under a new number, within the cap, and a resharing only on a kept key. -/
def Starts (σ : State) (C : Caps) (n : ℕ) : Prop :=
  σ.runs.lookup n = none ∧ σ.runs.length ≤ C.resharings ∧ (n = 0 ∨ σ.key.isSome)
/-- A coin may be drawn on a kept key, under a new name, for a set that the key meets and within the cap of this set. -/
def Draws (σ : State) (D : KeySet) (C : Caps) (no : Name) : Prop :=
  σ.key.isSome ∧ σ.coins.lookup no = none ∧ no.2 ∈ D.sets ∧ σ.coins.countP (·.1.2 = no.2) < C.coins no.2
/-- Its block may be made once. The count never binds, since each block has a coin. -/
def Makes (σ : State) (D : KeySet) (C : Caps) (no : Name) : Prop :=
  σ.key.isSome ∧ σ.blocks.lookup no = none ∧ σ.blocks.length < C.blocks D
end State

/-! ## The signer's answers -/
/-- The honest party's attempt: its share of the nonce is `x - a`, which it lifts to `q` with the dither `d`. -/
def Params.attempt (k : Params) (x : Pair) (E : ℕ) (r : Fp) (a : Vec 5 Fp × Vec 6 Fp) (d : Pair) : Attempt :=
  let share := modP x - a
  ⟨x, E, r, a, (fun i => residue k.lift₁ (share.1 i) (d.1 i), fun i => residue k.lift₂ (share.2 i) (d.2 i)),
    (liftVec k.lift₁ share.1 d.1, liftVec k.lift₂ share.2 d.2), .made⟩
variable (D : KeySet) (R : Rule) (C : Caps) (s : Pair)
def answer : (x : Call) → State → Prog Oracle Oracle.Answer (x.Reply × State)
  | .oracle z, σ => (·, σ) <$> call z
  | .mask n sid, σ => if σ.Starts C n then do
      pure (some (s.1 - (← sample (wide _))), { σ with runs := σ.runs ++ [(n, ⟨sid, none, false⟩)] })
    else pure (none, σ)
  | .seed n, σ => match σ.runs.lookup n with
    | some ⟨sid, none, done⟩ => do let sd ← sample (unif LateSeed); pure (some sd, σ.setRun n ⟨sid, some sd, done⟩)
    | _ => pure (none, σ)
  | .sums n, σ => match σ.runs.lookup n with
    | some ⟨sid, some sd, false⟩ => do
      let g ← call (Oracle.weights sid sd)
      pure (some (weigh g s.1 + (← sample (wide _))), σ.setRun n ⟨sid, some sd, true⟩)
    | _ => pure (none, σ)
  | .publish, σ => match σ.runs.lookup 0, σ.published with
    | some ⟨_, some sd, _⟩, false => do
      let A ← call (Oracle.expandA sd.rho); let t' := maskedImage A s (← sample (unif QuotientMask))
      pure (some (testBits s, t'), { σ with
        published := true
        key := if Kept (testBits s) t' then some (.of (sd.rho, A) (reduceQ t'), reduceQ t') else none })
    | _, _ => pure (none, σ)
  | .coin no, σ => if σ.Draws D C no then do
      let p ← sample (unif Signs); pure (some p, { σ with coins := σ.coins ++ [(no, p)] })
    else pure (none, σ)
  | .block no file a, σ => match σ.coins.lookup no with
    | some p => if σ.Makes D C no then do
        let (β, u) ← sample (unif (MoulinTracked.Lines.p18.Secret × (Slot → Coin × Fp)))
        let d ← sample (each 238 fun _ => dither no.2.row.d₁ no.2.row.d₂)
        let τ (j : Slot) := no.2.attempt (source18.nonce p β j) (noise (u j).1) (u j).2 (a j) (d j)
        pure (some fun j => (τ j).e, σ.addBlock no file τ)
      else pure (none, σ)
    | none => pure (none, σ)
  | .commit no j msg rest pub, σ => match σ.key, σ.attempt no j with
    | some (pk, _), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let w := pk.A.app τ.y.1 + τ.y.2
        let mu ← digest (call <| Oracle.hash ·) pk msg
        let p ← pick D (moved D R (σ.files no) pk.A (rounded w rest pub)) (call <| Oracle.hash ·) mu
        pure (some w, { σ.setAttempt no j { τ with stage := .opened p } with log := (msg, mu) :: σ.log })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .test no j c, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } =>
      let v : Fp := linearForm c (cross no.2.row τ.x s) (gram no.2.row s) + τ.E + τ.r
      (some v, σ.setAttempt no j { τ with stage := .tested p c v })
    | _ => (none, σ)
  | .release no j, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c v, .. } => if p.c = c then
        (some (if Accepts no.2.row v τ.r then some (τ.y.1 + scale c (modq s.1)) else none),
          σ.setAttempt no j { τ with stage := .spent })
      else (none, σ)
    | _ => (none, σ)

/-! ## The games -/
/-- The verdict, for any way to call `H`. -/
def wins {Q : Type} {V : Q → Type} (hash : Bytes → Prog Q V Out) (new : Fresh) (o : Output) (σ : State) : Prog Q V Bool :=
  match σ.key with
  | none => pure false
  | some (pk, t) => do
    let forged ← o.forgery.elim (pure False) fun (msg, sig) => do
      let ok ← accepts hash 55 pk msg sig; let mu ← digest hash pk msg; pure (ok ∧ new.Holds σ.log msg mu)
    pure (decide (forged ∨ ∃ g ∈ o.guesses, ValidKey pk.A t g))
/-- The signing game. The state holds the key beside the rest. -/
def game (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answer D R C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) new o σ.2
/-- The message with its `μ` for each opened attempt, and those for which a response was released. -/
structure Book where (opened : Name × Slot → Option (Bytes × Bytes)) (released : List (Bytes × Bytes))
def Book.empty : Book := ⟨fun _ => none, []⟩
/-- What a call and its reply add, where `last` is the newest entry of the signer's log. -/
def Book.note (B : Book) (last : Option (Bytes × Bytes)) : (x : Call) → x.Reply → Book
  | .commit no j .., some _ => { B with opened := update B.opened (no, j) last }
  | .release no j, some (some _) => { B with released := (B.opened (no, j)).toList ++ B.released }
  | _, _ => B
/-- The late game, in which the released messages stand in place of the log. -/
def lateGame (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note y.2.log.head? x y.1)) <$> answer D R C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o { σ.2.1 with log := σ.2.2.released }
abbrev Adversary := Unit → Prog Call Call.Reply Output
end BlockSigner
