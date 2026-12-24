import Moulin.IdealSigner.Statement.Box
import MoulinTracked.Signer.Statement.Kit
/-! # The ideal signer, for any kit

The game is that of `Moulin.IdealSigner`, whose header says what the signer holds and shows, with two changes. A block comes from the
kit's source, in two calls: `draw` shows the public part of a new block, and `block` draws the secret part and makes the attempts. The cap on
blocks counts each block that is drawn, whether or not it is made. All blocks have the kit's row. -/
noncomputable section
namespace MoulinTracked.Signer
open Common Moulin Classical Function
open IdealSigner (Oracle Caps Run Stage Attempt wide Output ValidKey Fresh)
variable [K : Kit]

/-- Run 0 is the key generation, and later runs are resharings. `draw` names a new block. `block` names the other parties' shares `a` of each nonce. `commit` names the formatted message, the other parties' packed
parts of `w` and its public part. -/
inductive Call
  | oracle (z : Oracle)
  | mask (run : ℕ) (sid : Dig) | seed (run : ℕ) | sums (run : ℕ) | publish
  | draw (no : ℕ) | block (no : ℕ) (a : Slot → Vec 5 Fp × Vec 6 Fp)
  | commit (no : ℕ) (j : Slot) (msg : Bytes) (rest : Fin 768 → Fp) (pub : Digits)
  | test (no : ℕ) (j : Slot) (c : Poly) | release (no : ℕ) (j : Slot)
/-- In order: `s₁` less a wide mask; the late seed; the masked sums; the test bits with the masked `t`; the public part of a block; the rounding
residues of the honest party; its part of `w`; `v`; and its part of `z` if `b = 1`. -/
abbrev Call.Reply : Call → Type
  | oracle z => z.Answer
  | mask .. => Option (Vec 5 ℤ) | seed _ => Option LateSeed | sums _ => Option (Fin 21 → ℤ)
  | publish => Option ((Bool × Bool) × Vec 6 Fp)
  | draw _ => Option K.Pub | block .. => Option (Slot → Pair) | commit .. => Option (Vec 6 Fq) | test .. => Option Fp
  | release .. => Option (Option (Vec 5 Fq))
def Call.isOracle : Call → Bool | oracle _ => true | _ => false

/-! ## State -/
/-- `key` is set once the key is published and kept, `log` lists each message with its `μ`, and `drawn` the public parts. -/
structure State where
  (runs : List (ℕ × Run)) (published : Bool) (key : Option (PK × Vec 6 Fq))
  (blocks : List (ℕ × (Slot → Attempt))) (log : List (Bytes × Bytes)) (drawn : List (ℕ × K.Pub))
namespace State
def empty : State := ⟨[], false, none, [], [], []⟩
def setRun (σ : State) (n : ℕ) (x : Run) : State := { σ with runs := σ.runs.map fun b => if b.1 = n then (n, x) else b }
def attempt (σ : State) (no : ℕ) (j : Slot) : Option Attempt := (σ.blocks.lookup no).map (· j)
def setAttempt (σ : State) (no : ℕ) (j : Slot) (τ : Attempt) : State :=
  { σ with blocks := σ.blocks.map fun b => if b.1 = no then (no, update b.2 j τ) else b }
/-- A run may start under a new number, within the cap, and a resharing only on a kept key. -/
def Starts (σ : State) (C : Caps) (n : ℕ) : Prop :=
  σ.runs.lookup n = none ∧ σ.runs.length ≤ C.resharings ∧ (n = 0 ∨ σ.key.isSome)
/-- A block may be drawn under a new number, within the cap, on a kept key. -/
def Draws (σ : State) (C : Caps) (no : ℕ) : Prop := σ.key.isSome ∧ σ.drawn.lookup no = none ∧ σ.drawn.length < C.blocks
/-- It may be made once, within the cap, on a kept key. -/
def Makes (σ : State) (C : Caps) (no : ℕ) : Prop := σ.key.isSome ∧ σ.blocks.lookup no = none ∧ σ.blocks.length < C.blocks
end State

/-! ## The signer's answers -/
variable (C : Caps) (s : Pair)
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
  | .draw no, σ => if σ.Draws C no then do
      let p ← sample (unif K.Pub); pure (some p, { σ with drawn := σ.drawn ++ [(no, p)] })
    else pure (none, σ)
  | .block no a, σ => match σ.drawn.lookup no with
    | some p => if σ.Makes C no then do
        let (β, u) ← sample (unif (K.Sec × (Slot → Coin × Fp))); let d ← sample (each K.m fun _ => dither K.d₁ K.d₂)
        let τ (j : Slot) := Attempt.make K.size (K.source.nonce p β j) (noise (u j).1) (u j).2 (a j) (d j)
        pure (some fun j => (τ j).e, { σ with blocks := σ.blocks ++ [(no, τ)] })
      else pure (none, σ)
    | none => pure (none, σ)
  | .commit no j msg rest pub, σ => match σ.key, σ.attempt no j with
    | some (pk, _), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let w := pk.A.app τ.y.1 + τ.y.2
        let mu ← digest (call <| Oracle.hash ·) pk msg
        let p ← pick (call <| Oracle.hash ·) pk.A mu (rounded w rest pub)
        pure (some w, { σ.setAttempt no j { τ with stage := .opened p } with log := (msg, mu) :: σ.log })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .test no j c, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } =>
      let v : Fp := linearForm c (cross row τ.x s) (gram row s) + τ.E + τ.r
      (some v, σ.setAttempt no j { τ with stage := .tested p c v })
    | _ => (none, σ)
  | .release no j, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c v, .. } => if p.c = c then
        (some (if Accepts row v τ.r then some (τ.y.1 + scale c (modq s.1)) else none),
          σ.setAttempt no j { τ with stage := .spent })
      else (none, σ)
    | _ => (none, σ)

/-! ## The game -/
/-- The verdict, for any way to call `H`. -/
def wins {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (new : Fresh) (o : Output) (σ : State) : Prog Q R Bool :=
  match σ.key with
  | none => pure false
  | some (pk, t) => do
    let forged ← o.forgery.elim (pure False) fun (msg, sig) => do
      let ok ← accepts hash 55 pk msg sig; let mu ← digest hash pk msg; pure (ok ∧ new.Holds σ.log msg mu)
    pure (decide (forged ∨ ∃ g ∈ o.guesses, ValidKey pk.A t g))
/-- The game against the ideal signer. The state holds the key beside the rest. -/
def game (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> answer C σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) new o σ.2
abbrev Adversary := Unit → Prog Call Call.Reply Output
end MoulinTracked.Signer
