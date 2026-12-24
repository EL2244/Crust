import Common.Hops.Game
import Moulin.Statement.Size
import Moulin.Statement.Pick
import Moulin.Statement.Convert
/-! # The ideal signer

The ideal signer holds the key `s` and the values of one honest party `i₀`. Its caller plays everyone else: the other
parties, the coordinator and the adversary. It shows what the protocol opens once the MPC is taken as ideal:
what share conversion opens, the test bits with the masked `t`, and for each attempt the honest part of `w`, the masked value `v`, and the honest
part of `z` if the hidden test accepts. At each block it also shows the residues of the honest party's rounding, which only the second form of the written functionality shows.

* The key is drawn as in FIPS 204. `H`, ExpandA and the hash that gives the weights are independent random oracles.
* There is one key and one honest party, fixed at the start. Dithers come from the parties' sampler.
* A call out of order or past a cap gets no answer and changes nothing.
* The caller names the other parties' parts of each nonce and of each `w`, may ask for `v` on any challenge, and may leave an
  attempt at any point. The response is released only on the challenge of the true pick.
* The caller wins with a signature that the stock verifier accepts on a new message, or with any valid key. -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function

/-! ## Oracles and calls -/
inductive Oracle | hash (x : Bytes) | expandA (rho : Rho) | weights (sid : Dig) (sd : LateSeed)
abbrev Oracle.Answer : Oracle → Type | hash _ => Out | expandA _ => Mat | weights .. => Weights
def Oracle.law : (z : Oracle) → PMF z.Answer | hash _ => unif _ | expandA _ => unif _ | weights .. => unif _
/-- Caps on resharings, on blocks of four nonces and on attempts whose `w` is opened. -/
structure Caps where (resharings blocks attempts : ℕ)
/-- A block of four nonces is named by a number and by the size of the signer set that makes it. -/
abbrev BlockId := ℕ × Size
/-- Run 0 is the key generation, and later runs are resharings. `block` names the other parties' shares `a` of each nonce. `commit` names the formatted message, the other parties' packed
parts of `w` and its public part. -/
inductive Call
  | oracle (z : Oracle)
  | mask (run : ℕ) (sid : Dig) | seed (run : ℕ) | sums (run : ℕ) | publish
  | block (no : BlockId) (a : Fin 4 → Vec 5 Fp × Vec 6 Fp)
  | commit (no : BlockId) (j : Fin 4) (msg : Bytes) (rest : Fin 768 → Fp) (pub : Digits)
  | test (no : BlockId) (j : Fin 4) (c : Poly) | release (no : BlockId) (j : Fin 4)
/-- In order: `s₁` less a wide mask; the late seed; the masked sums; the test bits with the masked `t`; the rounding
residues of the honest party; its part of `w`; `v`; and its part of `z` if `b = 1`. -/
abbrev Call.Reply : Call → Type
  | oracle z => z.Answer
  | mask .. => Option (Vec 5 ℤ) | seed _ => Option LateSeed | sums _ => Option (Fin 21 → ℤ)
  | publish => Option ((Bool × Bool) × Vec 6 Fp)
  | block .. => Option (Fin 4 → Pair) | commit .. => Option (Vec 6 Fq) | test .. => Option Fp
  | release .. => Option (Option (Vec 5 Fq))
def Call.isOracle : Call → Bool | oracle _ => true | _ => false

/-! ## State -/
/-- What a run of share conversion has shown so far. -/
structure Run where (sid : Dig) (sd : Option LateSeed) (done : Bool)
inductive Stage | made | opened (pick : Option Pick) | tested (pick : Option Pick) (c : Poly) (v : Fp) | spent
/-- One attempt: the nonce `x`, the noise `E`, the mask `r`, the others' shares `a`, the residues `e` of the honest party's
rounding, and its nonce `(y, y')` modulo `q`. -/
structure Attempt where
  (x : Pair) (E : ℕ) (r : Fp) (a : Vec 5 Fp × Vec 6 Fp) (e : Pair) (y : Vec 5 Fq × Vec 6 Fq) (stage : Stage)
/-- `key` is set once the key is published and kept, and `log` lists each message with its `μ`. -/
structure State where
  (runs : List (ℕ × Run)) (published : Bool) (key : Option (PK × Vec 6 Fq))
  (blocks : List (BlockId × (Fin 4 → Attempt))) (log : List (Bytes × Bytes))
namespace State
def empty : State := ⟨[], false, none, [], []⟩
def setRun (σ : State) (n : ℕ) (x : Run) : State := { σ with runs := σ.runs.map fun b => if b.1 = n then (n, x) else b }
def attempt (σ : State) (no : BlockId) (j : Fin 4) : Option Attempt := (σ.blocks.lookup no).map (· j)
def setAttempt (σ : State) (no : BlockId) (j : Fin 4) (τ : Attempt) : State :=
  { σ with blocks := σ.blocks.map fun b => if b.1 = no then (no, update b.2 j τ) else b }
/-- A run may start under a new number, within the cap, and a resharing only on a kept key. -/
def Starts (σ : State) (C : Caps) (n : ℕ) : Prop :=
  σ.runs.lookup n = none ∧ σ.runs.length ≤ C.resharings ∧ (n = 0 ∨ σ.key.isSome)
/-- A block may be made under a new number, within the cap, on a kept key. -/
def Makes (σ : State) (C : Caps) (no : BlockId) : Prop := σ.key.isSome ∧ σ.blocks.lookup no = none ∧ σ.blocks.length < C.blocks
end State

/-! ## The signer's answers -/
/-- A vector of wide masks. They are exact Gaussians here, and `Statement/Masks` charges the parties' sampler. -/
def wide (n : ℕ) : PMF (Fin n → ℤ) := each n fun _ => gauss wideWidth
/-- The honest party's attempt: its share of the nonce is `x - a`, which it lifts to `q` with the dither `d`. -/
def Attempt.make (k : Size) (x : Pair) (E : ℕ) (r : Fp) (a : Vec 5 Fp × Vec 6 Fp) (d : Pair) : Attempt :=
  let share := modP x - a
  ⟨x, E, r, a, (fun i => residue k.lift₁ (share.1 i) (d.1 i), fun i => residue k.lift₂ (share.2 i) (d.2 i)),
    (liftVec k.lift₁ share.1 d.1, liftVec k.lift₂ share.2 d.2), .made⟩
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
  | .block no a, σ => if σ.Makes C no then do
      let (β, u) ← sample (unif (Block × (Fin 4 → Coin × Fp))); let d ← sample (each 4 fun _ => no.2.dither)
      let τ (j : Fin 4) := Attempt.make no.2 (β.nonce j) (u j).1.E (u j).2 (a j) (d j)
      pure (some fun j => (τ j).e, { σ with blocks := σ.blocks ++ [(no, τ)] })
    else pure (none, σ)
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
      let v : Fp := linearForm c (cross no.2.row τ.x s) (gram no.2.row s) + τ.E + τ.r
      (some v, σ.setAttempt no j { τ with stage := .tested p c v })
    | _ => (none, σ)
  | .release no j, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c v, .. } => if p.c = c then
        (some (if Accepts no.2.row v τ.r then some (τ.y.1 + scale c (modq s.1)) else none),
          σ.setAttempt no j { τ with stage := .spent })
      else (none, σ)
    | _ => (none, σ)

/-! ## The game -/
/-- A formatted message with a decoded signature, and guesses of the key. -/
structure Output where (forgery : Option (Bytes × Sig)) (guesses : List Pair)
/-- A valid key: both parts lie in `[-4, 4]` and `A s₁ + s₂ = t`. -/
def ValidKey (A : Mat) (t : Vec 6 Fq) (g : Pair) : Prop := (size g.1 ≤ 4 ∧ size g.2 ≤ 4) ∧ image A g = t
/-- What counts as new: the message was never committed to, or not even its `μ` was. -/
inductive Fresh | message | mu
def Fresh.Holds : Fresh → List (Bytes × Bytes) → Bytes → Bytes → Prop
  | .message, log, msg, _ => msg ∉ log.map Prod.fst
  | .mu, log, _, m => m ∉ log.map Prod.snd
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
end Moulin.IdealSigner
