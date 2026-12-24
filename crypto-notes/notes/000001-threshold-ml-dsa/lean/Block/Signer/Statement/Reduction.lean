import Moulin.IdealSigner.Statement.Reduction
import Block.Signer.Statement.Box
/-! # The two simulators

The first is the simulator of `Moulin.IdealSigner`: at each opening it draws 16 values of `H`, which fix `c`, then `(z, z')`, and sets `w = A z + z' - c t`.
It then runs the rule of centring once, and writes the 16 values at the points of this `w`, unless the opening repeats. The second serves the late game.
It draws `v` and the verdict `b` at the opening, and writes `H` only if `b = 1`. Each runs the adversary once. -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Function
open IdealSigner (Oracle Attempt wide Output ValidKey Table Code width Instance)
open MoulinTracked.Rejection (source18)

/-- The distribution of a lift to the integers of the honest party's nonce modulo `q`, given `x` and the residues, for an exact Gaussian dither in place of the parties' sampler. -/
def around (k : Params) (τ : Attempt) : PMF Pair := indep₂
  (fun i => gauss (width k.row.d₁) ((q * (k.lift₁ * τ.x.1 i + (-(k.lift₁ * τ.a.1 i)).val) + τ.e.1 i : ℤ) / Moulin.P))
  (fun i => gauss (width k.row.d₂) ((q * (k.lift₂ * τ.x.2 i + (-(k.lift₂ * τ.a.2 i)).val) + τ.e.2 i : ℤ) / Moulin.P))
variable (D : KeySet) (R : Rule) (C : Caps) (i : Instance) (sd₀ : LateSeed)
def simulate : (x : Call) → State × Table → Code (x.Reply × State × Table)
  | .oracle (.hash x), (σ, T) => (·, σ, T) <$> T.read x
  | .oracle (.expandA rho), u => if rho = i.1.1 then pure (i.1.2, u) else (·, u) <$> call (Sum.inr (Oracle.expandA rho))
  | .oracle (.weights sid sd), u => (·, u) <$> call (Sum.inr (Oracle.weights sid sd))
  | .mask n sid, (σ, T) => if σ.Starts C n then do
      pure (some (← sample (wide _)), { σ with runs := σ.runs ++ [(n, ⟨sid, none, false⟩)] }, T)
    else pure (none, σ, T)
  | .seed n, (σ, T) => match σ.runs.lookup n with
    | some ⟨sid, none, done⟩ => do
      let sd ← if n = 0 then pure sd₀ else sample (unif LateSeed)
      pure (some sd, σ.setRun n ⟨sid, some sd, done⟩, T)
    | _ => pure (none, σ, T)
  | .sums n, (σ, T) => match σ.runs.lookup n with
    | some ⟨sid, some sd, false⟩ => do pure (some (← sample (wide _)), σ.setRun n ⟨sid, some sd, true⟩, T)
    | _ => pure (none, σ, T)
  | .publish, (σ, T) => match σ.runs.lookup 0, σ.published with
    | some ⟨_, some _, _⟩, false => do
      let m ← sample (unif QuotientMask)
      pure (some ((true, true), fun c => ((i.2 c).val + q * (m c).val : ℕ)),
        { σ with published := true, key := some (.of i.1 i.2, i.2) }, T)
    | _, _ => pure (none, σ, T)
  | .coin no, (σ, T) => if σ.Draws D C no then do
      let p ← sample (unif Signs); pure (some p, { σ with coins := σ.coins ++ [(no, p)] }, T)
    else pure (none, σ, T)
  | .block no file a, (σ, T) => match σ.coins.lookup no with
    | some p => if σ.Makes D C no then do
        let (β, e) ← sample (unif (MoulinTracked.Lines.p18.Secret × (Slot → Vec 5 Fp × Vec 6 Fp)))
        let τ (j : Slot) : Attempt :=
          ⟨source18.nonce p β j, 0, 0, a j, (fun l => ((e j).1 l).valMinAbs, fun l => ((e j).2 l).valMinAbs), 0, .made⟩
        pure (some fun j => (τ j).e, σ.addBlock no file τ, T)
      else pure (none, σ, T)
    | none => pure (none, σ, T)
  | .commit no j msg rest pub, (σ, T) => match σ.key, σ.attempt no j with
    | some (pk, t), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let mu ← digest T.read pk msg; let o ← sample (unif (Fin 16 → Out))
        let c ← each 16 fun l => sampleInBall <$> T.read (take 48 (o l))
        let z ← sample (around no.2 τ)
        let w ← (firstPassing c).elim (sample (unif _)) fun l => pure (image pk.A z - scale (c l) t)
        let p := moved D R (σ.files no) pk.A (rounded w rest pub)
        let chosen := if Repeats D p then none else (firstPassing c).map fun l => ⟨ranked p l, take 48 (o l), c l⟩
        pure (some w, { σ.setAttempt no j { τ with y := (modq z.1, modq z.2), stage := .opened chosen } with
          log := (msg, mu) :: σ.log }, if Repeats D p then T else T.write (point p mu) o)
      else pure (none, σ, T)
    | _, _ => pure (none, σ, T)
  | .test no j c, (σ, T) => match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } => do
      let v ← sample (unif Fp); pure (some v, σ.setAttempt no j { τ with stage := .tested p c v }, T)
    | _ => pure (none, σ, T)
  | .release no j, (σ, T) => match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c v, .. } => if p.c = c then do
        let b ← sample (IdealSigner.coin (publicChance no.2 v))
        pure (some (if b then some τ.y.1 else none), σ.setAttempt no j { τ with stage := .spent }, T)
      else pure (none, σ, T)
    | _ => pure (none, σ, T)
/-- The values `v` and `b` that the second simulator has drawn ahead. -/
abbrev Verdicts := Name × Slot → Fp × Bool
/-- An attempt with `b = 1` opens as in the first simulator. One with `b = 0` shows a uniform `w`, reads `H` for its pick and
writes nothing. The calls `test` and `release` show the values `v` and `b` drawn at the opening, and all other calls go to the first simulator. -/
def simulateLate : (x : Call) → (State × Table) × Verdicts → Code (x.Reply × (State × Table) × Verdicts)
  | .commit no j msg rest pub, ((σ, T), V) => match σ.key, σ.attempt no j with
    | some (pk, _), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let v ← sample (unif Fp); let b ← sample (IdealSigner.coin (publicChance no.2 v))
        let y ← if b then simulate D R C i sd₀ (.commit no j msg rest pub) (σ, T) else do
          let mu ← digest T.read pk msg; let w ← sample (unif (Vec 6 Fq))
          let p ← pick D (moved D R (σ.files no) pk.A (rounded w rest pub)) T.read mu
          pure (some w, { σ.setAttempt no j { τ with stage := .opened p } with log := (msg, mu) :: σ.log }, T)
        pure (y.1, y.2, update V (no, j) (v, b))
      else pure (none, (σ, T), V)
    | _, _ => pure (none, (σ, T), V)
  | .test no j c, ((σ, T), V) => pure <| match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } => let v := (V (no, j)).1
      (some v, (σ.setAttempt no j { τ with stage := .tested p c v }, T), V)
    | _ => (none, (σ, T), V)
  | .release no j, ((σ, T), V) => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c _, .. } => if p.c = c then
        (some (if (V (no, j)).2 then some τ.y.1 else none), (σ.setAttempt no j { τ with stage := .spent }, T), V)
      else (none, (σ, T), V)
    | _ => (none, (σ, T), V)
  | x, (u, V) => (fun y => (y.1, y.2, V)) <$> simulate D R C i sd₀ x u

/-! ## Solvers -/
/-- A last step reads the adversary's output, the instance, the state and the written values. -/
abbrev Last (β : Type) := Output → Instance → State × Table → Code β
/-- The first simulator with a last step. It first draws a late seed for the key generation among those that give `ρ`. -/
def reduction {β : Type} (last : Last β) : Layer Unit Call.Reply Output Instance (fun _ : Bytes => Out) β where
  σ := (Instance × LateSeed) × State × Table
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first i := (fun sd => ((), (i, sd), State.empty, fun _ => none)) <$> sample (given (unif LateSeed) (·.rho = i.1.1))
  host x u := (fun y => (y.1, u.1, y.2)) <$> simulate D R C u.1.1 u.1.2 x u.2
  last o u := last o u.1.1 u.2
/-- The second simulator with a last step. -/
def lateReduction {β : Type} (last : Last β) : Layer Unit Call.Reply Output Instance (fun _ : Bytes => Out) β where
  σ := (Instance × LateSeed) × (State × Table) × Verdicts
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first i := (fun sd => ((), (i, sd), (State.empty, fun _ => none), fun _ => (0, false))) <$>
    sample (given (unif LateSeed) (·.rho = i.1.1))
  host x u := (fun y => (y.1, u.1, y.2)) <$> simulateLate D R C u.1.1 u.1.2 x u.2
  last o u := last o u.1.1 u.2.1
/-- A simulator's answer to an oracle call, as a function of the instance and the written values. -/
def reading (d : (Instance × LateSeed) × Table) : (x : Call) → Code x.Reply
  | .oracle (.hash y) => d.2.read y
  | .oracle (.expandA r) => if r = d.1.1.1.1 then pure d.1.1.1.2 else call (Sum.inr (Oracle.expandA r))
  | .oracle (.weights s w) => call (Sum.inr (Oracle.weights s w))
  | .mask .. | .seed _ | .sums _ | .publish | .coin _ | .block .. | .commit .. | .test .. | .release .. => pure none
/-- The forger hands on the adversary's message and signature. -/
def lastForgery : Last (Bytes × Sig) := fun o _ _ => pure (o.forgery.getD ([], ⟨[], 0, fun _ => false⟩))
/-- The finder of keys hands on the first valid guess. -/
def lastKey : Last Pair := fun o i _ => pure ((o.guesses.find? fun g => decide (ValidKey i.1.2 i.2 g)).getD 0)
/-- The distinguisher for MLWE says whether the adversary won against the first simulator. -/
def lastVerdict : Last Prop := fun o _ u => (· = true) <$> wins u.2.read .mu o u.1
/-- In the late game it says whether the adversary gave a valid key, or a valid signature whose point `μ ‖ w₁` was not written. -/
def lastUnwritten : Last Prop := fun o _ u => u.1.key.elim (pure False) fun (pk, t) => do
  let forged ← o.forgery.elim (pure False) fun (msg, sig) => do
    let ok ← accepts u.2.read 55 pk msg sig; let (mu, w₁, _) ← recompute u.2.read pk msg sig
    pure (ok ∧ u.2 (mu ++ w1Encode w₁) = none)
  pure (forged ∨ ∃ g ∈ o.guesses, ValidKey pk.A t g)
/-- The solver of SelfTargetMSIS hands on `μ`, the high bits that the verifier recomputes, and `z`. -/
def lastTarget : Last World.Target := fun o _ u => match u.1.key, o.forgery with
  | some (pk, _), some (msg, sig) => (fun x => (x.1, x.2.1, sig.z)) <$> recompute u.2.read pk msg sig
  | _, _ => pure ([], 0, 0)
end BlockSigner
