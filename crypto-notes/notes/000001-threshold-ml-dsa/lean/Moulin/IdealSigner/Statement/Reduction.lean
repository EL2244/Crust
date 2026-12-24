import Moulin.IdealSigner.Statement.Box
/-! # The reduction: the ideal signer from the public key alone

The simulator gets `ρ`, `A` and `t`, and answers each call of the adversary with no key. It runs the adversary once. What share
conversion opens becomes plain Gaussian noise. At each commitment the simulator draws the values of `H` at the 16 ranked
points first, which fixes `c`, then draws `(z, z')` around a fresh nonce and sets `w = A z + z' - c t`. It accepts with the public
probability `p₀(v)`. It keeps the values that it wrote in a table, passes all other calls of `H` to the problem's oracle,
and keeps the other two oracles as its own. Four last steps turn it into four solvers. -/
noncomputable section
namespace Moulin.IdealSigner
open Common Classical Function

/-- The values of `H` that the simulator has written. -/
abbrev Table := Bytes → Option Out
def Table.write (T : Table) (x : Fin 16 → Bytes) (o : Fin 16 → Out) : Table :=
  (List.finRange 16).foldl (fun T j => update T (x j) (some (o j))) T
/-- The simulator's code calls the problem's `H` or an oracle of its own. -/
abbrev Code := Prog (Bytes ⊕ Oracle) (Two (fun _ => Out) Oracle.Answer)
/-- `H` as the adversary sees it. -/
def Table.read (T : Table) (x : Bytes) : Code Out := (T x).elim (call (Sum.inl x)) pure
/-- A coin that shows true with probability `p`. -/
def coin (p : ℝ) : PMF Bool := PMF.ofFintype (fun b => if b then min (.ofReal p) 1 else 1 - min (.ofReal p) 1) (by
  simp [add_tsub_cancel_of_le (min_le_right (ENNReal.ofReal p) 1)])
/-- The deviation of a dither after the division by `P`. -/
def width (d : ℕ × ℕ) : ℝ := Sampler.spread 13.2 (Sampler.weights d.1 d.2) / P
/-- The distribution of a lift to the integers of the honest party's nonce modulo `q`, given `x` and the residues, for an exact Gaussian dither in place of the parties' sampler. -/
def Attempt.around (τ : Attempt) (k : Size) : PMF Pair := indep₂
  (fun i => gauss (width k.row.d₁) ((q * (k.lift₁ * τ.x.1 i + (-(k.lift₁ * τ.a.1 i)).val) + τ.e.1 i : ℤ) / P))
  (fun i => gauss (width k.row.d₂) ((q * (k.lift₂ * τ.x.2 i + (-(k.lift₂ * τ.a.2 i)).val) + τ.e.2 i : ℤ) / P))
/-- The instance `((ρ, A), t)`. -/
abbrev Instance := (Rho × Mat) × Vec 6 Fq
variable (C : Caps) (i : Instance) (sd₀ : LateSeed)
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
  | .block no a, (σ, T) => if σ.Makes C no then do
      let (β, e) ← sample (unif (Block × (Fin 4 → Vec 5 Fp × Vec 6 Fp)))
      let τ (j : Fin 4) : Attempt :=
        ⟨β.nonce j, 0, 0, a j, (fun l => ((e j).1 l).valMinAbs, fun l => ((e j).2 l).valMinAbs), 0, .made⟩
      pure (some fun j => (τ j).e, { σ with blocks := σ.blocks ++ [(no, τ)] }, T)
    else pure (none, σ, T)
  | .commit no j msg rest pub, (σ, T) => match σ.key, σ.attempt no j with
    | some (pk, t), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let mu ← digest T.read pk msg; let o ← sample (unif (Fin 16 → Out))
        let c ← each 16 fun l => sampleInBall <$> T.read (take 48 (o l))
        let z ← sample (τ.around no.2)
        let w ← (firstPassing c).elim (sample (unif _)) fun l => pure (image pk.A z - scale (c l) t)
        let w' := rounded w rest pub
        let p := (firstPassing c).map fun l => ⟨ranked pk.A w' l, take 48 (o l), c l⟩
        pure (some w, { σ.setAttempt no j { τ with y := (modq z.1, modq z.2), stage := .opened p } with
          log := (msg, mu) :: σ.log }, T.write (hashPoint pk.A mu w') o)
      else pure (none, σ, T)
    | _, _ => pure (none, σ, T)
  | .test no j c, (σ, T) => match σ.attempt no j with
    | some τ@{ stage := .opened p, .. } => do
      let v ← sample (unif Fp); pure (some v, σ.setAttempt no j { τ with stage := .tested p c v }, T)
    | _ => pure (none, σ, T)
  | .release no j, (σ, T) => match σ.attempt no j with
    | some τ@{ stage := .tested (some p) c v, .. } => if p.c = c then do
        let b ← sample (coin (publicChance no.2.row v))
        pure (some (if b then some τ.y.1 else none), σ.setAttempt no j { τ with stage := .spent }, T)
      else pure (none, σ, T)
    | _ => pure (none, σ, T)

/-- The simulator with a last step. It first draws a late seed for the key generation among those that give `ρ`. -/
def reduction {β : Type} (last : Output → Instance → State × Table → Code β) :
    Layer Unit Call.Reply Output Instance (fun _ : Bytes => Out) β where
  σ := (Instance × LateSeed) × State × Table
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first i := (fun sd => ((), (i, sd), State.empty, fun _ => none)) <$> sample (given (unif LateSeed) (·.rho = i.1.1))
  host x u := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
  last o u := last o u.1.1 u.2
/-- The simulator's answer to an oracle call, as a function of the instance and the written values. -/
def reading (d : (Instance × LateSeed) × Table) : (x : Call) → Code x.Reply
  | .oracle (.hash y) => d.2.read y
  | .oracle (.expandA r) => if r = d.1.1.1.1 then pure d.1.1.1.2 else call (Sum.inr (Oracle.expandA r))
  | .oracle (.weights s w) => call (Sum.inr (Oracle.weights s w))
  | .mask .. | .seed _ | .sums _ | .publish | .block .. | .commit .. | .test .. | .release .. => pure none
/-- The forger hands on the adversary's message and signature. -/
def lastForgery (o : Output) (_ : Instance) (_ : State × Table) : Code (Bytes × Sig) :=
  pure (o.forgery.getD ([], ⟨[], 0, fun _ => false⟩))
/-- The finder of keys hands on the first valid guess. -/
def lastKey (o : Output) (i : Instance) (_ : State × Table) : Code Pair :=
  pure ((o.guesses.find? fun g => decide (ValidKey i.1.2 i.2 g)).getD 0)
/-- The distinguisher for MLWE says whether the adversary won against the simulator. -/
def lastVerdict (o : Output) (_ : Instance) (u : State × Table) : Code Prop := (· = true) <$> wins u.2.read .mu o u.1
/-- The solver of SelfTargetMSIS hands on `μ`, the high bits that the verifier recomputes, and `z`. -/
def lastTarget (o : Output) (_ : Instance) (u : State × Table) : Code World.Target := match u.1.key, o.forgery with
  | some (pk, _), some (msg, sig) => (fun x => (x.1, x.2.1, sig.z)) <$> recompute u.2.read pk msg sig
  | _, _ => pure ([], 0, 0)
abbrev forger := reduction C lastForgery
abbrev finder := reduction C lastKey
abbrev distinguisher := reduction C lastVerdict
abbrev solver := reduction C lastTarget
end Moulin.IdealSigner
