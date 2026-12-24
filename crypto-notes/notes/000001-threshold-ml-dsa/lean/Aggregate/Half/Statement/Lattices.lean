import Aggregate.Half.Statement
import Aggregate.Statement.Relaxed
import Fips204.Statement.LatticesQuantum

/-!
# The half aggregate's assumption, from MLWE and SelfTargetMSIS

The bounds for the half aggregate take relaxed unforgeability with SHAKE as a fixed function. Here SHAKE256 is a random
oracle, and ExpandA reads any function `G` in place of SHAKE128. For one key with hedged signing and bounded loops, relaxed
unforgeability follows from MLWE and the two-call form of SelfTargetMSIS on ExpandA's matrices. The step to the published
one-oracle form holds for uniform matrices, and costs classical solvers about `(n + 2)^2/2^384` in `n` calls. Two terms depend on `G`: the
chance of an irregular matrix and the chance that ExpandA passes its bound. At SHAKE128 they are assumptions, and
`Fips204.TypicalExpand` bounds their mean over a random `G`.

`Joined` carries this step to the forgers of the classical bounds on the aggregate, with addresses and the list's name on the fixed SHAKE256. `QuantumJoined` and `QuantumAveraged` do so for quantum adversaries. No
circuit of the half form evaluates SHAKE, so reading SHAKE256 as an oracle is the heuristic on which ML-DSA itself rests. It does
not cover keys that also serve a form with SHAKE in its circuit. Answers of the oracle have 1,024 bytes, and the last 8
of the 1,032 that the relaxed verifier may read are zeros, which only helps the forger.
-/

noncomputable section
namespace Aggregate.Half
open Common Common.Ladder MeasureTheory
open Fips204 (Xof real Bound Long ml65 expandA pkDecode toPK toMat xofOf world tails tables pkOf encodeSig irregular loss matrixFails inner outer)

/-- A pair `(w₁, z)` on bytes and integers, and in algebraic form. -/
abbrev Loose : Type := Bytes × (Fin 5 → Fin 256 → ℤ)
@[inherit_doc Loose]
def algebraic (s : Loose) : Relaxed.Forgery := (fun i => high s.1 i.divNat i.modNat, fun i => s.2 i.divNat i.modNat)

/-- **A relaxed triple meets the test of SelfTargetMSIS** at 724,481, for the key's matrix and each `t` with the key's high
part, under any hash on which SampleInBall ends within the 256 bytes that the problem reads. It is a solution where `t` is
uniform, as in `FromLattices`. -/
def Solves : Prop := ∀ (X : Xof) b pk M (s : Loose) (t : Vec 6 Fq), ∀ A ∈ expandA ml65 X b (pkDecode ml65 pk).1,
  Common.high t = (toPK pk A).t1 → let mu := X.h (X.h pk 64 ++ M) 64
  (Fips204.sampleInBall ml65 X ⟨256, 0, 0, 0⟩ (X.h (mu ++ s.1) 48)).isSome → RelaxedAt X pk M s.1 s.2 →
  let (w, z) := algebraic s; let c := sampleInBall (X.out (take 48 (X.out (mu ++ w1Encode w))))
  mu.length = 64 ∧ size (centred z) ≤ 724481 ∧
    size (centred ((fun k => (523776 * (w k).val : Fq)) - ((toMat A).app z - scale c t))) ≤ 724481

/-- A control: at SHAKE, some key, message and pair meet the premises of `Solves`. -/
def Met : Prop := ∃ b pk M, ∃ s : Loose, ∃ t, ∃ A ∈ expandA ml65 real b (pkDecode ml65 pk).1, Common.high t = (toPK pk A).t1 ∧
  (Fips204.sampleInBall ml65 real ⟨256, 0, 0, 0⟩ (real.h (real.h (real.h pk 64 ++ M) 64 ++ s.1) 48)).isSome ∧ Relaxed pk M s.1 s.2

/-- A forger that calls the hash and the signer. -/
abbrev Caller := Bytes → Prog (Bytes ⊕ Bytes) (Two (fun _ => Long) fun _ => Option Loose) (Bytes × Loose)
variable (G : Bytes → ℕ → Fin 256) (b : Bound) (B : Caller)
/-- Its chance in the game of `relaxed`, when a uniformly random function stands for SHAKE256. -/
def oracleChance : ℝ := (∫⁻ T, ENNReal.ofReal ((relaxedAt (xofOf T G) b).euf .closed fun pk => (B pk).via fun
  | .inl y => pure (T y)
  | .inr m => call (Sum.inr m)) ∂tables).toReal
/-- The forger on ideal draws. It joins the answers of two oracles into one answer of the hash, encodes key and
signatures, and decodes the forgery. -/
def onIdeal (k : (Rho × Mat) × Vec 6 Fq) : Prog ((Bytes ⊕ Bytes) ⊕ Bytes)
    (Two (Two (fun _ => Out) fun _ => Fips204.Tail) fun _ => Option Sig) (Bytes × Relaxed.Forgery) :=
  (fun r => (r.1, algebraic r.2)) <$> (B (pkOf true k).1).via fun
    | .inl y => (fun (o : Out) (t : Fips204.Tail) => (Fin.append o t : Long)) <$> call (Sum.inl (Sum.inl y)) <*>
        call (Sum.inl (Sum.inr y))
    | .inr m => Option.map (fun s => (encodeSig s, 0)) <$> call (Sum.inr m)
/-- The forger that gets the key alone, and runs it under the simulator. -/
def simulated (k : (Rho × Mat) × Vec 6 Fq) : (world G b).Prog (Bytes × Relaxed.Forgery) :=
  id (α := Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Fips204.Tail) _)
    (Prod.fst <$> (onIdeal B k).serve (simHost tails b.tries k) [])
/-- **Relaxed unforgeability from the lattice problems,** for classical forgers with `qH` calls of the hash and `qS`
requests, under the bounds and with the losses of `Fips204.FromLattices`, where the relaxed verifier's four reads add to
`qH`. Both reductions run the forger once, and their calls of the problem's hash are counted. They make `qH` more calls of
the second oracle, which holds the last 768 bytes of each answer. -/
def FromLattices : Prop := ∀ qH qS : ℕ, b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 →
  (∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) →
  let W := world G b; let F := simulated G b B; let n := qH + (b.tries + 2) * qS
  oracleChance G b B ≤ W.mlwe65 (Relaxed.toMlwe W F) + W.stmsis65 (Relaxed.toStmsis W F) +
    (stockLoss b.tries qH qS - 1 / 2 ^ 395 + irregular G b) + loss G b (qH + 4) qS b.tries ∧
  ∀ a t, (Relaxed.toMlwe W F a t).Calls Sum.isLeft (n + 4) ∧ (Relaxed.toStmsis W F a t).Calls Sum.isLeft (n + 2)
/-- **The losses are small** at admitted bounds: the two terms on `G` and 2^-126. Below the least bounds they can pass 1. -/
def LossSize : Prop := ∀ qH qS : ℕ, b.Admitted → qH + 4 ≤ 2 ^ 128 → qS ≤ 2 ^ 64 →
  (stockLoss b.tries qH qS - 1 / 2 ^ 395 + irregular G b) + loss G b (qH + 4) qS b.tries ≤
    irregular G b + matrixFails G b + 1 / 2 ^ 126
/-- A control: at SHAKE128 and the least bounds, a forger with no calls wins with a chance above zero. -/
def Winnable : Prop := ∃ B : Caller, (∀ k, (B k).Calls (·.isLeft) 0 ∧ (B k).Calls (·.isRight) 0) ∧
  0 < oracleChance real.G Bound.least B
/-- **The same for quantum forgers,** with `q` calls of the hash in superposition in `d` layers, `h` classical calls and `N`
requests. The terms are those of `Fips204.FromLatticesQuantum`, where one call of the hash becomes two. The reductions
run the forger's shadow, and `Runs` makes them quantum programs. -/
def FromLatticesQuantum : Prop := ∀ (q d h N : ℕ) (𝒜 : Quantum.Attacker Bytes (Bytes ⊕ Bytes)
    (Two (fun _ => Long) fun _ => Option Loose) (Bytes × Loose)),
  b.ball ≤ 256 → b.bounded ≤ 1024 → b.tries ≤ 13107 → Fips204.Counts 𝒜 1 q d h N →
  let W := world G b; let F := simulated G b 𝒜.shadow
  √(oracleChance G b 𝒜.shadow) ≤ √(stockBound ((Quantum.sharp q d h).under (2 * ·) 0) b.tries N
    (W.mlwe65 (Relaxed.toMlwe W F) + W.stmsis65 (Relaxed.toStmsis W F)) + irregular G b +
      Fips204.inner G b q d (h + 4) N) + outer q d N
section
open _root_.Quantum Fips204.Solver
/-- A quantum forger, the same on ideal draws, and the solver that the simulator and a last step make of it. -/
abbrev Querier := Attacker Bytes (Bytes ⊕ Bytes) (Two (fun _ => Long) fun _ => Option Loose) (Bytes × Loose)
@[inherit_doc Querier]
def onIdealQ (𝒜 : Querier) : Attacker Key ((Bytes ⊕ Bytes) ⊕ Bytes) Fips204.IdealReplies (Bytes × Relaxed.Forgery) :=
  Fips204.around 𝒜 (fun k => (pkOf true k).1) (fun
    | .inl y => (fun (o : Out) (t : Fips204.Tail) => (Fin.append o t : Long)) <$>
        call (R := Fips204.IdealReplies) (Sum.inl (Sum.inl y)) <*> call (R := Fips204.IdealReplies) (Sum.inl (Sum.inr y))
    | .inr m => Option.map (fun s => (encodeSig s, 0)) <$> call (R := Fips204.IdealReplies) (Sum.inr m)) fun r => (r.1, algebraic r.2)
@[inherit_doc Querier]
def solver {β : Type} (last : Bytes × Relaxed.Forgery → Key → Prog _ Halves β) (stop : β) (n : ℕ) (𝒜 : Querier) :
    Attacker Key (Bytes ⊕ Bytes) Halves β :=
  (((onIdealQ 𝒜).inside ⟨Key × Written, fun k => pure (k, k, []), fun x s => (fun r => (r.1, s.1, r.2)) <$>
    simHost tails b.tries s.1 x s.2, fun r s => last r s.1⟩).trimmed (fun _ => true) stop n).unrolled (fun _ => true) coded 2
/-- **Both reductions are quantum programs** of the usual model, with `4 q` queries in `4 d` layers. On tables they act as
the reductions of `FromLatticesQuantum`. Gates are not counted. -/
def Runs : Prop := ∀ (q d h N : ℕ) (𝒜 : Querier), Fips204.Counts 𝒜 1 q d h N →
  let W := world G b; let F := simulated G b 𝒜.shadow; let n := (b.tries + 2) * N + 2 * h
  let M := solver b (fun r k => Relaxed.accepts W.hash (.of k.1 k.2) r.1 r.2) False (n + 4) 𝒜
  let S := solver b (fun r k => (·, r.2) <$> digest W.hash (.of k.1 k.2) r.1) ([], 0, 0) (n + 2) 𝒜
  (M.Usual (fun _ => true) coded (4 * q) (4 * d) (n + 4) ∧
    ∀ k, SameOnTables (fun _ => true) (Relaxed.toMlwe W F k.1 k.2) (M.shadow k)) ∧
  S.Usual (fun _ => true) coded (4 * q) (4 * d) (n + 2) ∧
    ∀ k, SameOnTables (fun _ => true) (Relaxed.toStmsis W F k.1 k.2) (S.shadow k)
end
/-- A control: for some `G`, at the bounds of the code, the right side of `FromLattices` lies under 7/10 for a forger with no
calls. -/
def UnderOne : Prop := ∃ G, let b : Bound := ⟨256, 481, 336, 1000⟩
  let W := world G b; let F := simulated G b fun _ => pure ([], [], fun _ _ => 524092)
  W.mlwe65 (Relaxed.toMlwe W F) + W.stmsis65 (Relaxed.toStmsis W F) +
    (stockLoss b.tries 0 0 - 1 / 2 ^ 395 + irregular G b) + loss G b (0 + 4) 0 b.tries < 7 / 10

end Aggregate.Half
