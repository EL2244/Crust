import Graupel.Statement.IdealKeygen.Claim
/-! # Graupel after the ideal key generation: a seed of the table that depends on ρ

The ideal key generation KG* of proofs/graupel-keygen.md takes ρ and the seed of the table from one coin. Here ρ is uniform, and the seed has any law given
ρ. For an evaluator that reads the rows of a table and not its seed, this game is the game of Game for an adversary that
draws the seed itself, exchanges two points of the oracles for the halves c1, and names the handle. The law of the seed is no
program, so the terms on that adversary have content only where it is code, and its draw and one hash for each change named are not counted. KG* shows the whole
coin, and the game shows ρ and the seed. This file does not cover the distance of ρ from uniform
(2 ^ (-183) in Lemma 0 of proofs/graupel-keygen.md), a quantum adversary, or the game with random functions (Claim.Random). Tied has the joined bounds and
the quantum adversary, and Written has the whole coin, its distance and random functions. No claim has the step back from
random functions to the PRF on these keys. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Opens Test)
def seeded (s : Key) (t : Table) : Table := { t with seed := s }
/-- The evaluator does not read the seed of the table. -/
def Blind (E : Evaluator) : Prop := ∀ s t, E.eval (seeded s t) = E.eval t ∧ ∀ i, E.valueAt i (seeded s t) = E.valueAt i t ∧
  E.rejectAt i (seeded s t) = E.rejectAt i t ∧ E.switch i (seeded s t) = E.switch i t
variable (seeds : Key → PMF Key) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- keyGen, with the seed drawn from its law given ρ. -/
def tiedKeys : Prog Oracle Oracle.Ans Keys := do
  let ρ ← sample (unif Key); let seed ← sample (seeds ρ)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩
/-- The game of forge on these keys. -/
def forgeTied (test : Test E) (A : Adversary F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← tiedKeys seeds; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let s (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let r ← (A (hide (κ.table, fun i => if i ∈ C then some (s i) else none))).serve (answer F T N C test)
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> Graupel.Release.goal F T N r.2.2.2 r.1 r.2.2.1.2.2
/-- Answers a call for an adversary that is shown the seed s in place of that of the table t. The state is the halves c0. -/
def exchange (s : Key) (t : Table) : (x : Call F T N) → Bodies → Prog (Call F T N) (Reply F T N) (Reply F T N x × Bodies)
  | .inl (.inl (.oracle (.halvesSk y))), b => (·, b) <$> call (R := Reply F T N) (.inl (.inl (.oracle (.halvesSk (Equiv.swap s t.seed y)))))
  | .inl (.inl (.oracle (.halvesOk y))), b => (·, b) <$> call (R := Reply F T N) (.inl (.inl (.oracle (.halvesOk (Equiv.swap s t.seed y)))))
  | .inl (.inl x), b => (·, b) <$> call (R := Reply F T N) (.inl (.inl x))
  | .inl (.inr d), b => (·, b) <$> call (R := Reply F T N) (.inl (.inr { d with
      handle := some (d.handle.getD (F.hash (.sharing (d.table (fill b (seeded s t))).toPublished T N))) }))
  | .inr c, b => (fun r => (r, r.getD b)) <$> call (R := Reply F T N) (.inr c)
/-- The adversary for the game of Game. -/
def reseeded (A : Adversary F T N) : Adversary F T N := fun y => do
  let s ← sample (seeds y.1.ρ)
  Prod.fst <$> (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })).serve
    (exchange F T N s y.1) 0
/-- For each test that does not read the seed, the two games have one chance, and the adversary keeps its counts. The tests
for a true release and for answered attempts are of this kind, and a uniform seed gives the game of Game. -/
def Reseeds : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C seeds (A : Adversary F T N), Blind E →
  let Fit (test : Test E) := ∀ s κ p, test { κ with table := seeded s κ.table } { p with table := seeded s p.table } = test κ p
  (∀ test, Fit test → forgeTied seeds F T N C test A = forge F T N C test (reseeded seeds F T N A)) ∧
  Fit Opens ∧ Fit (fun _ _ _ _ _ => True) ∧ (∀ test, forgeTied (fun _ => unif Key) F T N C test A = forge F T N C test A) ∧
  ∀ n, ((∀ x, Law.Calls (isOracle F T N) (A x) n) → ∀ x, Law.Calls (isOracle F T N) (reseeded seeds F T N A x) n) ∧
    ((∀ x, Law.Calls (!isOracle F T N ·) (A x) n) → ∀ x, Law.Calls (!isOracle F T N ·) (reseeded seeds F T N A x) n)
end Graupel.IdealKeygen
