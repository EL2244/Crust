import Graupel.Flat.Tamper.Statement.Claim
import Graupel.Statement.IdealKeygen.Seeds
/-! # Flat Graupel after the ideal key generation: a seed of the table that depends on ρ

The key generation of specs/graupel-keygen.md takes ρ and the seed of the table from one coin: the seed is ρ + P ^ 10 r modulo 2 ^ 256, for the coin's prime P and a value r that is drawn apart
from ρ. Here ρ is uniform, and the seed is g r ρ for a named family g and a coin r. Let the evaluator read the rows and
matrices of a table and not its seed. For each function f of ρ, the game with the seed f ρ is the game of Keygen for another
hash and another adversary. The hash puts f ρ in place of the seed before it hashes a table or a sharing, so M_w and the
handle are those of the table with the seed f ρ. The adversary exchanges two points of the oracles for the halves c1 and
for M. The chance with a coin is the mean over r of the chances for g r, and each of them has both bounds. The game of proofs/graupel-keygen.md shows the whole
coin. An adversary that is shown r is a family, one for each r, and Coin bounds its mean. Here r may also hold
the part of the coin that ρ does not fix, within the same distance from uniform.

So each problem gets a family of solvers, one for each r, with 2 ^ 87.8 members at the specified seed,
and about 2 ^ 270.9 if r holds the rest of the shown coin (computed). The mean
of chances is the chance of one program that draws r. The mean of advantages can exceed the advantage of that program,
since each is an absolute value. A loader of tables that reads the seed only to expand the halves and M fits Blind by reading. For the evaluator of a tie to code, Blind is a further premise.

The terms have content where f is code. It runs once in the adversary and once at each hash of a table or a sharing, and
this work is not counted. Costs applies to the new adversary and hash by the counts in Exchanges. The premise on the
evaluator is measured on independent seeds. Not covered: the distance of ρ from uniform (2 ^ (-183) in Lemma 0 of proofs/graupel-keygen.md),
evaluators that read the seed, a quantum adversary, and the game with random functions (Keygen.Random), so a proof that
needs both pays for the PRF twice. The other four differences that Keygen lists stay. -/
noncomputable section
namespace Graupel.Flat.Tamper.Seeds
open Classical Finset Function Common Common.Threshold
open Graupel.Tamper (Short)

/-- The table with the seed s. -/
def seeded (s : Key) (t : Table) : Table := { t with toTable := IdealKeygen.seeded s t.toTable }
/-- The evaluator does not read the seed of the table. -/
def Blind (E : Evaluator) : Prop := ∀ s, (∀ i t, E.eval i (IdealKeygen.seeded s t) = E.eval i t ∧
    E.value i (IdealKeygen.seeded s t) = E.value i t ∧ E.reject i (IdealKeygen.seeded s t) = E.reject i t ∧
    E.switch i (IdealKeygen.seeded s t) = E.switch i t) ∧
  ∀ o : Origin E.Block, E.centre { o with table := seeded s o.table } = E.centre o
variable (seeds : Key → PMF Key) (f : Key → Key) (G : Drawing) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The game -/
/-- The first step of the game, with the seed drawn from its law given ρ. -/
def opening : Prog Oracle Oracle.Ans (Given E × Config (scheme F T N)) := do
  let up (z : Fixed) : Prog Oracle Oracle.Ans z.Ans := call (Sum.inl (Sum.inr z))
  let ρ ← sample (unif Key); let seed ← sample (seeds ρ)
  let A ← up (.expandA ρ); let a ← up (.halvesSk seed); let a' ← up (.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  let pub : Published := ⟨ρ, image A s, seed, b, b'⟩
  let t ← expand up F.name pub
  let z ← sample (zeroShares T); let K ← sample (unif (Party × Party → Key))
  let y := begin F T N C t (Flat.dealt F T N t (fun i => ringElement ok + z i) K)
  pure (y.1, ⟨y.2.1, y.2.2, (⟨⟨pub, A, a, a'⟩, s, Γ, g, sk, ok⟩ : Keys)⟩)
/-- The game of Keygen.chance from this first step. -/
def chance (win : Goal (scheme F T N) (Forgery types)) (A : Keygen.Adversary G F T N) : ℝ := (Env.random Oracle.dist).Pr do
  let y ← opening seeds F T N C
  let r ← (A (Keygen.hide y.1)).serve (Keygen.answer G F T N C) (false, false, y.2)
  (fun won => r.2.2.1 ∧ Short r.2.2.2.shared ∧ won) <$> win r.1 r.2.2.2

/-! ## The other hash and the other adversary -/
/-- F, where a table and a sharing are hashed with the seed f ρ. -/
def rehashed : Primitives E := ⟨fun
  | .table p => F.hash (.table { p with seed := f p.ρ })
  | .sharing p T N => F.hash (.sharing { p with seed := f p.ρ } T N)
  | x => F.hash x, F.prf⟩
/-- The calls up, with the points s and t exchanged in the three oracles that read the seed. -/
def turn {Q : Type} {R : Q → Type} (s t : Key) (up : (z : Oracle) → Prog Q R z.Ans) : (z : Oracle) → Prog Q R z.Ans
  | .inl (.inr (.halvesSk y)) => up (.inl (.inr (.halvesSk (Equiv.swap s t y))))
  | .inl (.inr (.halvesOk y)) => up (.inl (.inr (.halvesOk (Equiv.swap s t y))))
  | .inl (.inr (.zMatrix y)) => up (.inl (.inr (.zMatrix (Equiv.swap s t y))))
  | z => up z
/-- Each call as one call of the game for the other hash. -/
def exchange (s t : Key) : (x : Keygen.Call G F T N) →
    Prog (Keygen.Call G (rehashed f F) T N) (Keygen.Reply G (rehashed f F) T N) (Keygen.Reply G F T N x)
  | .inl (.inl (.oracle z)) => turn s t (fun z => call (R := Keygen.Reply G (rehashed f F) T N) (.inl (.inl (.oracle z)))) z
  | .inl (.inl (.step i r x)) => call (R := Keygen.Reply G (rehashed f F) T N) (.inl (.inl (.step i r x)))
  | .inl (.inl (.corrupt i)) => call (R := Keygen.Reply G (rehashed f F) T N) (.inl (.inl (.corrupt i)))
  | .inl (.inl (.ideal _ x)) => x.elim
  | .inl (.inr d) => call (R := Keygen.Reply G (rehashed f F) T N) (.inl (.inr d))
  | .inr c => call (R := Keygen.Reply G (rehashed f F) T N) (.inr c)
/-- Shows A the seed f ρ in all tables. -/
def reseeded (A : Keygen.Adversary G F T N) : Keygen.Adversary G (rehashed f F) T N := fun y => let s := f y.1.ρ
  (A (seeded s y.1, fun i => (y.2 i).map fun u => { u with secrets.table := seeded s u.secrets.table })).via
    (exchange f G F T N s y.1.seed)

/-! ## The claims -/
/-- For a seed f ρ the two games have one chance, at the release and on pad inputs, and the adversary keeps its counts. -/
def Exchanges : Prop := ∀ f G (E : Evaluator) (F : Primitives E) T N C (A : Keygen.Adversary G F T N), Blind E →
  let F' := rehashed f F; let B := reseeded f G F T N A; let tied := chance (fun ρ => .pure (f ρ)) G F T N C
  tied (goal F T N) A = Keygen.forge G F' T N C B ∧ tied (unpadded F T N) A = Keygen.chance G F' T N C (unpadded F' T N) B ∧
  ∀ qH M, Few (onBelow (onBelow Move.isOracle)) A qH M → Few (onBelow (onBelow Move.isOracle)) B qH M
/-- With the seed g r ρ for a coin r, the chance is the mean over r. A uniform seed gives the game of Keygen. -/
def Laws : Prop := ∀ G (E : Evaluator) (F : Primitives E) T N C win (A : Keygen.Adversary G F T N),
  (∀ (R : Type) [Fintype R] (coin : PMF R) (g : R → Key → Key), chance (fun ρ => coin.map (g · ρ)) G F T N C win A =
    ∑ r, (coin r).toReal * chance (fun ρ => .pure (g r ρ)) G F T N C win A) ∧
  chance (fun _ => unif Key) G F T N C win A = Keygen.chance G F T N C win A
/-- The game on the PRF is that of F, and each collision that the search finds under the other hash is one of F. The other
hash itself collides on tables that differ in the seed alone, but no party hashes a table or a sharing in a step. -/
def Hashes : Prop := ∀ f (E : Evaluator) (F : Primitives E), prf (rehashed f F) = prf F ∧
  ∀ G T N C (B : Keygen.Adversary G (rehashed f F) T N),
    collides (rehashed f F) T N C B ≤ collision F ((toCollision G (rehashed f F) T N C).run B ())
/-- Both bounds of Keygen.Unforgeable hold for each seed f ρ, at the release and on pad inputs. The terms outside the powers
are on the PRF and the hash of F itself. -/
def Unforgeable : Prop := ∀ (f : Key → Key) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ)
  (A : Keygen.Adversary ideal F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E → Keygen.Correct E ε →
  Few (onBelow (onBelow Move.isOracle)) A qH M → ∀ win ∈ [goal F T N, unpadded F T N],
  let F' := rehashed f F; let B := reseeded f ideal F T N A
  Under narrow F' T N C B (chance (fun ρ => .pure (f ρ)) ideal F T N C win A) (calls qH M) ε
    (advantage (prf F) ((toPrf ideal F' T N C).run B ()) + collision F ((toCollision ideal F' T N C).run B ()))
/-- With the seed g r ρ for a coin r that the adversary is shown, the mean chance lies under the mean of each bound. -/
def Coin : Prop := ∀ (R : Type) [Fintype R] (coin : PMF R) (g : R → Key → Key) (E : Evaluator) (F : Primitives E) (T N : ℕ)
  (C : Finset Party) (ε : ℝ) (A : R → Keygen.Adversary ideal F T N) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Blind E →
  Keygen.Correct E ε → (∀ r, Few (onBelow (onBelow Move.isOracle)) (A r) qH M) → ∀ win ∈ [goal F T N, unpadded F T N],
  let mean (x : R → ℝ) := ∑ r, (coin r).toReal * x r
  let p := mean fun r => chance (fun ρ => .pure (g r ρ)) ideal F T N C win (A r)
  let F' r := rehashed (g r) F; let B r := reseeded (g r) ideal F T N (A r)
  let o r := advantage (prf F) ((toPrf ideal (F' r) T N C).run (B r) ()) + collision F ((toCollision ideal (F' r) T N C).run (B r) ())
  p ≤ (mean fun r => bound (calls qH M) ε (o r) (staying narrow (F' r) T N C (B r) + advantage generator (teller (F' r) T N C (B r)))
    (2 ^ (1.21 : ℝ) * World.rom.nma65 true (forger (F' r) T N C (B r)))) ∧
  p ≤ mean fun r => bound (calls qH M) ε (o r) (staying narrow (F' r) T N C (B r) + Blocks.advLwe (teller (F' r) T N C (B r)))
    (|World.rom.mlwe65 (keySolver (F' r) T N C (B r))| + 2 ^ (1.21 : ℝ) * World.rom.stmsis65 (targetSolver (F' r) T N C (B r)))
end Graupel.Flat.Tamper.Seeds
