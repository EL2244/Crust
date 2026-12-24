import Graupel.Statement.IdealKeygen.Opened
import Graupel.Statement.IdealKeygen.Tied
/-! # Graupel after the ideal key generation: one coin, random functions and three counts

The claims give Lemma 0 of proofs/graupel-keygen.md, and win* of Theorem 2 of proofs/graupel-quantum.md, in a coarser form. The
game takes three points of KG* (section 2 of proofs/graupel-keygen.md) at once. One coin, drawn apart from the oracles, gives ρ and the
seed of the table, and the adversary is shown it whole. Random functions stand for the PRF under the keys of honest pairs and
the own keys of honest parties. A message counts as signed at answered attempts, or at the first online round with the factor
1 on key-only forgery, or at a true release. The bounds have no term on the PRF, and they pay the distance of ρ from uniform,
which is at most 2 ^ (-183) for the coin of the specification. They are bound and quantumBound, with the figures of Claim if
all advantages are zero. These lie about 2 bits above those of Lemma 0 and of win* where oracle calls lead (computed).

The claims hold for evaluators that do not read the seed of the table, under the premises and limits of Claim and Opened, where
ε is measured on uniform and independent seeds. A forgery counts only if the changed table has short errors, which no party
tests, and an evaluator that passes no block meets the premise. All six terms are those of an adversary that draws the coin
from its law given ρ, so they have content only where this law is code. It is code for the coin of the specification (Drawn),
and a coin that is code need not have such a law: the draw inverts the map from the coin to ρ. Neither this draw nor one hash
of the changed table for each change that the adversary names is counted. Three terms also draw from the sampler that the
adversary names. Three differences that Game lists stay: the bound 11,900 holds for the later move of Γ alone, so sums of both
moves fit up to 11,894; Γ has width 2 where KG* has 2.00172, which is another game; and the test on errors stands for the
abort at 5,735. Circular security is taken at width 3.2 too. WrittenCorollaries puts standard problems in place of two terms.
No claim on this game has the real PRF with the whole coin, or ties the coin here to that of the program of key generation.
The protocol
of key generation, the join with Lemma 7 of proofs/graupel-keygen.md, further runs and resharing are not covered. -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open Graupel.Tamper (Short)
open Graupel.Tamper.Release (Opens Test entries)
open Graupel.IdealKeygen.Tied (Attacker reseen)

/-- The first coin of key generation: its law, and the seeds of A and of the table that it gives. -/
structure Coin (Ω : Type) where (law : PMF Ω) (rho seed : Ω → Key)
/-- A message counts as signed at the first online round, at answered attempts, or at a true release. -/
inductive Count | opened | answered | released
variable {Ω : Type} (coin : Coin Ω) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (count : Count)

/-! ## The game -/
/-- A call of a random oracle, in a game that also has random functions. -/
def ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
/-- keyGen, for given seeds. -/
def keysAt (ρ seed : Key) : Prog Oracle Oracle.Ans Keys := do
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let s ← sample testedKey; let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩
/-- The answers to a party's calls. A PRF value under a key that no corrupt party holds comes from a random function. -/
def primitives (p : Secrets) (x : Graupel.Call E) (u : Unit) : Prog Cell Cell.Ans (x.Ans × Unit) := (·, u) <$> match x with
  | .oracle z => ora z
  | .hash x => pure (F.hash x)
  | .prf j x => keyed F C (fun c => call (Sum.inr c)) p j x
/-- The test under which a last message is noted. -/
def Count.test : Count → Test E | .released => Opens | _ => fun _ _ _ _ _ => True
/-- The answers of Game, with these answers to the parties' calls. -/
def answer : (x : Call F T N) → Bool × (Bool × Keys × Config (scheme F T N)) × List Entry →
    Prog Cell Cell.Ans (Reply F T N x × Bool × (Bool × Keys × Config (scheme F T N)) × List Entry)
  | .inl (.inl x), (drawn, (changed, κ, g), l) => if drawn ∧ changed ∨ x.isOracle then
      (fun r => (r.1, drawn, (changed, κ, r.2.1), entries F T N count.test κ g x r.1 ++ l)) <$>
        hosting F T N ora (primitives F C) x (g, ())
    else pure (Tamper.refusal F T N x, drawn, (changed, κ, g), l)
  | x, s => (IdealKeygen.answer F T N C count.test x s).via ora
/-- A valid signature on a message that does not count as signed. -/
def Count.goal : Count → List Entry → Goal (scheme F T N) (Forgery types)
  | .opened, _ => Graupel.goal F T N .opened
  | _, l => Graupel.Release.goal F T N l
/-- An adversary is shown the whole coin beside the view of Game. -/
abbrev Adversary (Ω : Type) := Ω × Given E → Prog (Call F T N) (Reply F T N) (Forgery types)
/-- The chance that A makes its choice and a change that leaves all errors short, and then forges. -/
def forge (A : Adversary F T N Ω) : ℝ := (Env.random Cell.dist).Pr do
  let ω ← sample coin.law; let κ ← (keysAt (coin.rho ω) (coin.seed ω)).via ora
  let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let s (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let r ← (A (ω, hide (κ.table, fun i => if i ∈ C then some (s i) else none))).serve (answer F T N C count)
    (false, (false, κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, s, ()⟩), [])
  (fun forged => r.2.2.1.1 ∧ Short r.2.2.1.2.1 ∧ forged) <$> (count.goal F T N r.2.2.2 r.1 r.2.2.1.2.2).via ora

/-! ## The bounds -/
/-- The law of the coin given ρ. -/
def Coin.given (ρ : Key) : PMF Ω := Common.given coin.law (coin.rho · = ρ)
/-- The adversary for the reductions of Claim and of Opened. It draws the coin given ρ, and runs A under exchange. -/
def recoined (A : Adversary F T N Ω) : IdealKeygen.Adversary F T N := fun y => do
  let ω ← sample (coin.given y.1.ρ)
  Prod.fst <$> (A (ω, reseen (coin.seed ω) y)).serve (exchange F T N (coin.seed ω) y.1) 0
/-- The same for a quantum adversary, on its registers. -/
def quantum (B : Attacker F T N (Ω × Given E)) : Attacker F T N (Given E) := ⟨B.S, B.start, fun y =>
  .draw (coin.given y.1.ρ) fun ω => (B.tree (ω, reseen (coin.seed ω) y)).serve (exchange F T N (coin.seed ω) y.1) (fun f _ => pure f) 0⟩
/-- The distance of ρ from uniform. -/
def Coin.distance : ℝ := statDist (coin.law.map coin.rho) (unif Key)
variable (A : IdealKeygen.Adversary F T N)
/-- The terms on the opening key, circular security, the generator and the lock. -/
def Count.machinery : Count → ℝ | .opened => Opened.machinery F T N C A | _ => IdealKeygen.machinery F T N C A
/-- Key-only forgery, with the factor 1 at the first online round and 2 ^ 1.21 at the later counts. -/
def Count.core : Count → ℝ | .opened => Opened.core F T N C A | _ => IdealKeygen.core F T N C A
/-- The chance of a collision of the hash. -/
def clash : ℝ := collision F ((toCollision F T N C).run A ())
/-- The classical bound, with no term on the PRF. At answered attempts it is the bound at a release, and follows from it by Order. -/
def Unforgeable : Prop := ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω (coin : Coin Ω)
  (A : Adversary F T N Ω) (qH M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → let A' := recoined coin F T N A
  forge coin F T N C count A ≤ coin.distance +
    bound (calls qH M) ε (clash F T N C A') (count.machinery F T N C A') (count.core F T N C A')
/-- The quantum bound. The random functions are called by honest parties alone. -/
def QuantumUnforgeable : Prop := ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) Ω
  (coin : Coin Ω) (B : Attacker F T N (Ω × Given E)) (q d h M : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
  let A' : IdealKeygen.Adversary F T N := (quantum coin F T N B).shadow
  forge coin F T N C count B.shadow ≤ coin.distance +
    quantumBound (d * q + calls (q + h) M) ε (clash F T N C A') (count.machinery F T N C A') (count.core F T N C A')
/-- Both adversaries keep their counts, and the quantum one plays the classical one. So the claims Costs and Solver.Lifted, of
IdealKeygen.Costs and of Opened, apply to them and count the solvers in these bounds. -/
def Keeps : Prop := ∀ (E : Evaluator) (F : Primitives E) T N Ω (coin : Coin Ω) (M : ℕ),
  (∀ (A : Adversary F T N Ω) qH, (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) → ∀ x,
    Law.Calls (isOracle F T N) (recoined coin F T N A x) qH ∧ Law.Calls (!isOracle F T N ·) (recoined coin F T N A x) M) ∧
  ∀ (B : Attacker F T N (Ω × Given E)) q d h, B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
    let B' := quantum coin F T N B
    B'.Caps (isOracle F T N) 1 q d h ∧ (∀ x, Law.Calls (!isOracle F T N ·) (B'.shadow x) M) ∧
      ∀ x, Alike (B'.shadow x) (recoined coin F T N B.shadow x)
/-- Each forgery at a count is one at the later counts. -/
def Order : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C Ω (coin : Coin Ω) (A : Adversary F T N Ω),
  forge coin F T N C .opened A ≤ forge coin F T N C .answered A ∧ forge coin F T N C .answered A ≤ forge coin F T N C .released A
/-- Two uniform and independent seeds. -/
def uniform : Coin (Key × Key) := ⟨(unif Key).bind fun ρ => (unif Key).map (ρ, ·), Prod.fst, Prod.snd⟩
/-- On this coin the games at a release and at the first online round are the PRF's games with random functions, the first that
of Claim.Random. The games of Game and of Opened lie under them, up to the advantage against the PRF. No claim puts them under
a game with the real PRF. -/
def Ties : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : IdealKeygen.Adversary F T N),
  let p (count) := forge uniform F T N C count fun y => A y.2
  p .released = (prf F false).chance (fun _ => (toPrf F T N C).run A ()) ∧
  p .opened = (prf F false).chance (fun _ => (Opened.toPrf F T N C).run A ()) ∧
  IdealKeygen.forge F T N C Opens A ≤ p .released + advantage (prf F) ((toPrf F T N C).run A ()) ∧
  Opened.forge F T N C A ≤ p .opened + advantage (prf F) ((Opened.toPrf F T N C).run A ())
/-- The game answers a call of an oracle by one call, with no draw and no change of state, so also in superposition. -/
def Still : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C count, Law.Pointwise (isOracle F T N) Sum.isLeft 1 (answer F T N C count)

/-! ## The coin of the specification -/
/-- The 32 lowest bytes of n, the lowest first. -/
def bytes (n : ℕ) : Key := fun i => .ofNat 256 (n / 256 ^ i.val)
/-- Twelve uniform values modulo the engine's prime. The first ten are the digits of ρ, and all twelve those of the seed. -/
def specified : Coin (Fin 12 → Fin 16476570255361) := ⟨unif _,
  fun ω => bytes (∑ k : Fin 10, ω (k.castLE (by decide)) * 16476570255361 ^ k.val), fun ω => bytes (∑ k, ω k * 16476570255361 ^ k.val)⟩
/-- For this coin, ρ lies within 2 ^ (-183) of uniform. -/
def Near : Prop := specified.distance ≤ 2 ^ (-183 : ℝ)
/-- The number with the bytes of ρ, and the 12 lowest digits of n in base m. -/
def number (ρ : Key) : ℕ := ∑ i, ρ i * 256 ^ i.val
def digits (m : ℕ) [NeZero m] (n : ℕ) : Fin 12 → Fin m := fun k => .ofNat m (n / m ^ k.val)
/-- The law of this coin given ρ is code: draw two uniform numbers h and r, and take the digits of ρ + 2 ^ 256 h + m ^ 10 r. -/
def Drawn : Prop := ∀ ρ, specified.given ρ = (unif (Fin ((16476570255361 ^ 10 - 1 - number ρ) / 256 ^ 32 + 1) × Fin (16476570255361 ^ 2))).map
  fun x => digits 16476570255361 (number ρ + 256 ^ 32 * x.1.val + 16476570255361 ^ 10 * x.2.val)
/-- Both bounds at this coin, with 2 ^ (-183) for the distance. -/
def Specified : Prop := ∀ (count : Count) (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (M : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Blind E →
  (∀ (A : Adversary F T N _) qH, (∀ x, Law.Calls (isOracle F T N) (A x) qH ∧ Law.Calls (!isOracle F T N ·) (A x) M) →
    let A' := recoined specified F T N A
    forge specified F T N C count A ≤ 2 ^ (-183 : ℝ) +
      bound (calls qH M) ε (clash F T N C A') (count.machinery F T N C A') (count.core F T N C A')) ∧
  ∀ (B : Attacker F T N (_ × Given E)) q d h, B.Caps (isOracle F T N) 1 q d h → (∀ x, Law.Calls (!isOracle F T N ·) (B.shadow x) M) →
    let A' : IdealKeygen.Adversary F T N := (quantum specified F T N B).shadow
    forge specified F T N C count B.shadow ≤ 2 ^ (-183 : ℝ) +
      quantumBound (d * q + calls (q + h) M) ε (clash F T N C A') (count.machinery F T N C A') (count.core F T N C A')
end Graupel.IdealKeygen.Written
