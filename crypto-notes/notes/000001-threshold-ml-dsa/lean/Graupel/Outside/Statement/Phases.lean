import Common.Dist
import Common.Oracle
/-! # Outside evaluators: tests on phases do not keep the key

An evaluator hands ciphertexts to the signers, run after run. It sees one bit of each run: whether an event happened
that the coordinator, or one corrupt signer who follows the rules, sees. The form is any that meets three conditions on
phases, (L), (F) and (S). The claims bound the runs and the errors of two written attacks, which read these bits alone.

The first attack waits for an event with no bound on its runs. A program is a finite tree, so it stands here with a cap K
on its cycles for each secret. The bounds on runs and errors hold for every cap, and the chance to reach the cap falls as
(1 - p) ^ K. The claims do not say that a given scheme meets the conditions, or that the secrets give a forgery.

Two limits. The conditions are asked in every world, as proofs/outside-evaluator.md asks them after any earlier runs. A form with a cap on its
runs, a stop or a rare bad state enters only through a copy that is changed where the attack does not go. And no time is
counted: a shift may search for the secrets, so the count of runs prices an attack only where shifts are cheap. -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Function Common
open scoped ENNReal

/-- What the evaluator knows. Secret j is one of the m integers candidate j. From the public data u of a run it forms
the true ciphertexts truth u, draws the vector R, and forms the ciphertexts shift u R j a, which proofs/outside-evaluator.md calls d_{j,a}.
Phase holds the phases at the places that a step reads, and its norm may be the largest of their sizes. -/
structure Form (n m : ℕ) where
  (Public Ct Phase : Type) [ct : AddCommGroup Ct] [ph : SeminormedAddCommGroup Phase]
  candidate : Fin n → Fin m → ℤ
  distinct : ∀ j, Injective (candidate j)
  truth : Public → Ct
  draw : Public → PMF Phase
  shift : Public → Phase → Fin n → Fin m → Ct
attribute [instance] Form.ct Form.ph
variable {n m : ℕ} {Φ : Form n m}
/-- What the evaluator does not see. A world holds all that signers and coordinator keep from earlier runs. secret j is the
place of secret j among its candidates. A run starts, shows its public data, takes the evaluator's ciphertexts, and ends with
the event or without it. -/
structure Signers (Φ : Form n m) where
  World : Type
  secret : Fin n → Fin m
  phase : Φ.Ct →+ Φ.Phase
  start : World → PMF (Φ.Public × World)
  finish : Φ.Ct → World → PMF (Bool × World)
variable (S : Signers Φ)
/-- One run, in which the evaluator hands out hand u R. -/
def Signers.run (hand : Φ.Public → Φ.Phase → Φ.Ct) (w : S.World) : PMF (Bool × S.World) := do
  let (u, w') ← S.start w; let R ← Φ.draw u
  S.finish (hand u R) w'
/-- The chance of the event in this run, over all its coins. -/
def Signers.chance (hand : Φ.Public → Φ.Phase → Φ.Ct) (w : S.World) : ℝ := (((S.run hand w).map Prod.fst) true).toReal
/-- The public data and vectors that can occur. -/
def Signers.Occurs (u : Φ.Public) (R : Φ.Phase) : Prop :=
  (∃ w w', (u, w') ∈ (S.start w).support) ∧ R ∈ (Φ.draw u).support
/-- The phases of what the evaluator hands out lie within β of the true ones plus d R. -/
def Signers.Near (β : ℝ) (d : ℤ) (hand : Φ.Public → Φ.Phase → Φ.Ct) : Prop :=
  ∀ u R, S.Occurs u R → ‖S.phase (hand u R) - (S.phase (Φ.truth u) + d • R)‖ ≤ β
/-- (L) The phases of d_{j,a} lie within β of (x_j - a) R. -/
def Signers.Linear (β : ℝ) : Prop := ∀ j a u R, S.Occurs u R →
  ‖S.phase (Φ.shift u R j a) - (Φ.candidate j (S.secret j) - Φ.candidate j a) • R‖ ≤ β
/-- (F) Near the true phases the event has chance p or more, after any earlier runs. -/
def Signers.Forgiving (β p : ℝ) : Prop := ∀ hand w, S.Near β 0 hand → p ≤ S.chance hand w
/-- (S) Near the true phases plus d R, for a difference d of two candidates, the event has chance ε or less. -/
def Signers.Sensitive (β ε : ℝ) : Prop := ∀ j a a' hand w, a ≠ a' →
  S.Near β (Φ.candidate j a - Φ.candidate j a') hand → S.chance hand w ≤ ε

/-! ## The attacks -/
/-- An attack names a secret and a candidate for each run, and sees whether the event happened. -/
abbrev Attack (n m : ℕ) := Prog (Fin n × Fin m) fun _ => Bool
/-- The result of an attack and the number of its runs, from the world w. In each run the evaluator hands out the true
ciphertexts plus d_{j,a}. -/
def Signers.outcome {α : Type} (X : Attack n m α) (w : S.World) : PMF (α × ℕ) :=
  (lawWith (fun x s => (S.run (fun u R => Φ.truth u + Φ.shift u R x.1 x.2) s.1).map fun r => (r.1, r.2, s.2 + 1)) X (w, 0)).map
    fun r => (r.1, r.2.2)
/-- One cycle through a list of candidates, up to the first event. -/
def scan (j : Fin n) : List (Fin m) → Attack n m (Option (Fin m))
  | [] => pure none
  | a :: l => do if ← call (j, a) then pure (some a) else scan j l
/-- For each secret, at most K cycles through all candidates. -/
def cycling (K : ℕ) : Attack n m (Fin n → Option (Fin m)) := each n fun j => firstSome (scan j (List.finRange m)) K
/-- For each secret, r runs on each candidate. It takes the first candidate with more than θ events. -/
def voting (r : ℕ) (θ : ℝ) : Attack n m (Fin n → Option (Fin m)) := each n fun j =>
  (fun v => (List.finRange m).find? fun a => θ < #{k | v a k = true}) <$> each m fun a => each r fun _ => call (j, a)
/-- The mean number of runs. -/
def runs {α : Type} (l : PMF (α × ℕ)) : ℝ≥0∞ := mean l fun y => y.2
/-- The chance of an event on the result. -/
def chance {α : Type} (l : PMF (α × ℕ)) (P : α → Prop) : ℝ≥0∞ := l.toOuterMeasure {y | P y.1}

/-! ## The claims -/
/-- The first attack takes n m / p runs or fewer in the mean, names a wrong candidate with chance at most ε n m / p, and
leaves a secret open with chance at most n (1 - p) ^ K. -/
def Cycles : Prop := ∀ (n m : ℕ) (Φ : Form n m) (S : Signers Φ) (β p ε : ℝ) (K : ℕ) (w : S.World), 0 < p →
  S.Linear β → S.Forgiving β p → S.Sensitive β ε → let l := S.outcome (cycling K) w
  runs l ≤ .ofReal (n * m / p) ∧
  chance l (fun x => ∃ j a, x j = some a ∧ a ≠ S.secret j) ≤ .ofReal (ε * n * m / p) ∧
  chance l (fun x => ∃ j, x j = none) ≤ .ofReal (n * (1 - p) ^ K)
/-- For uniform secrets the mean is at most n (m / p - (m - 1) / 2). The signers and their first world may depend on the
secrets in any way. (S) is not needed. -/
def Uniform : Prop := ∀ (n m : ℕ) (Φ : Form n (m + 1)) (S : (Fin n → Fin (m + 1)) → Signers Φ) (β p : ℝ) (K : ℕ)
  (w : ∀ x, (S x).World), 0 < p → (∀ x, (S x).secret = x ∧ (S x).Linear β ∧ (S x).Forgiving β p) →
  mean (unif _) (fun x => runs ((S x).outcome (cycling K) (w x))) ≤ .ofReal (n * ((m + 1) / p - m / 2))
/-- For any gap p > ε, the second attack takes n m r runs and misses a secret with chance at most
n m exp(-r (p - ε) ^ 2 / 2). -/
def Votes : Prop := ∀ (n m : ℕ) (Φ : Form n m) (S : Signers Φ) (β p ε : ℝ) (r : ℕ) (w : S.World), ε < p →
  S.Linear β → S.Forgiving β p → S.Sensitive β ε → let l := S.outcome (voting r (r * (p + ε) / 2)) w
  (∀ y ∈ l.support, y.2 = n * m * r) ∧
  chance l (fun x => ∃ j, x j ≠ some (S.secret j)) ≤ .ofReal (n * m * Real.exp (-r * (p - ε) ^ 2 / 2))
end Graupel.Outside.Phases
