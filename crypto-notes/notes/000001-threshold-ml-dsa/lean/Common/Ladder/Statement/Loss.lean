import Common.Hardness
/-! # What it costs to replace one distribution by another

A proof by games swaps a distribution for a near one, once or at each of many adaptive steps. These claims give the
price in the three usual currencies: an added statistical distance, a factor (ratio of masses), and a factor with a
power (Rényi divergence), which suits search problems such as forgery. -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A β : Type} {R : Q → Type}

/-- The probability that `win` holds when `pre` runs first and a value is then drawn from `χ`, which may depend on the
result of `pre`. -/
def under (E : Env Q R) (pre : Prog Q R A) (χ : A → PMF β) (win : A → β → Prog Q R Prop) : ℝ :=
  E.Pr do let a ← pre; win a (← sample (χ a))
/-- One swap, anywhere in a game. -/
def Swap : Prop := ∀ (Q A β : Type) (R : Q → Type) (E : Env Q R) (pre : Prog Q R A) (χ χ' : A → PMF β) win,
  (∀ ε : ℝ, (∀ x, statDist (χ x) (χ' x) ≤ ε) → 0 ≤ ε → |under E pre χ win - under E pre χ' win| ≤ ε) ∧
  (∀ k : ℝ, 0 ≤ k → (∀ x, RatioLe (.ofReal k) (χ x) (χ' x)) → under E pre χ win ≤ k * under E pre χ' win) ∧
  ∀ a r : ℝ, 1 < a → 0 ≤ r → (∀ x, renyi a (χ x) (χ' x) ≤ .ofReal r) →
    under E pre χ win ≤ r ^ (1 / a) * under E pre χ' win ^ (1 - 1 / a)
/-- The same for one event under two distributions. -/
def Events : Prop := ∀ (β : Type) (p p' : PMF β) (X : Set β),
  (p.toOuterMeasure X).toReal ≤ (p'.toOuterMeasure X).toReal + statDist p p' ∧
  (∀ k, RatioLe k p p' → p.toOuterMeasure X ≤ k * p'.toOuterMeasure X) ∧
  ∀ a : ℝ, 1 < a → renyi a p p' ≠ ⊤ → p.toOuterMeasure X ^ a ≤ renyi a p p' * p'.toOuterMeasure X ^ (a - 1)
/-- Many adaptive swaps. Two hosts differ only at the calls that `o` marks, by a bounded amount in each state, and the
program makes at most `N` such calls. Distances add, and factors multiply. -/
def Chain : Prop := ∀ (Q α σ : Type) (R : Q → Type) (h h' : (x : Q) → σ → PMF (R x × σ)) (o : Q → Bool)
  (p : Prog Q R α) (N : ℕ) (s : σ), (∀ x s, ¬ o x → h x s = h' x s) → Law.Calls o p N →
  (∀ ε : ℝ, 0 ≤ ε → (∀ x s, statDist (h x s) (h' x s) ≤ ε) → statDist (lawWith h p s) (lawWith h' p s) ≤ N * ε) ∧
  (∀ k, (∀ x s, o x → RatioLe k (h x s) (h' x s)) → 1 ≤ k → RatioLe (k ^ N) (lawWith h p s) (lawWith h' p s)) ∧
  ∀ (a : ℝ) r, 1 < a → 1 ≤ r → (∀ x s, o x → renyi a (h x s) (h' x s) ≤ r) →
    renyi a (lawWith h p s) (lawWith h' p s) ≤ r ^ N
/-- Independent coordinates, and the image under a randomized map. -/
def Products : Prop := (∀ (β : Type) (n : ℕ) (p p' : Fin n → PMF β),
    statDist (each n p) (each n p') ≤ ∑ i, statDist (p i) (p' i) ∧
    (∀ k : Fin n → ℝ≥0∞, (∀ i, RatioLe (k i) (p i) (p' i)) → RatioLe (∏ i, k i) (each n p) (each n p')) ∧
    ∀ a : ℝ, 1 < a → renyi a (each n p) (each n p') ≤ ∏ i, renyi a (p i) (p' i)) ∧
  (∀ p1 p1' p2 p2', statDist (indep₂ p1 p2) (indep₂ p1' p2') ≤ ∑ i, statDist (p1 i) (p1' i) + ∑ i, statDist (p2 i) (p2' i) ∧
    (∀ k, (∀ i, RatioLe k (p1 i) (p1' i)) → (∀ i, RatioLe k (p2 i) (p2' i)) →
      RatioLe (k ^ 2816) (indep₂ p1 p2) (indep₂ p1' p2')) ∧
    ∀ (a : ℝ) r, 1 < a → (∀ i, renyi a (p1 i) (p1' i) ≤ r) → (∀ i, renyi a (p2 i) (p2' i) ≤ r) →
      renyi a (indep₂ p1 p2) (indep₂ p1' p2') ≤ r ^ 2816) ∧
  ∀ (β γ : Type) (p p' : PMF β) (f : β → PMF γ), statDist (p.bind f) (p'.bind f) ≤ statDist p p' ∧
    (∀ k, RatioLe k p p' → RatioLe k (p.bind f) (p'.bind f)) ∧
    ∀ a : ℝ, 1 < a → renyi a (p.bind f) (p'.bind f) ≤ renyi a p p'
/-- A test on the key that passes with probability `π` costs the factor `1/π`, or the distance `1 - π`. The clause on
forgery tests the secret alone. A test that reads the matrix is a case of `Swap`. -/
def Conditioned : Prop := (∀ (β : Type) (χ : PMF β) (test : β → Prop),
    RatioLe (χ.toOuterMeasure {x | test x})⁻¹ (given χ test) χ ∧
    statDist (given χ test) χ ≤ 1 - (χ.toOuterMeasure {x | test x}).toReal) ∧
  ∀ (W : World) full (χ : PMF Pair) (test : Pair → Prop) ω B (π : ℝ), 0 < π →
    .ofReal π ≤ χ.toOuterMeasure {x | test x} → W.nma full (given χ test) ω B ≤ W.nma full χ ω B / π

/-! ## Many keys -/
variable (Γ : SigScheme Q R) (E : Env Q R) {G : ℕ}
/-- UF-NMA with `G` independent keys: forge under any one of them. -/
def nmaMany (B : (Fin G → Γ.PK) → Prog Q R (Fin G × Bytes × Γ.Sig)) : ℝ := E.Pr do
  let k ← each G fun _ => Γ.keygen; let (g, m, s) ← B fun i => (k i).1
  Γ.verify (k g).1 m s
/-- The forger for one key that puts it at place `g` and makes the others itself. -/
def atKey (g : Fin G) (B : (Fin G → Γ.PK) → Prog Q R (Fin G × Bytes × Γ.Sig)) (pk : Γ.PK) : Prog Q R (Bytes × Γ.Sig) := do
  let k ← each G fun _ => Γ.keygen
  Prod.snd <$> B (update (fun i => (k i).1) g pk)
/-- A forger against `G` keys that names the key of each signing request. -/
abbrev ManyForger (G : ℕ) := (Fin G → Γ.PK) →
  Prog (Q ⊕ Fin G × Bytes) (Two R fun _ => Option Γ.Sig) (Fin G × Bytes × Γ.Sig)
/-- EUF-CMA with `G` independent keys. -/
def eufMany (B : ManyForger Γ G) : ℝ := E.Pr do
  let k ← each G fun _ => Γ.keygen
  let ((g, m, s), asked) ← (B fun i => (k i).1).serve (fun
    | .inl y, l => (·, l) <$> call y
    | .inr x, l => (·, x :: l) <$> Γ.sign (k x.1).2 x.2) ([] : List (Fin G × Bytes))
  pure ((← Γ.verify (k g).1 m s) ∧ (g, m) ∉ asked)
/-- The forger for one key that passes requests for place `g` to its oracle and signs for the others itself. -/
def atKeyCma (g : Fin G) (B : ManyForger Γ G) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let k ← (each G fun _ => Γ.keygen).via fun y => call (Sum.inl y)
  Prod.snd <$> (B (update (fun i => (k i).1) g pk)).via fun
    | .inl y => call (Sum.inl y)
    | .inr x => if x.1 = g then call (Sum.inr x.2) else (Γ.sign (k x.1).2 x.2).via fun y => call (Sum.inl y)
/-- `G` key generations cost a sum of `G` terms, where key generation calls no oracle. `ManyKeysOpen` adds corruption of keys
and the strong form. Where ExpandA is an oracle, the matrices are embedded first (`EmbedMany`). -/
def ManyKeys : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (E : Env Q R) (G : ℕ),
  Γ.keygen.Calls (fun _ => true) 0 →
  (∀ B, nmaMany Γ E B ≤ ∑ g : Fin G, Γ.nma E (atKey Γ g B)) ∧ ∀ B, eufMany Γ E B ≤ ∑ g : Fin G, Γ.euf E (atKeyCma Γ g B)
/-- A forger that may also ask for the secret key at a place. -/
abbrev OpenForger (G : ℕ) := (Fin G → Γ.PK) →
  Prog ((Q ⊕ Fin G × Bytes) ⊕ Fin G) (Two (Two R fun _ => Option Γ.Sig) fun _ => Γ.SK) (Fin G × Bytes × Γ.Sig)
/-- The answers of the game, with a log of requests and their answers, and a list of the opened places. -/
def openHost (k : Fin G → Γ.PK × Γ.SK) : (c : (Q ⊕ Fin G × Bytes) ⊕ Fin G) →
    List (Fin G × Bytes × Option Γ.Sig) × List (Fin G) →
    Prog Q R (Two (Two R fun _ => Option Γ.Sig) (fun _ => Γ.SK) c × List (Fin G × Bytes × Option Γ.Sig) × List (Fin G))
  | .inl (.inl y), l => (·, l) <$> call y
  | .inl (.inr x), l => (fun s => (s, (x.1, x.2, s) :: l.1, l.2)) <$> Γ.sign (k x.1).2 x.2
  | .inr i, l => pure ((k i).2, l.1, i :: l.2)
/-- Forgery under one of `G` keys that was never opened, in the ordinary or the strong form. -/
def openMany (strong : Bool) (B : OpenForger Γ G) : ℝ := E.Pr do
  let k ← each G fun _ => Γ.keygen
  let ((g, m, s), log, opened) ← (B fun i => (k i).1).serve (openHost Γ k) ([], [])
  pure ((← Γ.verify (k g).1 m s) ∧ g ∉ opened ∧ if strong then (g, m, some s) ∉ log else ∀ a, (g, m, a) ∉ log)
/-- The forger for one key at place `g`. If that place is opened, it answers with a key of its own, since the run then no
longer counts in the game with `G` keys. -/
def atKeyOpen (g : Fin G) (B : OpenForger Γ G) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let k ← (each G fun _ => Γ.keygen).via fun y => call (Sum.inl y)
  Prod.snd <$> (B (update (fun i => (k i).1) g pk)).via fun
    | .inl (.inl y) => call (Sum.inl y)
    | .inl (.inr x) => if x.1 = g then call (Sum.inr x.2) else (Γ.sign (k x.1).2 x.2).via fun y => call (Sum.inl y)
    | .inr i => pure (k i).2
/-- Opening whole keys among `G` independent ones costs nothing beyond the sum of `G` terms, where key generation calls no
oracle. The claim says nothing on parties that share one key. -/
def ManyKeysOpen : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (E : Env Q R) (G : ℕ) (B : OpenForger Γ G),
  Γ.keygen.Calls (fun _ => true) 0 →
  openMany Γ E false B ≤ ∑ g, Γ.euf E (atKeyOpen Γ g B) ∧ openMany Γ E true B ≤ ∑ g, Γ.suf E (atKeyOpen Γ g B)
end Common.Ladder
