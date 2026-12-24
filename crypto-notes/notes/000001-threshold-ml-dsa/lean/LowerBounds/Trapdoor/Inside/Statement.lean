import LowerBounds.Trapdoor.Fold.Statement
/-! # Or the verifier looks inside

`LowerBounds.Trapdoor.Statement` bounds merges whose inner prover calls no oracle. Here the inner prover may call the random
oracle too. A point is *hidden* if the inner prover asks it and the set-up did not. An attacker answers hidden points
from a private random table, also when the outer prover asks them. Its run is an honest run under another random oracle,
so a verifier that asks no hidden point accepts as before. The extractor then sees the signatures only through the inner
proof and the places at which the outer prover meets a hidden point. Two claims follow, where `ζ` sums all errors and
among them the chance `ε_v` that the verifier asks a hidden point.

* `InsideClaim`. Let the outer prover make at most `Q` calls, of which more than `Q'` fall on hidden points with chance
  at most `ε_o`. If the whole public transcript hides the signer that the extractor serves, then
  `log₂ card Y + (Q' + 1) log₂ (Q + 1) ≥ u · minBits κ β ζ`.
* `TaggedClaim`. Let all calls of the inner prover carry a public tag, and let `ε_v` count all tagged points that the
  set-up did not ask. If the view hides the signer, then `log₂ card Y ≥ u · minBits κ β ζ`.

So under a short inner proof and a transcript that does not mark the signer, the verifier asks hidden points with a chance
near the share of the entropy that the proof lacks, unless `ε_o` or the term for the places covers the gap. That term
must lie below `u · minBits`. At `Q = 2^33` and `Q' = 2^14` it has 540,705 bits, so at 25,590 bits a signature the first
claim binds from 22 private signers on, and the term costs 3% at 683. This is the argument of Hall-Andersen and Nielsen (ePrint 2022/542,
Result 3), carried to merges.

The oracle has finitely many points and uniform answers. The set-up's output lists the set-up's calls with their answers
(`Lists`). Other inner provers run first and count as part of the set-up, as in `LowerBounds.Trapdoor.Fold.Statement`.
Extraction is asked only beside the one attacker that is written out here, and strong unforgeability only of the one
forger. The attacker draws its table whole. A program may draw each entry at its first read: entries are independent and uniform and the run reads no others, so
it is the same run at the cost of its calls. The two premises are those of section 1 of `proofs/lower-bounds/trapdoor.md`, read for this attacker and this
forger. The bound is on security proofs and breaks no scheme. What is left out: running time, rewinding and quantum
programs. -/
noncomputable section
namespace LowerBounds.Trapdoor.Inside
open Classical Function Common
variable {Γ : Scheme} {u : ℕ} {X B α : Type}

/-! ## Programs that call the oracle -/

/-- A program whose calls are points of `X` with answers in `B`. -/
abbrev Calls (X B : Type) := Prog X fun _ => B
/-- A record of answers at some points. -/
abbrev Record (X B : Type) := X → Option B
/-- Runs a program, and notes each answer in the record. -/
def noting (p : Calls X B α) (T : Record X B) : Calls X B (α × Record X B) :=
  p.serve (fun x T => (fun b => (b, update T x (some b))) <$> call x) T
/-- Runs a program, and counts its calls at points of `K`. -/
def counting (K : X → Prop) (p : Calls X B α) : Calls X B (α × ℕ) :=
  p.serve (fun x n => (fun b => (b, if K x then n + 1 else n)) <$> call x) 0
/-- Runs a program, and lists its calls with their answers. -/
def logged : Calls X B α → Calls X B (α × List (X × B))
  | .ret a => .ret (a, [])
  | .draw p k => .draw p fun b => logged (k b)
  | .ask x k => .ask x fun b => (fun r => (r.1, (x, b) :: r.2)) <$> logged (k b)
/-- The function that follows the record where it has a value, and the table `g` elsewhere. -/
def fill (T : Record X B) (g : X → B) (x : X) : B := (T x).getD (g x)
/-- Answers calls at points of `K` from the table `g`, and passes the others on. -/
def shielded (K : X → Prop) (g : X → B) (p : Calls X B α) : Calls X B α :=
  p.via fun x => if K x then pure (g x) else call x
/-- The same for at most `n` calls at points of `K`. At the next one it stops and returns `idle`. -/
def capped (K : X → Prop) (g : X → B) (idle : α) : Calls X B α → ℕ → Calls X B α
  | .ret a, _ => .ret a
  | .draw p k, n => .draw p fun b => capped K g idle (k b) n
  | .ask x k, n => if K x then (if n = 0 then .ret idle else capped K g idle (k (g x)) (n - 1))
      else .ask x fun b => capped K g idle (k b) n

/-! ## A merge whose inner prover calls the oracle -/

variable [Fintype X] [Fintype B] [Nonempty B]
/-- The random oracle: each new point gets a uniform answer. -/
abbrev oracle (X B : Type) [Fintype B] [Nonempty B] : Env X fun _ => B := Env.random fun _ => unif B

/-- One merge, seen from one inner proof, as in `LowerBounds.Trapdoor.Merge`. Here all four programs call the oracle. -/
structure Asking (Γ : Scheme) (u : ℕ) (X B : Type) where
  msg : Fin u → Bytes
  PP : Type
  setup : (Fin u → Γ.PK) → Calls X B PP
  /-- The calls of the set-up with their answers, as its output lists them. -/
  listed : PP → Record X B
  Y : Type
  inner : PP → (Fin u → Γ.PK) → (Fin u → Γ.Sig) → Calls X B Y
  Out : Type
  outer : PP → (Fin u → Γ.PK) → Y → Calls X B Out
  verify : PP → (Fin u → Γ.PK) → Option Out → Calls X B Prop
  /-- Any fixed string, which the attacker sends if it stops. -/
  idle : Out

namespace Asking
variable (S : Asking Γ u X B)
/-- The plan, oracle, set-up and verifier as a `Merge`, which gives the real game, extractors, the extraction game and
views. Its provers are placeholders, which none of these read. -/
abbrev games : Merge Γ u where
  msg := S.msg
  X := X
  A _ := B
  oracle := oracle X B
  PP := S.PP
  setup := S.setup
  Y := Unit
  inner _ _ _ := PMF.pure ()
  Out := S.Out
  outer _ _ _ := pure S.idle
  verify := S.verify
/-- After an honest set-up, the list in its output is the oracle's table. -/
def Lists : Prop :=
  ∀ pks, ∀ r ∈ (lawWith (oracle X B).answer (S.setup pks) fun _ => none).support, S.listed r.1 = r.2
/-- A point is hidden if the record `T` after the inner prover's run holds it and the set-up's list does not. -/
def hidden (pp : S.PP) (T : Record X B) (x : X) : Prop := T x ≠ none ∧ S.listed pp x = none
/-- A tagged point that the set-up's list lacks. -/
def tagged (tag : X → Prop) (pp : S.PP) (_ : Record X B) (x : X) : Prop := tag x ∧ S.listed pp x = none

/-- What an honest run shows: the verdict, and how often the outer prover and the verifier asked a point of `K`. -/
structure Seen where
  accepted : Prop
  byOuter : ℕ
  byVerifier : ℕ
/-- The honest run after the set-up, where `K` names points from the set-up's output and the inner prover's record. -/
def run (K : S.PP → Record X B → X → Prop) (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) : Calls X B Seen := do
  let σ ← sample (each u fun i => distr (Γ.sign (k i).2 (S.msg i)))
  match allSome σ with
  | none => pure ⟨← S.verify pp (pub k) none, 0, 0⟩
  | some s =>
    let (y, T) ← noting (S.inner pp (pub k) s) (S.listed pp)
    let (o, n) ← counting (K pp T) (S.outer pp (pub k) y)
    let (v, m) ← counting (K pp T) (S.verify pp (pub k) (some o))
    pure ⟨v, n, m⟩
/-- The chance of an event in the honest run. -/
def honest (K : S.PP → Record X B → X → Prop) (event : Seen → Prop) : ℝ := (oracle X B).Pr do
  let k ← sample (keys Γ u)
  let pp ← S.setup (pub k)
  pure (event (← S.run K k pp))

/-- The provers of the first attacker. It draws a table, runs the inner prover on the list and the table alone, and
answers at most `Q'` calls of the outer prover at hidden points from the table. -/
abbrev shielding (Q' : ℕ) : Phase S.games where
  T := X → B
  run _ _ := sample (unif (X → B))
  Y := S.Y × Record X B
  inner a pks s := fixed (fill (S.listed a.1) a.2) (noting (S.inner a.1 pks s) (S.listed a.1))
  outer a pks y := capped (S.hidden a.1 y.2) a.2 S.idle (S.outer a.1 pks y.1) Q'
/-- The provers of the second attacker, which answers all tagged points outside the list from its table. -/
abbrev tagging (tag : X → Prop) : Phase S.games where
  T := X → B
  run _ _ := sample (unif (X → B))
  Y := S.Y
  inner a pks s := fixed (fill (S.listed a.1) a.2) (S.inner a.1 pks s)
  outer a pks y := shielded (S.tagged tag a.1 fun _ => none) a.2 (S.outer a.1 pks y)

variable {S}
/-- The attacker: it draws the table, signs with every key and runs these provers. -/
def attacker (F : Phase S.games) : S.games.Attacker := F.lift F.fold.honest
/-- The forger: the extractor beside that attacker, as in `Extractor.forger`. -/
def forger (F : Phase S.games) {j : Fin u} (E : Extractor S.games j) : Γ.Forger (Bytes × Γ.Sig) := (F.extractor E).forger
/-- The public transcript beside the attacker `A`: keys, set-up, the attacker's output, and its calls with the
extractor's answers. -/
def transcript {j : Fin u} (E : Extractor S.games j) (A : S.games.Attacker) :
    PMF (S.games.View × Option S.Out × List (X × B)) := distr do
  let k ← sample (keys Γ u)
  let (r, _) ← (do
    let (pp, st) ← E.start (pub k) (others k j)
    let (t, _) ← (logged (A (k, pp))).serve E.answer st
    pure ((k, pp), t)).serve (Γ.oracle (k j).2) []
  pure r

/-- The premises that both claims share: the list, completeness `δ`, the verifier's calls at points of `K`, extraction
`δ'` beside the attacker, and strong unforgeability `φ` for the forger. -/
structure Meets (K : S.PP → Record X B → X → Prop) (F : Phase S.games) (E : (j : Fin u) → Extractor S.games j)
    (δ εv δ' φ : ℝ) : Prop where
  lists : S.Lists
  complete : 1 - δ ≤ S.honest K fun r => r.accepted
  looks : S.honest K (fun r => 0 < r.byVerifier) ≤ εv
  extracts : ∀ j, S.games.accept (attacker F) - δ' ≤ (E j).extract (attacker F)
  strong : ∀ j, Γ.suf Env.closed (forger F (E j)) ≤ φ
end Asking
open Asking

/-! ## The claims -/

/-- **The verifier looks inside.** If the transcripts under any two extractors are within `ε`, the inner proof and the
places of the outer prover's calls at hidden points carry `minBits κ β ζ` bits for each private signer. -/
def InsideClaim : Prop :=
  ∀ {Γ : Scheme} {u : ℕ} {X B : Type} [Fintype X] [Fintype B] [Nonempty B] (S : Asking Γ u X B) [Fintype S.Y] [Nonempty S.Y]
    (E : (j : Fin u) → Extractor S.games j) (Q Q' : ℕ) (δ εv εo δ' φ ε κ β ζ : ℝ),
    Meets S.hidden (S.shielding Q') E δ εv δ' φ →
    (∀ pp pks y, (S.outer pp pks y).Calls (fun _ => true) Q) → S.honest S.hidden (fun r => Q' < r.byOuter) ≤ εo →
    (∀ j j', statDist (transcript (E j) (attacker (S.shielding Q'))) (transcript (E j') (attacker (S.shielding Q'))) ≤ ε) →
    KeysSpread S.games κ β → 0 ≤ κ → 0 < ζ → δ + δ' + φ + ε + εv + εo ≤ ζ →
    u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y) + (Q' + 1) * Real.logb 2 (Q + 1)

/-- **With a tag.** If the inner prover asks only tagged points and the views under any two extractors are within `ε`,
the inner proof itself carries `minBits κ β ζ` bits for each private signer. -/
def TaggedClaim : Prop :=
  ∀ {Γ : Scheme} {u : ℕ} {X B : Type} [Fintype X] [Fintype B] [Nonempty B] (S : Asking Γ u X B) [Fintype S.Y] [Nonempty S.Y]
    (tag : X → Prop) (E : (j : Fin u) → Extractor S.games j) (δ εv δ' φ ε κ β ζ : ℝ),
    Meets (S.tagged tag) (S.tagging tag) E δ εv δ' φ →
    (∀ pp pks s, (S.inner pp pks s).Calls (fun x => decide (¬ tag x)) 0) → Hides E ε →
    KeysSpread S.games κ β → 0 ≤ κ → 0 < ζ → δ + δ' + φ + ε + εv ≤ ζ →
    u * minBits κ β ζ ≤ Real.logb 2 (Fintype.card S.Y)

end LowerBounds.Trapdoor.Inside
