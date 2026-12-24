import Common.Oracle
import Common.Dist
import Glaze.Statement.Forced

/-! # Glaze with fewer verifiers: each proof goes to `f` signers

In Glaze's last step a signer checks the proof of every other signer before its response leaves. The variant asks less.
A signer set `S` has `n ≥ f + 1` members in a cyclic order, and at most `f` of them are cheaters. For the called attempt
`k` the coordinator sends the *score list*: one pair `(o_j, ℓ_j)` for each member `j`, its padded score and its share of
the link. Three rules replace the checks of the last step.

* (V1) The label of the response masks is a hash of the transcript of the pool, the content, `k` and the score list.
* (V2) A party checks that its own pair in the list is the one that it sent, that the listed shares of the link sum to its
  link `ℓ_k`, and that the sum `v` of the listed scores lies in the window.
* (V3) It checks the proofs of the `f` members before it in the cyclic order, against the listed pairs.

**Lemma V** says (a) that an honest answer is uniform given the past, all nonces and all shares, unless all other honest
signers have answered under its label, and (b) that at this last answer the listed scores sum to the true scores of the
honest signers, the proved scores of the cheaters and the secret exponential `E_k`, and `v` lies in the window.

* The count (`Ring`, `RingExact`): `d` verifiers leave no member of a coalition of at most `d` unchecked, and `f - 1`
  verifiers fail against exactly the `n` coalitions of `f` members in a row.
* Part (a) (`Masked`): against every program that chooses the labels and the values under the masks, pairwise masks give
  the distribution of a simulator that answers uniformly until the last honest answer under a label.
* Part (b) (`TrueTotal`, `TrueTotalChance`, `ManyPools`): the total is true unless the toss `λ'` fits a false sum, which has
  chance at most `|F|⁻⁴` for each attempt. With the relation of the forced radius, the cheaters' part of the total lies in
  `[a⁻, a⁺]` (`CheatersTotal`, `ProvedTotal`).
* Glaze's own rule (`OneView`): a signer that checks all other proofs holds a true total by itself. This is the second
  clause of Lemma 4 (b) of Glaze's proof. Its first clause, that each honest pair is that party's own, is the premise
  `OwnPairs`, and the chance of the exception is that of `ManyPools`.

**Model, and what is a premise.** No hash, proof system or engine is modelled. Their properties enter as Lemma V of `proofs/glaze-variants.md` takes them.
* In `Masked` the masks of honest pairs are independent uniform values, one for each label and pair, and a party answers
  once under a label (Lemma 7 of Glaze's proof, `proofs/glaze.md`). A label names its set of honest signers before the run, so `L` stands for the
  inputs of the hash in V1. The program stands for the adversary together with all nonces, shares and masks shared with
  cheaters, so it chooses each unmasked value itself.
* In `TrueTotal` the premises are named. All honest members have passed the rules under one label (`Released`) and sent
  true pairs (`Honest`). Labels of honest views do not collide (`Distinct`). Proofs are sound on values that the game reads
  from the roots (`Sound`, Lemmas P and 8 of Glaze's proof). One honest signer holds a true link (`TrueLink`, Lemma 4 (a)
  of Glaze's proof, or the premise on the engine). For the chance, these values are fixed before a uniform toss (`Complete`,
  Lemma 8 (b) of Glaze's proof).
* The bounds price the toss alone. That a premise fails costs more, and is priced in the proofs: `2 P⁻³` for each run of the engine for a false link and about
  `Q_h 2⁻¹⁹⁸` for a false proof in `proofs/glaze.md`, and `Q_h² 2⁻⁵¹³` for a collision of labels in `proofs/glaze-variants.md`.
* Parts (a) and (b) are two claims on two models. That the last answer of (a) is the moment `Released` of (b), and that the
  tosses of `ManyPools` are those of the scenes, is said here and not proved.
* The relation, the honest scores and the window are free fields of a scene. So `TrueTotal` adds to its premises that all
  honest members hold one list and that `d₀ = 0`, and `OneView` adds the latter only. That the relation reads values fixed before the toss, and a challenge
  that does not depend on it, is Lemma 8 of Glaze's proof.
* All views are on one set `S`, numbered by `ZMod n` in its cyclic order, since the label fixes the pool and so the set.
  Scores lie in any field `F`, where Glaze's proof has the integers modulo a prime `P` of 44 bits. That a proved score is a
  small integer is a premise of `CheatersTotal` (the range checks of the relation), and no claim lifts the test on the
  window from `F` to the integers (the abort at totals beyond 11 nats in Game 7 of that proof). -/
noncomputable section
namespace Glaze
open Finset Common Classical
open scoped ENNReal

/-! ## The ring of verifiers -/
section Ring
variable {n : ℕ}

/-- The `d` members before `i` in the cyclic order, whose proofs `i` checks. -/
def before (d : ℕ) (i : ZMod n) : Finset (ZMod n) := (Icc 1 d).image fun t : ℕ => i - t

/-- The member `j` of the coalition `C` is unchecked: each member that checks its proof lies in `C`. -/
def Unchecked (d : ℕ) (C : Finset (ZMod n)) (j : ZMod n) : Prop := j ∈ C ∧ ∀ i, j ∈ before d i → i ∈ C

/-- The `f` members in a row that start at `j`. -/
def row (f : ℕ) (j : ZMod n) : Finset (ZMod n) := (range f).image fun t : ℕ => j + t

/-- **`d` verifiers bear `d` cheaters**, for each `d` up to `n - 1`. A member checks `d` proofs, none of them its own, and
no coalition of at most `d` members has an unchecked member. -/
def Ring : Prop := ∀ (n d : ℕ) [NeZero n], d < n →
  (∀ i : ZMod n, (before d i).card = d ∧ i ∉ before d i) ∧
  ∀ C : Finset (ZMod n), C.card ≤ d → ∀ j, ¬ Unchecked d C j

/-- **The count is exact.** With `f - 1` verifiers, a coalition of `f` members has an unchecked member `j` exactly when it
is the row that starts at `j`, and `n` coalitions of `f` members have an unchecked member. -/
def RingExact : Prop := ∀ (n f : ℕ) [NeZero n], 1 ≤ f → f < n →
  (∀ C : Finset (ZMod n), C.card = f → ∀ j, Unchecked (f - 1) C j ↔ C = row f j) ∧
  ((powersetCard f univ).filter fun C : Finset (ZMod n) => ∃ j, Unchecked (f - 1) C j).card = n
end Ring

/-! ## Part (a): answers under pairwise masks -/
section Masks
variable {N : ℕ} {L Γ : Type} [AddCommGroup Γ]

/-- One mask for each label and pair of parties. The entry at `i < j` serves the pair, and the others are never read. -/
abbrev Masks (N : ℕ) (L Γ : Type) := L → Fin N → Fin N → Γ

/-- What party `i` adds to its value under the label `ℓ`, whose honest signers are `H ℓ`: the mask of each honest pair,
added by the lesser party and subtracted by the greater. -/
def padOf (H : L → Finset (Fin N)) (m : Masks N L Γ) (ℓ : L) (i : Fin N) : Γ :=
  ∑ j ∈ H ℓ, if i < j then m ℓ i j else if j < i then -m ℓ j i else 0

/-- A request: `party` answers under `label` with `value`, its response with the masks that it shares with cheaters. -/
structure Request (N : ℕ) (L Γ : Type) where
  party : Fin N
  label : L
  value : Γ

/-- For each label and party, the value and the answer, once the party has answered. -/
abbrev Book (N : ℕ) (L Γ : Type) := L → Fin N → Option (Γ × Γ)

/-- The party is an honest signer of the label and has not answered under it. Other requests are refused. -/
def Request.Allowed (H : L → Finset (Fin N)) (b : Book N L Γ) (x : Request N L Γ) : Prop :=
  x.party ∈ H x.label ∧ b x.label x.party = none

/-- All other honest signers have answered under the label. -/
def Request.Last (H : L → Finset (Fin N)) (b : Book N L Γ) (x : Request N L Γ) : Prop :=
  ∀ j ∈ H x.label, j ≠ x.party → b x.label j ≠ none

/-- The book after the answer `a` to the request `x`. -/
def Request.noted (b : Book N L Γ) (x : Request N L Γ) (a : Γ) : Book N L Γ :=
  fun ℓ j => if ℓ = x.label ∧ j = x.party then some (x.value, a) else b ℓ j

/-- The sum of all honest values under the label, less the earlier answers. -/
def Request.closing (H : L → Finset (Fin N)) (b : Book N L Γ) (x : Request N L Γ) : Γ :=
  x.value + ∑ j ∈ (H x.label).erase x.party, (b x.label j).elim 0 fun p => p.1 - p.2

/-- The protocol: all masks are drawn at the start, and an answer is the value plus the party's masks. -/
def masked [Fintype L] [Fintype Γ] (H : L → Finset (Fin N)) : Env (Request N L Γ) fun _ => Option Γ where
  σ := Masks N L Γ × Book N L Γ
  start := (Common.unif (Masks N L Γ)).map fun m => (m, fun _ _ => none)
  answer x s := .pure <|
    if x.Allowed H s.2 then
      (some (x.value + padOf H s.1 x.label x.party), s.1, x.noted s.2 (x.value + padOf H s.1 x.label x.party))
    else (none, s)

/-- The simulator: an answer is a fresh uniform value, apart from the last one under a label, which completes the sum
of the answers to the sum of the values. -/
def simulated [Fintype Γ] (H : L → Finset (Fin N)) : Env (Request N L Γ) fun _ => Option Γ where
  σ := Book N L Γ
  start := .pure fun _ _ => none
  answer x b :=
    if x.Allowed H b then
      (if x.Last H b then .pure (x.closing H b) else Common.unif Γ).map fun a => (some a, x.noted b a)
    else .pure (none, b)

/-- **Lemma V (a).** Every program that chooses parties, labels and values after all that it has seen gets one
distribution of results from the protocol and from the simulator. -/
def Masked : Prop := ∀ (N : ℕ) (L Γ α : Type) [Fintype L] [AddCommGroup Γ] [Fintype Γ] (H : L → Finset (Fin N))
  (A : Prog (Request N L Γ) (fun _ => Option Γ) α), (masked H).law A = (simulated H).law A
end Masks

/-! ## Part (b): the total at the last answer -/
section Totals
variable {n : ℕ} {F Pool Content K Label : Type} [Field F] [NeZero n]

/-- A pair of the score list: a padded score and a share of the link. The same type holds the offsets `(d₀, d')`. -/
abbrev Listed (F : Type) := F × (Fin 4 → F)

/-- What the game knows of one attempt when the list of roots completes. -/
structure Entries (n : ℕ) (F : Type) where
  /-- The secret exponential `E_k`. -/
  coin : F
  /-- The masks `μ_k`. -/
  mask : Fin 4 → F
  /-- The value that member `j` hashed into its leaf as its share of `E_k`. -/
  hashedCoin : ZMod n → F
  /-- The values that member `j` hashed into its leaf as its shares of `μ_k`. -/
  hashedMask : ZMod n → Fin 4 → F

/-- The true pair of member `j` for the score `θ` and the toss `λ'`: its hashed share of `E_k` plus `θ`, and its hashed
share of `μ_k + λ' E_k`. -/
def Entries.pair (a : Entries n F) (toss : Fin 4 → F) (j : ZMod n) (θ : F) : Listed F :=
  (a.hashedCoin j + θ, fun t => a.hashedMask j t + toss t * a.hashedCoin j)

/-- The true link `μ_k + λ' E_k`. -/
def Entries.link (a : Entries n F) (toss : Fin 4 → F) : Fin 4 → F := fun t => a.mask t + toss t * a.coin

/-- `(d₀, d')`: how far the sums of the hashed values lie from `(E_k, μ_k)`. -/
def Entries.off (a : Entries n F) : Listed F := (∑ j, a.hashedCoin j - a.coin, fun t => ∑ j, a.hashedMask j t - a.mask t)

/-- The toss fits a false sum: `d₀ ≠ 0` and `d' + λ' d₀ = 0`. -/
def Fits (d : Listed F) (toss : Fin 4 → F) : Prop := d.1 ≠ 0 ∧ ∀ t, d.2 t + toss t * d.1 = 0

/-- What an honest signer holds when it answers, and what the label hashes. -/
structure View (n : ℕ) (F Pool Content K : Type) where
  /-- The transcript of the pool: roots, commitments and openings of the toss, and opened links. -/
  pool : Pool
  content : Content
  attempt : K
  /-- The score list. -/
  list : ZMod n → Listed F

/-- The moment of the last honest answer under a label. The fields on single members are read at honest members alone. -/
structure Scene (n : ℕ) (F Pool Content K Label : Type) where
  cheaters : Finset (ZMod n)
  /-- The hash of rule V1. -/
  label : View n F Pool Content K → Label
  /-- The toss `λ'` that a transcript gives. -/
  toss : Pool → Fin 4 → F
  /-- The opened link `ℓ_k` in a transcript. -/
  link : Pool → K → Fin 4 → F
  /-- The values behind the roots of a transcript, as the game reads them, with the true coin of the attempt. -/
  entries : Pool → K → Entries n F
  window : Set F
  /-- The scores that the proved relation allows to a member, on this pool, content and attempt. -/
  relation : Pool → Content → K → ZMod n → F → Prop
  view : ZMod n → View n F Pool Content K
  /-- The true score of an honest member, with its dither. -/
  score : ZMod n → F
  /-- The pair that an honest member sent for the attempt. -/
  sent : ZMod n → Listed F
  /-- Member `i` accepted the leaf and proof of member `j`, on its own view and against the listed pair. -/
  accepts : ZMod n → ZMod n → Prop

namespace Scene
variable (s : Scene n F Pool Content K Label)

/-- The values behind the view of member `i`. -/
def entriesAt (i : ZMod n) : Entries n F := s.entries (s.view i).pool (s.view i).attempt
/-- The toss in the view of member `i`. -/
def tossAt (i : ZMod n) : Fin 4 → F := s.toss (s.view i).pool
/-- The link in the view of member `i`. -/
def linkAt (i : ZMod n) : Fin 4 → F := s.link (s.view i).pool (s.view i).attempt
/-- `v`, the sum of the scores in the list of member `i`. -/
def total (i : ZMod n) : F := ∑ j, ((s.view i).list j).1

/-- Member `i` passes rules V2 and V3 with `d` proofs to check. -/
def Passes (d : ℕ) (i : ZMod n) : Prop :=
  (s.view i).list i = s.sent i ∧ ∑ j, ((s.view i).list j).2 = s.linkAt i ∧ s.total i ∈ s.window ∧
  ∀ j ∈ before d i, s.accepts i j

/-- All honest members have passed the rules and answered under one label. -/
def Released (d : ℕ) : Prop := ∃ ℓ, ∀ i ∉ s.cheaters, s.Passes d i ∧ s.label (s.view i) = ℓ

/-- An honest member sends its true pair, on the values under its own root. -/
def Honest : Prop := ∀ i ∉ s.cheaters, s.sent i = (s.entriesAt i).pair (s.tossAt i) i (s.score i)

/-- No collision of labels among the views of honest members. -/
def Distinct : Prop := ∀ i ∉ s.cheaters, ∀ j ∉ s.cheaters, s.label (s.view i) = s.label (s.view j) → s.view i = s.view j

/-- A cheater's proof that an honest member accepts is true of the values behind the roots: the listed pair is the true
pair for some score that the relation allows. -/
def Sound : Prop := ∀ i ∉ s.cheaters, ∀ j ∈ s.cheaters, s.accepts i j →
  ∃ θ, s.relation (s.view i).pool (s.view i).content (s.view i).attempt j θ ∧
    (s.view i).list j = (s.entriesAt i).pair (s.tossAt i) j θ

/-- One honest member holds a true link. -/
def TrueLink : Prop := ∃ i ∉ s.cheaters, s.linkAt i = (s.entriesAt i).link (s.tossAt i)

/-- The premises of part (b), for `f` verifiers and at most `f` cheaters. -/
def Premises (f : ℕ) : Prop := s.cheaters.card ≤ f ∧ s.Released f ∧ s.Honest ∧ s.Distinct ∧ s.Sound ∧ s.TrueLink

/-- In the view of member `i`, the listed scores sum to `E_k` plus the true scores of the honest members and scores that the
relation allows to the cheaters, and this sum lies in the window. -/
def TotalAt (i : ZMod n) : Prop :=
  ∃ θ : ZMod n → F, (∀ j ∉ s.cheaters, θ j = s.score j) ∧
    (∀ j ∈ s.cheaters, s.relation (s.view i).pool (s.view i).content (s.view i).attempt j (θ j)) ∧
    s.total i = ∑ j, θ j + (s.entriesAt i).coin ∧ s.total i ∈ s.window

/-- The conclusion of part (b), read in the view of the honest member `i`: all honest members hold this view, and its
total is true. -/
def TotalHolds (i : ZMod n) : Prop := (∀ j ∉ s.cheaters, s.view j = s.view i) ∧ s.TotalAt i

/-- A reply in the name of an honest member, accepted by the honest member `i`, has that member's own true pair (Lemma P (d) of `proofs/glaze.md`, on the roots
and toss that Lemma 4 (a) makes common). -/
def OwnPairs (i : ZMod n) : Prop :=
  ∀ j ∉ s.cheaters, s.accepts i j → (s.view i).list j = (s.entriesAt i).pair (s.tossAt i) j (s.score j)

/-- A pool has at most one list of roots on which all honest members opened their part of the toss. A transcript that
all of them hold has this list, with the values `a` that the game read then, and the toss `toss` that followed. -/
def Complete (a : K → Entries n F) (toss : Fin 4 → F) : Prop :=
  ∀ τ, (∀ i ∉ s.cheaters, (s.view i).pool = τ) → s.entries τ = a ∧ s.toss τ = toss
end Scene

/-- **Lemma V (b), with no chance in it.** Under the premises, the total is true unless the toss fits a false sum. -/
def TrueTotal : Prop := ∀ (n f : ℕ) [NeZero n] (F Pool Content K Label : Type) [Field F]
  (s : Scene n F Pool Content K Label), f < n → s.Premises f →
  ∀ i ∉ s.cheaters, ¬ Fits (s.entriesAt i).off (s.tossAt i) → s.TotalHolds i

/-- **Lemma 4 (b) of Glaze's proof, with no chance in it.** Let one honest member check the proofs of all `n - 1` others and
pass, and let its link be true. Then its total is true unless the toss fits a false sum, whatever the number of cheaters
and whatever the other members hold. -/
def OneView : Prop := ∀ (n : ℕ) [NeZero n] (F Pool Content K Label : Type) [Field F]
  (s : Scene n F Pool Content K Label), s.Honest → s.Sound → ∀ i ∉ s.cheaters, s.OwnPairs i → s.Passes (n - 1) i →
  s.linkAt i = (s.entriesAt i).link (s.tossAt i) → ¬ Fits (s.entriesAt i).off (s.tossAt i) → s.TotalAt i

/-- **Lemma V (b), for one pool.** Draw the values of all attempts `K` of a pool from any distribution, then a uniform
toss, then the scene from any distribution that may read both. The chance that the premises hold and the total is false
is at most `|K| / |F|⁴`. -/
def TrueTotalChance : Prop := ∀ (n f : ℕ) [NeZero n] (F Pool Content K Label : Type) [Field F] [Fintype F] [Fintype K]
  (past : PMF (K → Entries n F)) (later : (K → Entries n F) → (Fin 4 → F) → PMF (Scene n F Pool Content K Label)),
  f < n →
  (past.bind fun a => (Common.unif (Fin 4 → F)).bind fun toss => (later a toss).map fun s =>
    s.Premises f ∧ s.Complete a toss ∧ ∃ i ∉ s.cheaters, ¬ s.TotalHolds i) True ≤
    (Fintype.card K : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 4

/-- The tosses of many pools. A call names the offsets `(d₀, d')` of all attempts of a pool and gets a fresh uniform toss.
The state records whether some toss has fitted a false sum. -/
def tosses (F : Type) [Field F] [Fintype F] (x : List (Listed F)) (fitted : Prop) : PMF ((Fin 4 → F) × Prop) :=
  (Common.unif (Fin 4 → F)).map fun toss => (toss, fitted ∨ ∃ d ∈ x, Fits d toss)

/-- On each path the lists in the program's calls have at most `m` entries in all. -/
def Attempts {X Y α : Type} : Prog (List X) (fun _ => Y) α → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, m => ∀ b ∈ p.support, Attempts (k b) m
  | .ask x k, m => x.length ≤ m ∧ ∀ r, Attempts (k r) (m - x.length)

/-- **Over all pools.** A program that chooses the offsets of each pool after all earlier tosses, for at most `m` attempts
in all, meets a toss that fits a false sum with chance at most `m / |F|⁴`. -/
def ManyPools : Prop := ∀ (F α : Type) [Field F] [Fintype F] (A : Prog (List (Listed F)) (fun _ => Fin 4 → F) α) (m : ℕ),
  Attempts A m → ((lawWith (tosses F) A False).map Prod.snd) True ≤ (m : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ^ 4

/-- **The cheaters' total lies in `[a⁻, a⁺]`.** Let each cheater's proved score be an integer `z` in the unit `u`, read in
`F`, that meets the relation of the forced radius: `|u z + B²/2 - β ρ ξ| ≤ ε` for a radius `ρ` between the ends of its
interval. Then the cheaters' total is an integer `a`, read in `F`, with `u a` between the least and the largest total of
`Cheaters`. -/
def CheatersTotal : Prop := ∀ (n : ℕ) (F : Type) [Field F] (C : Finset (ZMod n)) (θ : ZMod n → F) (u B ε : ℝ)
  (β lo hi ξ : ZMod n → ℝ),
  (∀ j ∈ C, 0 ≤ β j ∧ 0 ≤ lo j ∧ ∃ (z : ℤ) (ρ : ℝ), θ j = z ∧ lo j ≤ ρ ∧ ρ ≤ hi j ∧
    |u * z + B ^ 2 / 2 - β j * ρ * ξ j| ≤ ε) →
  ∃ a : ℤ, ∑ j ∈ C, θ j = a ∧ ∑ j ∈ C, (-B ^ 2 / 2 - ε - β j * excess (lo j) (hi j) (-ξ j)) ≤ u * a ∧
    u * a ≤ ∑ j ∈ C, (-B ^ 2 / 2 + ε + β j * excess (lo j) (hi j) (ξ j))

/-- **The two joined.** Let the total at member `i` be true, as `TrueTotal` and `OneView` give it, and let each score that the
relation allows to a cheater meet the relation of the forced radius. Then the listed scores sum to `E_k` plus the honest
scores plus an integer `a` with `u a` in `[a⁻, a⁺]`. -/
def ProvedTotal : Prop := ∀ (n : ℕ) [NeZero n] (F Pool Content K Label : Type) [Field F]
  (s : Scene n F Pool Content K Label) (i : ZMod n) (u B ε : ℝ) (β lo hi ξ : ZMod n → ℝ), s.TotalAt i →
  (∀ j ∈ s.cheaters, 0 ≤ β j ∧ 0 ≤ lo j ∧ ∀ θ, s.relation (s.view i).pool (s.view i).content (s.view i).attempt j θ →
    ∃ (z : ℤ) (ρ : ℝ), θ = z ∧ lo j ≤ ρ ∧ ρ ≤ hi j ∧ |u * z + B ^ 2 / 2 - β j * ρ * ξ j| ≤ ε) →
  ∃ a : ℤ, s.total i = (s.entriesAt i).coin + ∑ j ∈ s.cheatersᶜ, s.score j + a ∧
    ∑ j ∈ s.cheaters, (-B ^ 2 / 2 - ε - β j * excess (lo j) (hi j) (-ξ j)) ≤ u * a ∧
    u * a ≤ ∑ j ∈ s.cheaters, (-B ^ 2 / 2 + ε + β j * excess (lo j) (hi j) (ξ j))
end Totals

end Glaze
