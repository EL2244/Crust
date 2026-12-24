import Graupel.Adaptive.Game
import Graupel.Statement.Release.Clear
import Graupel.Statement.Resharing.Game
import Graupel.Turns.Crew.Statement.OnRequest
import Graupel.Turns.Request.Statement.Scheme
import Graupel.Turns.Whole.Statement.Game
/-! # Graupel with a dealer that expands the signing key from a seed

The dealer of Statement/Setup draws ρ and the signing key s directly. The specified dealer expands both from a seed of 32
bytes, as KeyGen_internal of FIPS 204 does, and takes a new seed until the key test passes. The claims here price this
step for classical adversaries, in each game that starts from the dealer's keys. An adversary against the dealer with seeds
gives one against the dealer with direct draws, which runs it once and answers its calls on seeds by itself. A bound on a
good event, such as delivery, is read at the negated goal (Converse). StatementQuantum takes the step for quantum
adversaries. It is joined to the static bounds at a true release and to the bounds under adaptive corruption.

Two further random oracles stand for the expansion. The first gives ρ and ρ' from a seed, and the second gives a whole
key with uniform coefficients from ρ'. FIPS 204 reads both from H, on inputs of 34 and of 66 bytes, and samples the key by
rejection. The 32 bytes K that H gives beside ρ and ρ' are left out, since the dealer keeps ρ and s alone. No honest party
hashes 34 bytes with H. A digest μ of a message of two bytes hashes 66 bytes that start with tr. No claim takes the step to a
forger with one function H, and the case tr = ρ' has no term (Fips204.Main.derivedBack treats this step for a stock key). The
dealer stops after D seeds, and the adversary wins if none passes, so each D bounds a dealer with no cap. A game has one
key, and a call tests all keys at once if several are dealt.

Take 2 ^ 128 calls of the game's oracles and as many of these two, 2 ^ 64 messages, 128 seeds, ε = 2 ^ (-130.91) and all
advantages at zero. Then the bound at a true release, on ciphertexts or in the clear, moves from 2 ^ (-125.8) to
2 ^ (-125.4), where proofs/graupel.md has 2 ^ (-126.8). That of the forms with tokens and no approvers moves from 2 ^ (-130.2)
to 2 ^ (-127.3) (all computed, at the proved rate 3 / 4).

A game with a record beside the model needs a tie of its own. The two games at a true release have it here, the strong,
one-more, list and point games at a true release in Statement/Strong/Release/Seeded, and the games at a pass in
Turns/Request/Statement/Seeded, Turns/Crew/Statement/Pass/Dealers and Turns/Whole/Statement/Pass/Seeded. The games at a
true release under adaptive corruption have it in Adaptive/Quantum/Statement/StrongMore, and those after
tampering in AfterMore there, for the quantum bounds. The games at a true release across resharing have none, and neither
has any static game after tampering, at any count.

Not covered: the sampler of the key on bytes, the reference dealer's seed of 64 bytes for all its draws, and its other
samplers and redraws. -/
noncomputable section
namespace Graupel.KeySeed
open Classical Finset Function Common Common.Threshold

/-! ## The dealer -/
inductive Expand | seed (ξ : Key) | key (ρ' : Digest)
abbrev Expand.Ans : Expand → Type | seed _ => Key × Digest | key _ => Pair
def Expand.dist : (z : Expand) → PMF z.Ans | seed _ => unif _ | key _ => Stock.key
/-- One seed, its ρ and its key, if the key passes the test. -/
def expand : Prog Expand Expand.Ans (Option (Key × Pair)) := do
  let y ← call (Expand.seed (← sample (unif Key))); let s ← call (Expand.key y.2)
  pure (if KeyTest s then some (y.1, s) else none)
/-- keyGen, with ρ and s given. -/
def keyFrom (ρ : Key) (s : Pair) : Prog Oracle Oracle.Ans Keys := do
  let seed ← sample (unif Key)
  let A ← call (Oracle.expandA ρ); let a ← call (Oracle.halvesSk seed); let a' ← call (Oracle.halvesOk seed)
  let Γ ← sample (roundedGamma (gammaCentre s)); let g ← sample (each 5 fun _ => lockSecret)
  let sk ← sample rowsSk.secret; let ok ← sample rowsOk.secret
  let b ← sample (rowsSk.body a sk (payloadSk sk s Γ)); let b' ← sample (rowsOk.body a' ok (payloadOk sk s.1 g ok))
  pure ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩

/-! ## Games that start from the keys -/
/-- A game on the random oracles O, among them those of Graupel (up). start gives the adversary's input and the first state,
answer serves a move, and win is the verdict. -/
structure Keyed {O Q : Type} (RO : O → Type) (R : Q → Type) (I α : Type) where
  (σ : Type) (ν : (z : O) → PMF (RO z)) (up : (z : Oracle) → Prog O RO z.Ans) (start : Keys → Prog O RO (I × σ))
  (answer : (x : Q) → σ → Prog O RO (R x × σ)) (win : α → σ → Prog O RO Prop)
variable {O Q I α : Type} {RO : O → Type} {R : Q → Type} (G : Keyed RO R I α)
/-- The chance of a win with direct draws. -/
def Keyed.chance (A : I → Prog Q R α) : ℝ := (Env.random G.ν).Pr do
  let y ← keyGen.via G.up >>= G.start
  let r ← (A y.1).serve G.answer y.2
  G.win r.1 r.2
/-- An adversary that also calls the oracles of the expansion. -/
abbrev Searcher (R : Q → Type) (I α : Type) := I → Prog (Q ⊕ Expand) (Two R Expand.Ans) α
/-- The chance of a win with at most D seeds. aside answers the oracles of the expansion at random, with one table for
the dealer and the adversary. -/
def Keyed.seeded (D : ℕ) (A : Searcher R I α) : ℝ :=
  let low {β : Type} (p : Prog O RO β) : Prog (O ⊕ Expand) (Two RO Expand.Ans) β := p.via fun z => call (Sum.inl z)
  (Env.random G.ν).Pr <| aside Expand.dist do
    let k ← (firstSome expand D).via fun z => call (Sum.inr z)
    k.elim (pure True) fun k => do
      let y ← low ((keyFrom k.1 k.2).via G.up >>= G.start)
      let r ← (A y.1).serve (fun | .inl x, s => low (G.answer x s) | .inr z, s => (·, s) <$> call (Sum.inr z)) y.2
      low (G.win r.1 r.2)
/-- The adversary for direct draws. -/
def unseeded (A : Searcher R I α) (i : I) : Prog Q R α := aside Expand.dist (A i)
/-- A call meets a seed or a value ρ' of the dealer, which takes 1 / keyTestRate seeds in the mean, or no seed passes. The
term 2 D counts the dealer's own calls, two for each seed. -/
def loss (q D : ℕ) : ℝ := (q + 2 * D) / 2 ^ 256 / keyTestRate + (1 - keyTestRate) ^ D

/-! ## Claims -/
/-- Seeds cost their guesses, for an adversary with at most q calls of the two oracles. The adversary for direct draws
makes the same moves in the game. -/
def Transfer : Prop := ∀ (O Q I α : Type) (RO : O → Type) (R : Q → Type) (G : Keyed RO R I α) (A : Searcher R I α),
  (∀ q D, (∀ i, Law.Calls Sum.isRight (A i) q) → G.seeded D A ≤ G.chance (unseeded A) + loss q D) ∧
  ∀ (c : Q → Bool) n i, Law.Calls (Sum.elim c fun _ => false) (A i) n → Law.Calls c (unseeded A i) n
/-- The game with the negated goal. So 1 - G.neg.seeded D A is the chance that a seed passes and A reaches the goal of G. -/
def Keyed.neg : Keyed RO R I α := { G with win := fun a s => Not <$> G.win a s }
/-- Seeds make no goal harder to reach, up to the same loss, also if a run in which no seed passes counts as lost. -/
def Converse : Prop := ∀ (O Q I α : Type) (RO : O → Type) (R : Q → Type) (G : Keyed RO R I α) (A : Searcher R I α) q D,
  (∀ i, Law.Calls Sum.isRight (A i) q) →
  G.chance (unseeded A) - loss q D ≤ 1 - G.neg.seeded D A ∧ 1 - G.neg.seeded D A ≤ G.seeded D A
/-- The game of a model whose dealer goes on from the keys by rest. -/
def ofModel {τ : Types} {S : Scheme τ O RO} (M : Model S) (ν : (z : O) → PMF (RO z)) (up : (z : Oracle) → Prog O RO z.Ans)
    (rest : Keys → Prog O RO (τ.Pub × (τ.Id → S.State) × S.Shared)) (C : Finset τ.Id) (win : Goal S α) :
    Keyed RO (Move.Reply (S := S)) (τ.Pub × (τ.Id → Option S.State)) α :=
  ⟨Config S, ν, up, fun κ => (fun y => ((y.1, fun i => if i ∈ C then some (y.2.1 i) else none),
    ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩)) <$> rest κ, M.answer, win⟩
/-- A model is of this kind if its set-up starts with keyGen. Then each goal has the chance of the keyed game. -/
def Starts {τ : Types} {S : Scheme τ O RO} (M : Model S) (ν : (z : O) → PMF (RO z)) (up : (z : Oracle) → Prog O RO z.Ans) : Prop :=
  ∃ rest, S.setup = keyGen.via up >>= rest ∧
    ∀ (α : Type) C (win : Goal S α) A, (ofModel M ν up rest C win).chance A = M.adv (.random ν) C win A
/-- The games of Graupel, on request and under adaptive corruption too, of its form by turns, whole and on request, and of
its forms with tokens are of this kind. -/
def Models : Prop := (∀ E (F : Primitives E) T N, Starts (model F T N) Oracle.dist call ∧ Starts (OnRequest.model F T N) Oracle.dist call ∧
    Starts (Adaptive.model F T N) Adaptive.Query.law fun z => call (R := Adaptive.Query.Ans) (.inl z)) ∧
  (∀ E (F : Turns.Crew.Primitives E) Z, Starts (Turns.Crew.model F Z) Turns.Crew.Oracle.dist (fun z => call (Sum.inl z)) ∧
    Starts ((Turns.Crew.Held.rule F Z).model (Turns.Crew.model F Z)) Turns.Crew.Oracle.dist fun z => call (Sum.inl z)) ∧
  ∀ E (F : Turns.Whole.Primitives E) Z, Starts (Turns.Whole.model F Z) Turns.Whole.Oracle.dist fun z => call (Sum.inl z)
/-- The set-up across resharing draws the machines' keys first. Here it draws them after the dealer's keys. -/
def resharing {E : Evaluator} {L : Reshare.Line} {kem : Reshare.Kem} (F : Reshare.Prims E L kem.CT) (κ : Keys) :
    Prog Reshare.Oracles Reshare.Oracles.Ans 
      ((Reshare.types L kem.EK).Pub × ((Reshare.types L kem.EK).Id → (Reshare.scheme F).State) × (Reshare.scheme F).Shared) := do
  let k ← (Reshare.rings L kem).via (·.elim); let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  pure ((κ.table, k.1), fun s => (Reshare.cores F k.1 κ.table (fun i => ringElement κ.ok + ∑ j, Reshare.point i ^ (j.val + 1) • a j) s,
    k.2 s, k.1), ())
/-- This order gives each goal the same chance. -/
def Reshares : Prop := ∀ E L (kem : Reshare.Kem) (F : Reshare.Prims E L kem.CT) (α : Type) C (win : Goal (Reshare.scheme F) α) A,
  (ofModel (Reshare.model F) Reshare.Oracles.dist (fun z => call (Sum.inl z)) (resharing (kem := kem) F) C win).chance A =
    (Reshare.model F).adv (.random Reshare.Oracles.dist) C win A
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The game at a true release, from the keys on. -/
def atRelease : Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E))) (Forgery types) where
  σ := Config (scheme F T N) × List Release.Entry
  ν := Oracle.dist
  up := call
  start κ := do
    let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    let state (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
      ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
    pure ((κ.table, fun i => if i ∈ C then some (state i) else none), ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, [])
  answer := Release.answer F T N
  win f s := Release.goal F T N s.2 f s.1
/-- The same with v and b read in the clear. The state keeps the keys. -/
def inClear : Keyed Oracle.Ans (Move.Reply (S := scheme F T N)) (Table × (Party → Option (State E))) (Forgery types) where
  σ := Keys × Config (scheme F T N) × List Release.Entry
  ν := Oracle.dist
  up := call
  start κ := (fun y => (y.1, κ, y.2)) <$> (atRelease F T N C).start κ
  answer x s := (fun r => (r.1, s.1, r.2)) <$> Release.clearAnswer F T N s.1 x s.2
  win f s := Release.goal F T N s.2.2 f s.2.1
end
/-- The two games at a true release are keyed games, for each adversary. -/
def Tied : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C B,
  (atRelease F T N C).chance B = Release.forge F T N C B ∧ (inClear F T N C).chance B = Release.forgeClear F T N C B
/-- The two games at a true release are keyed games, and they have these bounds with seeds. qS counts the calls of the two
oracles. -/
def Unforgeable : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (A : Searcher _ _ _)
  (qH qS M D : ℕ), T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → E.Correct ε → Bounded F T N (unseeded A) qH M →
  (∀ i, Law.Calls Sum.isRight (A i) qS) → let B := unseeded A
  let limit (ε : ℝ) := bound (calls qH M) ε (Release.advPrf F T N C B + advCollision F T N C B)
    (Release.machinery F T N C B) (2 ^ (1.21 : ℝ) * Release.advForgery F T N C B) + loss qS D
  (atRelease F T N C).chance B = Release.forge F T N C B ∧ (inClear F T N C).chance B = Release.forgeClear F T N C B ∧
  (atRelease F T N C).seeded D A ≤ limit ε ∧ (inClear F T N C).seeded D A ≤ limit (2 * ε)
/-- At 2 ^ 128 calls and 128 seeds the loss lies between 2 ^ (-128) and 2 ^ (-127.5). -/
def Figure : Prop := 2 ^ (-128 : ℝ) ≤ loss (2 ^ 128) 128 ∧ loss (2 ^ 128) 128 ≤ 2 ^ (-127.5 : ℝ)
/-- The game of listing the signing key, with no input. -/
def listing : Keyed Oracle.Ans Nothing Unit (List Pair) :=
  ⟨Pair, Oracle.dist, call, fun κ => pure ((), κ.s), fun x => x.elim, fun l s => pure (s ∈ l)⟩
/-- Control: the term in q is needed. A caller with 2 ^ 128 calls wins with chance 2 ^ (-130) or more, far above its chance
with direct draws and the loss with q struck out. -/
def Needed : Prop := ∃ A : Searcher Nothing Unit (List Pair), (∀ i, Law.Calls Sum.isRight (A i) (2 ^ 128)) ∧
  1 / 2 ^ 130 ≤ listing.seeded 128 A ∧ listing.chance (unseeded A) + loss 0 128 ≤ 1 / 2 ^ 246
end Graupel.KeySeed
