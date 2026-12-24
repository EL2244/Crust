import Refine.Rime87.Statement.Bound
import Rime.Mldsa87.Statement.AdaptiveLifts
import Rime.Mldsa87.Statement.IdentityMore
import Rime.Mldsa87.Statement.AdaptiveClosed
/-! # The forgery game under adaptive corruption, played with the translated calls

This is the game of Statement/Game with no party corrupt at the start and one more call. The call corrupt i shows party
i's seed and the fresh bytes that its calls drew, and from then on the host refuses the calls of that party. Start on a named
description and Ack show their 32 bytes whatever they answer. Offer and Commit show their 48 bytes when they answer, and a
refused Commit does not read them. The party's states are not shown. They are functions of the shown values, the messages and
the hashes, so nothing counts as erased, and the calls of the hashes that rebuild them count as the adversary's own; no clause states this. The win is that of
Rime/Mldsa87/Model/AdaptiveGame.lean, which has the masked form alone, so in the other two modes the game is this file's own. The limits
of Statement/Bound hold here too. The model's bounds for this game are sums over guesses of the corrupt set, and no claim shows
their form with numbers to be under 1. Model.Adaptive.claims and Model.Adaptive.Lifting.claims hold the costs of the reductions. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie.Adaptive
variable [Form]
/-- This game shows whole streams. -/
abbrev streams : Shown := ⟨true⟩
attribute [local instance] streams
open Classical Function MeasureTheory Aeneas Aeneas.Std Rust rime Rime.Mldsa87.Encoding
open Common hiding fixed
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The game -/
inductive Act (φ : Fns) {ρ : Row} (κ : Caps ρ.n) | call (y : Call φ κ) | corrupt (i : Fin ρ.n)
abbrev Act.Reply : Act φ κ → Type | call _ => Option Bytes | corrupt _ => Key × List Bytes
abbrev Replies (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Two (face φ κ).Rep (Act.Reply (φ := φ) (κ := κ))
abbrev Player (φ : Fns) {ρ : Row} (κ : Caps ρ.n) (α : Type) := Model.Keys ρ (φ.world87 κ) → Prog ((face φ κ).O ⊕ Act φ κ) (Replies φ κ) α
/-- The party whose code a call runs, from the parties of the runs and of the processes. -/
def party (runs processes : List (Fin ρ.n)) : Call φ κ → Option (Fin ρ.n)
  | .name _ => none | .start i | .recover i _ | .ack i _ => i | .deliver m _ => runs[m]?
  | .offer m | .commit m _ | .reveal m .. | .pair m .. | .sign m _ | .respond m _ => processes[m]?
/-- The fresh bytes that a call with the reply o used. -/
def used (r : Key) (f : Seed) (named : Bool) (o : Option Bytes) : Call φ κ → List Bytes
  | .start _ => if named then [r.bytes] else []
  | .ack .. => [r.bytes]
  | .offer _ | .commit .. => if o.isSome then [f.bytes] else []
  | _ => []
/-- The state of Statement/Game, with the corrupt parties and the bytes that each party used. -/
abbrev State (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Tie.State φ κ × Model.Adaptive.Side ρ
/-- One call on the fresh bytes r and f. A description must list the identity key of each party that is honest so far. -/
def serve [rime.Ext] (O : Oracles φ κ) (r : Key) (f : Seed) : Call φ κ → State φ κ → Result (Option Bytes × State φ κ)
  | .name p, (s, B) => .ok (none, if s.description = none ∧ Names p ∧ ∀ j ∉ B.bad, s.vk j = some (p.keys j)
      then { s with description := p } else s, B)
  | y, (s, B) => let i := party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y
    if ∃ j ∈ i, j ∈ B.bad then .ok (none, s, B) else
      (fun z => (z.1, z.2, i.elim B (B.note · (used r f s.description.isSome z.1 y)))) <$> Tie.serve O r f y s
variable (code : Tables φ κ → rime.Ext) (c : ℕ) (k : Model.Counts) (least : Prop) (weak : Bool)
def host (g : Tables φ κ) : (y : (face φ κ).O ⊕ Act φ κ) → State φ κ → PMF (Replies φ κ y × State φ κ)
  | .inl o, s => (·, s) <$> Common.fixed g ((face φ κ).shown o)
  | .inr (.corrupt i), (s, B) => .pure ((s.seed i, B.past i), s, { B with bad := insert i B.bad })
  | .inr (.call y), s => (fun τ : Key × Seed => (returned (@serve _ _ _ _ (code g) g.oracles τ.1 τ.2 y s)).getD
      (none, { s.1 with crashed := true }, s.2)) <$> unif _
variable (A : Player φ κ (Model.Output ρ (φ.world87 κ)))
/-- The chance of a win on the tables g, in a world with no corrupt set. Fewer than c parties are corrupt at the end or, for the
weak win, are corrupt or bound a session on the message. -/
def wins (g : Tables φ κ) : ENNReal := ((unif (Fin ρ.n → Key)).bind fun seed =>
  (returned (identities (κ := κ) (X := code g) seed)).elim (.pure true) fun vk => if ∃ j, vk j = none then .pure false else
    (lawWith (host code g) (A vk) (⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩,
      ⟨∅, fun _ => []⟩)).map fun z =>
        z.2.1.crashed || value (oracle g.oracles) () (Model.Adaptive.final c k least weak z.1 (z.2.1.judged, z.2.2))) true
/-- Its mean from above, over tables that are drawn whole. -/
def chance : ℝ := (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code c k least weak A ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure).toReal

/-! ## The adversary of the model's game -/
abbrev Below (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Prog ((face φ κ).O ⊕ Model.Adaptive.Act ρ (φ.world87 κ)) (Model.Adaptive.Replies (face φ κ))
def act (y : Model.Adaptive.Act ρ (φ.world87 κ)) : Below φ κ y.Reply := call (Sum.inr y)
def raise : (x : (face φ κ).O ⊕ Model.Move ρ (φ.world87 κ)) → Below φ κ (Model.Replies (face φ κ) x)
  | .inl o => call (Sum.inl o) | .inr y => act (.move y)
/-- The front of Statement/Game for the calls of honest parties. Of a corruption it passes on the seed and the drawn bytes. -/
def front (vk : Model.Keys ρ (φ.world87 κ)) : (y : (face φ κ).O ⊕ Act φ κ) → Front φ κ × Finset (Fin ρ.n) →
    Below φ κ (Replies φ κ y × Front φ κ × Finset (Fin ρ.n))
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr (.corrupt i), (s, D) => (fun z => ((z.seed, z.coins), s, insert i D)) <$> act (.corrupt i)
  | .inr (.call (.name p)), (s, D) => (fun _ => (none, if s.description = none ∧ Names p ∧ ∀ j ∉ D, vk j = some (p.keys j)
      then { s with description := p } else s, D)) <$> act (.move (.name p))
  | .inr (.call y), (s, D) => if ∃ j ∈ party (s.runs.map (·.1)) s.processes y, j ∈ D then pure (none, s, D) else
      (fun z => (z.1, z.2, D)) <$> (Tie.front vk (.inr y) s).via raise
def toModel (A : Player φ κ α) : Model.Adaptive.Player (face φ κ) α := fun vk => Prod.fst <$> (A vk).serve (front vk) (Front.start, ∅)
abbrev Foe (φ : Fns) {ρ : Row} (κ : Caps ρ.n) :=
  Quantum.Attacker (Model.Keys ρ (φ.world87 κ)) ((face φ κ).O ⊕ Act φ κ) (Replies φ κ) (Model.Output ρ (φ.world87 κ))
/-- The adversary of the model with the registers and first vector of F, whose tree is that of F under the front. -/
def Foe.lifted (F : Foe φ κ) : Model.Adaptive.Foe (face φ κ) :=
  ⟨F.S, F.start, fun vk => Model.Hosted.tree (front vk) (fun a _ => .ret a) (F.tree vk) (Front.start, ∅)⟩

/-! ## The claims -/
/-- P holds in each game on the code: at functions, a row, a world with no corrupt party, outside calls that compute the
tables, and a win that the mode serves. -/
def EachGame (P : ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n), (Tables φ κ → rime.Ext) → Bool → Prop) : Prop :=
  ∀ (φ : Fns), ∀ ρ ∈ served, ∀ κ : Caps ρ.n, κ.C = ∅ → ∀ code, (∀ g, Computes (X := code g) φ g.oracles) →
    ∀ weak, (Form.mode = .wanted → weak = true) → P φ κ code weak
/-- An adversary wins against the code with at most the chance with which it wins the model's game behind the front. The
chances are equal if each seed gives a key. -/
def Carries : Prop := EachGame fun φ _ κ code weak => ∀ c k least A,
  chance code c k least weak A ≤ Model.Adaptive.chance (face φ κ) tests c k least weak (toModel A) ∧
  ((∀ x, φ.made x) → chance code c k least weak A = Model.Adaptive.chance (face φ κ) tests c k least weak (toModel A))
/-- The front adds no call of a hash, at most doubles the messages and keeps every bound on gains. The game answers a call of a
hash from one cell of the tables and keeps its state. The front lifts quantum adversaries with the same counts. -/
def Lifts : Prop := ∀ (φ : Fns) {ρ : Row} (κ : Caps ρ.n),
  (∀ (α : Type) (A : Player φ κ α), (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (toModel A vk) q) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (toModel A) (2 * N)) ∧ ∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (toModel A)) ∧
  (∀ o, ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ code g s, host code g (.inl o) s = .pure (m (g z), s)) ∧
  (∀ vk, Law.Pointwise Sum.isLeft Sum.isLeft 1 (front (φ := φ) (κ := κ) vk)) ∧ ∀ (F : Foe φ κ) q d h, F.lifted.shadow = toModel F.shadow ∧ (F.Caps Sum.isLeft 1 q d h → F.lifted.Caps Sum.isLeft 1 q d h) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → F.Usual Sum.isLeft enc q d h → F.lifted.Usual Sum.isLeft enc' q d h) ∧
    ∀ N, F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N → Sends Sum.isLeft (fun i => (F.lifted.tree i).skel) (2 * N)
/-- The model's bounds at c = T hold for the code: at gains that bound the adversary, at the gains of
q classical calls, and against quantum adversaries. The sum is over the guesses of the corrupt set and of an honest party.
Identity keys enter by the game in which the forger names rnd. -/
def Bounded : Prop := EachGame fun φ ρ κ code weak => ∀ (k : Model.Counts) least (y : Bound.Choice) (v : Gains) N A
  (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world87 κ) cs))) (i : Model.Adaptive.Guess ρ → Fin ρ.n), y.Ok → k.Under (φ.world87 κ) → (∀ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak, Bound.Fit (U cs) (i cs)) → Sends Sum.isLeft A N →
  (Rime.Mldsa87.Keygen.Pos v ∧ v.Bounds Sum.isLeft A ∨ (∃ q, v = .counted q ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) q) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) →
  let V := Model.Adaptive.streams (wire φ κ)
  chance code ρ.t k least weak A ≤ ∑ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak,
    V.side cs (U cs) (i cs) y weak (V.reduce tests cs (toModel A)) (v.under id (V.own (2 * N))) (2 * N)
/-- The same with hedged signing in the terms of the identity keys, at the gains of q classical calls and at quantum gains. -/
def Hedged : Prop := EachGame fun φ ρ κ code weak => ∀ δ s, Model.Identity.Rarely (φ.world87 κ).identity δ → ∀ (k : Model.Counts) least (y : Bound.Choice)
  (v : Gains) N A (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world87 κ) cs))) (i : Model.Adaptive.Guess ρ → Fin ρ.n), y.Ok →
  k.Under (φ.world87 κ) → (∀ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak, Bound.Fit (U cs) (i cs)) → Sends Sum.isLeft A N →
  ((∃ q, v = .counted q ∧ ∀ vk, Law.Calls Sum.isLeft (A vk) q) ∨
    ∃ (F : Foe φ κ) (q d h : ℕ), v = looks q d h ∧ A = F.shadow ∧ F.Caps Sum.isLeft 1 q d h) → let V := Model.Adaptive.streams (wire φ κ)
  chance code ρ.t k least weak A ≤ ∑ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak,
    Model.Identity.onBoth (W := Model.recast (φ.world87 κ) cs) δ s (U cs) (i cs) y weak (V.reduce tests cs (toModel A)) (v.under id (V.own (2 * N))) (2 * N)
open Model.Closed in
/-- The classical form with numbers, for any numbers that cover the advantages of the named reductions, with named rnd and hedged.
The limits in the header of Rime/Mldsa87/Statement/AdaptiveClosed.lean hold for it. -/
def Numbered : Prop := EachGame fun φ ρ κ code weak => Capped (φ.world87 κ) → ∀ (k : Model.Counts) least q N A
  (U : ∀ cs, PieceSet (Model.setting ρ (Model.recast (φ.world87 κ) cs))) (i : Model.Adaptive.Guess ρ → Fin ρ.n), k.Under (φ.world87 κ) →
  (∀ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak, Bound.Fit (U cs) (i cs)) → (∀ vk, Law.Calls Sum.isLeft (A vk) q) →
  Sends Sum.isLeft A N → let ε := eps (size ρ (φ.world87 κ) true (q + Model.Adaptive.ownCalls ρ (2 * N)) (2 * N))
  (∀ a : Model.Adaptive.Guess ρ → Advantages, (∀ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak,
    Covers (U cs) (i cs) weak (Model.Adaptive.guessedInner (w := wire φ κ) tests cs (toModel A)) ε (a cs)) →
    chance code ρ.t k least weak A ≤ ∑ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak, side ρ (φ.world87 κ) weak ε (a cs)) ∧
  ∀ δ d, Model.Identity.Rarely (φ.world87 κ).identity δ → ∀ a : Model.Adaptive.Guess ρ → Advantages,
    (∀ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak, Model.Identity.Covers (W := Model.recast (φ.world87 κ) cs) d (U cs) (i cs) weak
      (Model.Adaptive.guessedInner (w := wire φ κ) tests cs (toModel A)) ε (a cs)) →
    chance code ρ.t k least weak A ≤ ∑ cs ∈ Model.Adaptive.pairs (φ.world87 κ) ρ.t least weak,
      (side ρ (φ.world87 κ) weak ε (a cs) + Model.Identity.added ρ (φ.world87 κ) (2 * N) δ ε)
def Claim : Prop := Carries ∧ Lifts ∧ Bounded ∧ Hedged ∧ Numbered
end Rime.Mldsa87.MaskedForm.Tie.Adaptive
