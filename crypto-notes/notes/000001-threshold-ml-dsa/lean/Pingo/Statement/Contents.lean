import Pingo.Statement.Sized

/-! # Pingo: forgery counted at complete contents

In step 6 a signer *binds* a block to a content, and a content is *complete* once all honest members of the signer set have bound
it. `proofs/pingo.md` excuses a message only if a complete content holds it. This file states that notion. The game is the common one, with
the same schemes, adversaries, counts and reductions, and it also keeps a record of all bindings, which nobody in the game reads.

* `Stronger`: the chance at level 4 is at most the chance here, so the bounds below imply those that count at approval, apart
  from `WithEngine`, which has the new chance on both sides.
* The other claims are those of `Statement/Claim`, `Engine`, `Whole` and `Sized` for the new chance. Each is written for any chance `φ`,
  and the base chance gives the base claim word for word. The forger's tilted draw is one step here, and
  `Statement/ContentsWritten` holds the forms with the loop. `Programs/Statement` holds those under the integer programs.
  `Unforgeable`, `WholeStock` and `WholeInNumbers` have no form here.

**Place of the notion.** The excuse comes at Reveal, step 6 of 9. A signature on a message with a complete content is no win, also if
the window never passed, the check failed or no honest signer answered. So the claims do not say that the lock holds for such a
message.

**Departures.** A binding names the layout, the pool, the block and the approved message beside the digest `ct`, and all honest
members must agree on each of them. `proofs/pingo.md` asks for one `ct` that holds the digest of the message. The two differ only
where hash values collide, and then this file excuses less. All other limits in `Statement` apply. In particular, no claim bounds the
number of signatures on a message that a complete content holds. -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Common.Threshold Coin JointTest
variable {Γ : Family}

/-- A content: the layout and name of the pool, the block, the digest `ct` and the approved message. -/
structure Content (Γ : Family) where (L : Layout Γ) (pid : Dig) (b : Serial) (ct : Dig) (msg : Bytes × Bytes)
/-- The digest in the two states that Reveal leaves when it passes. -/
def Block.content : Block Γ → Option Dig
  | .approved ct | .bound _ ct .. => some ct
  | _ => none
/-- The message `y` to run `n` has bound a block to `x`, where `d` is the desk after the step. The message is a Reveal for a block of a ready
pool, and it names an approval of the message for the signer set. A Reveal that fails uses the block up, so it binds nothing. -/
def Desk.Binds (d : Desk Γ) (n : ℕ) (y : In Γ) (x : Content Γ) : Prop := ∃ k cm sum j z m tr,
  y = .reveal k x.b cm sum ∧ d.approved k = some (univ.map x.L.S.toEmbedding, x.msg) ∧
  d.pool n = some ⟨x.L, j, .ready z m tr⟩ ∧ z.pid = x.pid ∧ x.b < x.L.blocks ∧ (z.block x.b).content = some x.ct
/-- All members of the signer set outside `C` have bound the content. -/
def Content.Complete (C : Finset (Party Γ)) (B : Set (Party Γ × Content Γ)) (x : Content Γ) : Prop :=
  ∀ j, x.L.S j ∉ C → (x.L.S j, x) ∈ B

/-- The host `h` with a record, to which each call adds what `note` reads on the call, the answer and the new state. -/
def noting {Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Common.Prog Q' R' (R x × σ))
    (note : (x : Q) → R x → σ → Set β) (x : Q) (u : σ × Set β) : Common.Prog Q' R' (R x × σ × Set β) :=
  (fun r => (r.1, r.2, u.2 ∪ note x r.1 r.2)) <$> h x u.1

namespace Contents
section Game
variable {O : Type} {RO : O → Type} (S : Scheme (types Γ) O RO) (plain : S.In → In Γ) (desk : S.State → Desk Γ)
/-- The bindings of a move, where `desk` gives the desks after it. A move that the game refuses binds nothing. -/
def bindings (desk : Party Γ → Desk Γ) : (x : Move S) → x.Reply → Set (Party Γ × Content Γ)
  | .step i n (.inr y), some _ => {z | z.1 = i ∧ (desk i).Binds n (plain y) z.2}
  | _, _ => ∅
/-- The run of `Model.play` with the record of bindings. The adversary wins with a valid signature under the given key, with at
most `f` corrupt parties, on a message that no complete content holds. -/
def game (C : Finset (Party Γ)) (A : Adversary S (Forgery (types Γ))) : Common.Prog O RO Prop := do
  let M : Model S := .static fun _ => Γ.row.f
  let (pub, state, shared) ← S.setup
  let (f, g, B) ← (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (noting M.answer fun x a g => bindings S plain (fun i => desk (g.state i)) x a)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, ∅)
  pure ((← M.valid g.log 4 f) ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C B)
end Game

/-- A chance of forgery against the protocol with ideal coins, and one against the protocol with its engine. -/
abbrev Chance := (Γ : Family) → Finset (Party Γ) → Adversary (scheme Γ) (Forgery (types Γ)) → ℝ
abbrev WholeChance := (Γ : Family) → (κ : Arith Γ) → Finset (Party Γ) → Adversary (whole κ) (Forgery (types Γ)) → ℝ
/-- The chance of a forgery, counted at complete contents. -/
def forgery : Chance := fun Γ C A => (rom Γ).Pr (game (scheme Γ) id (·.desk) C A)
def wholeForgery : WholeChance := fun _ κ C A => κ.rom.Pr (game (whole κ) (·.plain) (·.state.desk) C A)

/-- **The chance at level 4 is at most the chance here.** -/
def Stronger : Prop := (∀ Γ C A, Pingo.forgery Γ C A ≤ forgery Γ C A) ∧ ∀ Γ κ C A, κ.forgery C A ≤ wholeForgery Γ κ C A

/-! ## The claims, for any chance -/
section Forms
variable (φ : Chance) (ψ : WholeChance)
def MiddleAt : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active) (deal : PMF (Dealt Γ × Pair))
  (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L : ℕ) (α : ℝ), Γ.Proper C h deal → N.Holds A → 2 ≤ α → α ≤ 2 ^ 12 →
  φ Γ C A ≤ N.small + exp (N.masks Γ.row α) *
    (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (reduction C h some A) ^ (1 - 1 / α)
def ToKeyOnlyAt : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ x, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N L) ≤ x →
  φ Γ C A ≤ N.bound Γ.row R Z t α α' L x
def WithEngineAt : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget), Γ.row ∈ rows → #C ≤ Γ.row.f → κ.Fit → N.Covers A → ψ Γ κ C A ≤ φ Γ C (relay C A) + N.engine κ C
def WholeToKeyOnlyAt : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R Z t α α' : ℝ) (A : Adversary (whole κ) (Forgery (types Γ)))
  (N : Budget) (L : ℕ), Γ.Proper C h (given deal pass) → κ.Fit → (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Covers A →
  2 ≤ α → α ≤ 2 ^ 12 → 2 ≤ α' → α' ≤ 2 ^ 28 → 0 < L → 1 ≤ Z → 0 ≤ t → Scores.Lacks Γ C Z → Scores.Tails Γ C t →
  ∀ x, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some (relay C A) N.relayed L) ≤ x →
  ψ Γ κ C A ≤ N.relayed.bound Γ.row R Z t α α' L x + N.engine κ C
def SizedAt : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (pass : Dealt Γ × Pair → Prop) (R : ℝ) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget),
  Γ.Proper C h (given deal pass) → Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → N.Holds A →
  ∀ y, keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N (2 ^ 18)) ≤ y → N.Figures Γ.row R (φ Γ C A) y
def RampSizedAt : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (shape : Shape) (C U : Finset (Fin ρ.N))
  (some : 0 < ρ.active) (R : ℝ) (N : Budget), let K := rampOf ρ
  ρ ∈ rows → ρ.key = .ramp → C ⊆ U → #U = ρ.f → ((K.deal ρ shape).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Pair ((given (K.deal ρ shape) (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (K.handed shape U C) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (ψ Γ κ C A - 1 / 2 ^ 122) ((1 + 2⁻¹ ^ 200) * (mlweR 7.2 1.475 (K.rounded U (7.2, 1.475) (accepting B)) +
    World.rom.stmsis65 (solving ((K.deal ρ shape).map fun d => K.seen U d.1) B)))
def StockSizedAt : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (K : Pieces ρ.N) (C : Finset (Fin ρ.N)) (x : K.ι)
  (some : 0 < ρ.active) (R : ℝ) (N : Budget),
  ρ ∈ rows → #C ≤ ρ.f → (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) → Disjoint (K.holders x) C →
  (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 →
  let Γ := design ρ h Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := forger C (ownParts Γ C ()) some (relay C A) N.relayed (2 ^ 18)
  N.relayed.Figures ρ R (ψ Γ κ C A - 1 / 2 ^ 122) (World.rom.mlwe65 (planting K C x (accepting B)) +
    World.rom.stmsis65 (solving (K.deal.map fun d => (ownParts Γ C ()).seen d.1) B))
end Forms

/-! ## The claims at complete contents -/
/-- **The protocol is a player of the game on attempts.** -/
def Middle : Prop := MiddleAt forgery
/-- **Forgery reduces to key-only forgery.** -/
def ToKeyOnly : Prop := ToKeyOnlyAt forgery
/-- **The engine can stand in for the functionality.** -/
def WithEngine : Prop := WithEngineAt forgery wholeForgery
/-- **Forgery against the protocol with its engine reduces to key-only forgery.** -/
def WholeToKeyOnly : Prop := WholeToKeyOnlyAt wholeForgery
/-- **In numbers, for all strings that meet the lemma on rotations.** -/
def Sized : Prop := SizedAt forgery
/-- **In numbers, on the ten rows on a ramp.** -/
def RampSized : Prop := RampSizedAt wholeForgery
/-- **In numbers, under a key of stock pieces.** -/
def StockSized : Prop := StockSizedAt wholeForgery
end Contents
end Pingo
