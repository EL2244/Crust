import Refine.Pingo.Statement.Steps
/-! # A block serves once -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family}

/-- How far a block has come. -/
def Block.rank : Block → ℕ
  | .idle | .rooted .. => 0 | .committed .. => 1 | .approved _ | .bound .. => 2 | .scored .. => 3 | .proved _ => 4 | .used => 5
/-- The five steps of a block, with what the caller gives them. -/
def Signer.steps (K : Signer Γ) (O : Outside) (u v : Bytes) : List (Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) :=
  [fun y tr _ b => K.commit O y tr b u, fun y tr _ b => K.reveal y tr b u v, fun y _ _ b => K.score O y b u,
    fun y tr _ b => K.prove O y tr b, fun y tr r b => K.answer O y tr r b]

/-- Each of the five steps (Reveal past the test of its approval, whose refusal changes nothing), on a ready pool, changes the named block alone. Step number i replies only on a block of rank at most i and leaves it at a
rank above i, and a refusal on a block uses it up, as Answer does. So no rank falls, and each step replies at most once on a block. -/
def Once : Prop := ∀ (Γ : Family) (K : Signer Γ) O u v x tr m request r s, let b := number (request.take 2)
  (∀ i : ℕ, ∀ f ∈ (K.steps O u v)[i]?, blocking f request (.ready x tr m) = some (r, s) →
    s = .ready x tr m ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
    ∃ y, s = .ready { x with blocks := x.blocks.set b y } tr m ∧ if r.isOk then (x.blocks[b]!).rank ≤ i ∧ i < y.rank else y = .used) ∧
  (blocking (fun y tr r b => K.answer O y tr r b) request (.ready x tr m) = some (r, s) → r.isOk →
    s = .ready { x with blocks := x.blocks.set b .used } tr m)

end Refine.Pingo
