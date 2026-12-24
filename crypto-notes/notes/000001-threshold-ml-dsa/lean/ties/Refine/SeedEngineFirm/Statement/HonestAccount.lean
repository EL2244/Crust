import Refine.SeedEngineFirm.Statement.HonestBlame
import Refine.SeedEngineFirm.Statement.SheetCalls
/-! # Honest answers to an account fit

These claims read no code. The holders in A hold sheets on one prover, with their parts of the same rows. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open Common (Bytes)
open Prove (Book Rows)

/-- All entries of a book, by ring. -/
def cells (y : Book) : List (Ring × Vec) :=
  let all {R : Type} (r : Rows R) := r.lin ++ r.left ++ r.right
  [(.K, .k (all y.k)), (.F, .f (all y.f)), (.P26, .p26 (all y.p)), (.Short, .ten (y.grids.flatMap fun g => g.lin ++ g.left ++ g.right)),
    (.L 17#usize, .two 17 (all y.a ++ y.stars.flatMap fun s => s.lin ++ s.lefts.flatMap (·.2.2) ++ s.rights.flatten)),
    (.L 22#usize, .two 22 (all y.b)), (.Large6, .large6 (all y.g))]
/-- Two books have one shape, with the same inputs and points of one degree. -/
def SameShape (a b : Book) : Prop := a.shape = b.shape ∧ a.stars.map (·.m) = b.stars.map (·.m) ∧
  [a.k.inputs, a.f.inputs, a.p.inputs, a.a.inputs, a.b.inputs, a.g.inputs] = [b.k.inputs, b.f.inputs, b.p.inputs, b.a.inputs, b.b.inputs, b.g.inputs]
/-- The sheets p of the holders in A are alike, and their entries fit. -/
structure Hands (t : keys.Terms) (A : ℕ) (p : ℕ → Page) : Prop where
  books : ∀ l ∈ members A, (p l).book.Ok ∧ (p l).book.Closed ∧ ∀ i ∈ members A, SameShape (p l).book (p i).book
  fit : ∀ i < 7, ∀ n, let at' (l : ℕ) := (cells (p l).book).getD i (.K, .none); ∀ a ∈ members A, Lie t (at' a).1 n A fun l => (at' l).2
/-- The rings that a tail marks. -/
def ringsIn (tail : Bytes) : List Ring := markedBy (tail.getD 2 0).val

/-- **Answers on one tail fit,** for any prover and any tail. Each answer holds one element of each ring. -/
def AnswersFit : Prop := ∀ aes t setup seed A k b kid case tail p (a : ℕ → Bytes), Valid t → OneSetup t setup seed A k → Hands t A p →
  (∀ l ∈ members A, (answered aes b (k l) kid case tail (p l)).run = some (.ok (a l))) → ∃ y : ℕ → List Vec,
    (∀ l ∈ members A, (a l).length = eachBytes (ringsIn tail) ∧ eachOf (ringsIn tail) (a l) = some (y l)) ∧
    ∀ i < (ringsIn tail).length, Lie t (ringsIn tail)[i]! 1 A fun l => (y l)[i]!

/-- For each weight ζ of a star that the coins after part 0 of a message give, 1 + ζ^256 is a unit. Else true rows can show an error. -/
def StarUnits (kid case : Bytes) (shadow : Page) (message : Bytes) : Prop := ∀ s ∈ shapeOf shadow.book,
  ∀ c ∈ shadow.book.weigh (coinsAfter (nextDigest (statementOf kid case shadow) (message.take (partBytes s.inputs)))) 0 ⟨[], [], [], [], [], []⟩,
    ∀ ζ ∈ c.2.2, IsUnit (1 + ζ ^ 256)
/-- **An honest prover is cleared.** Let j in A prove on its sheet and a shadow, with such weights, and let its signature hold. Then the
coordinator forms a tail, each other member of A answers it, and the answers fit with zero at j. -/
def ProverFits : Prop := ∀ aes t setup seed A k b kid case p shadow j message sm sig, Valid t → OneSetup t setup seed A k → j ∈ members A →
  Hands t A p → (∀ l ∈ members A, (p l).owner = ownerOf (some (k l)) ∧ (p l).j = j ∧ (p l).named = shadow.named) →
  shadow.book.Ok → shadow.book.Closed → SameShape (p j).book shadow.book →
  (proved aes (k j) kid case (p j) shadow).run = some (.ok (message, sm)) → StarUnits kid case shadow message →
  Signs b .Summary j sm [] sig → sig.length = 4627 →
  ∃ tail, summarized b kid case shadow (message ++ sig) = some (.ok (j, ringsIn tail, sm, tail)) ∧ ∃ (a : ℕ → Bytes) (y : ℕ → List Vec),
    (∀ l ∈ members A, l ≠ j → (answered aes b (k l) kid case tail (p l)).run = some (.ok (a l)) ∧
      (a l).length = eachBytes (ringsIn tail) ∧ eachOf (ringsIn tail) (a l) = some (y l)) ∧ FitWith t j (ringsIn tail) A y

end Refine.SeedEngineFirm.Honest
