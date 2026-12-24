import Refine.Graupel.Statement.Raw
import Refine.GraupelReshare.Statement.Hash
/-! # The oracles of signing and the oracle of the weights, read from one function on bytes

This is Refine.Graupel.Statement.Raw with one more oracle. The weights of a run are the first bytes of cSHAKE256 under their own
label, on the identifier of the run and the bytes of the new parties. A label that an oracle of signing also uses, or a short read,
makes Step or Real fail. A list that does not come from the first parties has no string, and no honest party asks for it. The other
limits are those of that file. -/
noncomputable section
namespace Refine.GraupelReshare.Raw
open Classical Common Common.Hop Rust _root_.Graupel Refine.Graupel
open Graupel.Reshare (Oracles)
open Refine.Graupel.Hash (start parts Standard)
open Refine.Graupel.Kmac (ext)
open Refine.Graupel.Raw (Point Block stream)
open Hash (First StandardWeights)

/-- The count of points that an input reads. -/
def width : Oracles → ℕ | .inl z => Graupel.Raw.width z | .inr x => if First x.2 then 1 else 0
/-- Point k of an input. -/
def spot : Oracles → ℕ → Point
  | .inl z, k => Graupel.Raw.spot z k
  | .inr x, _ => .inl (ascii "graupel/reshare-weights", parts [List.ofFn x.1, row (entries x.2)])
variable (σ : Reading) (L : ℕ)
/-- The blocks at the points of an input. -/
abbrev Blocks (z : Oracles) := Fin (width z) → Block L
variable {L} in
/-- The answer from the blocks, or the model's own answer a. -/
def read : (z : Oracles) → z.Ans → Blocks L z → z.Ans
  | .inl z, a, B => Graupel.Raw.read σ z a B
  | .inr x, a, B => if h : 0 < width (.inr x) then fun l k => ext (B ⟨0, h⟩) (46080 * l.val + k.val) else a
/-- Calls of the model's oracles, and calls for bytes. -/
abbrev Calls := Oracles ⊕ Point
abbrev Replies := Two Oracles.Ans fun _ : Point => Block L
/-- The oracles are read from the bytes. -/
def reading : (c : Calls) → Prog Calls (Replies L) (Replies L c)
  | .inl z => do
      let a : z.Ans ← call (R := Replies L) (.inl z)
      let B ← each (width z) fun k => (call (R := Replies L) (.inr (spot z k)) : Prog _ _ (Block L))
      pure (read σ z a B)
  | .inr x => call (R := Replies L) (.inr x)
/-- The private oracles of plain: the blocks of an input with a given answer, and the bytes at other points. -/
abbrev Kept := ((z : Oracles) × z.Ans) ⊕ Point
abbrev Held := Two (fun y : (z : Oracles) × z.Ans => Blocks L y.1) fun _ : Point => Block L
def held : (c : Kept) → PMF (Held L c) := laws (fun y => (given ((Oracles.dist y.1).bind fun a => (unif (Blocks L y.1)).map (a, ·))
  fun x => read σ y.1 x.1 x.2 = y.2).map (·.2)) fun _ => unif _
/-- A call for the bytes at a point of z takes the table's answer at z, and blocks that give it. -/
def plain : (c : Calls) → Prog (Oracles ⊕ Kept) (Two Oracles.Ans (Held L)) (Replies L c)
  | .inl z => call (R := Two Oracles.Ans (Held L)) (.inl z)
  | .inr x => if h : ∃ y : (z : Oracles) × Fin (width z), spot y.1 y.2 = x then do
      let v : h.choose.1.Ans ← call (R := Two Oracles.Ans (Held L)) (.inl h.choose.1)
      let B : Blocks L h.choose.1 ← call (R := Two Oracles.Ans (Held L)) (.inr (.inl ⟨_, v⟩))
      pure (B h.choose.2)
    else call (R := Two Oracles.Ans (Held L)) (.inr (.inr x))

/-- For each program with n calls, reading the oracles from uniform bytes differs from the model's table by at most
n 2 ^ (-359), and the program behind plain calls the table n times at most. -/
def Step : Prop := ∀ σ L (A : Prog Calls (Replies L) Bool) (n : ℕ), 2 ^ 25 ≤ L → Asks A n →
  |(lazy (laws Oracles.dist fun _ => unif _) (A.via (reading σ L)) (fun _ => none) true).toReal -
    (lazy Oracles.dist (aside (held σ L) (A.via (plain L))) (fun _ => none) true).toReal| ≤ n * (1 / 2 ^ 359) ∧
  Law.Calls Sum.isLeft (A.via (plain L)) n
/-- On the first bytes of the standards' functions, the answer that is read is that of the standard tables. -/
def Real : Prop := ∀ σ L (W : (z : Oracles) → z.Ans), 2 ^ 25 ≤ L → Standard σ (fun z => W (.inl z)) → StandardWeights W →
  ∀ z a, width z ≠ 0 → read σ z a (fun k => start (stream (spot z k)) L) = W z
end Refine.GraupelReshare.Raw
