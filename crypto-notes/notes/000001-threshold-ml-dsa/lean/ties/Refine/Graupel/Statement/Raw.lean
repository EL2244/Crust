import Refine.Graupel.Statement.KmacGame
import Graupel.Statement.Costs
import Common.Hops.Statement.Layers
import Common.Dist
/-! # The oracles, read from the bytes of cSHAKE256 and SHAKE128

The games take a table with one uniform answer for each input of each oracle of the model. Here one random function gives L bytes
for a customization string and an input, or for an input of SHAKE128. The parties read it as src/hash.rs reads the standards'
functions, under the labels of oracleLabels and through the samplers, and any program reads the bytes at any point. Step says that
this is the model's table, beside a named program that answers the calls for bytes. So two uses under one label, a short read or a
biased sampler make Step or Real fail. H, ExpandA and the halves of the table's rows stay as in the model, apart from the bytes, and
so does a coin whose list of pieces has 2 ^ 61 bytes or more. Calls are classical. As written, plain draws whole blocks among those
that give a value; by hand, this is sampling of the refused tries and of the dropped bits. -/
noncomputable section
namespace Refine.Graupel.Raw
open Classical Common Common.Hop Rust _root_.Graupel
open Refine.Graupel.Hash (Stream start below draws parts oracleLabels Standard)
open Refine.Graupel.Kmac (ext)
open Fips204.Keccak (cshake256 shake128)

/-- A customization string with an input of cSHAKE256, or an input of SHAKE128. -/
abbrev Point := (Bytes × Bytes) ⊕ Bytes
def stream : Point → Stream | .inl x => cshake256 x.1 x.2 | .inr x => shake128 x
/-- The count of points that an input reads. -/
def width : Oracle → ℕ
  | .streams _ => 8 * 8 * 48
  | z => if ∀ a ∈ Hash.fields z, a.length < 2 ^ 61 then (oracleLabels z).length else 0
/-- Point k of an input. -/
def spot : Oracle → ℕ → Point
  | .streams id, k => .inr (ascii "graupel/generator" ++ List.ofFn id ++ [.ofNat _ (k / 384), .ofNat _ (k / 48 % 8), .ofNat _ (k % 48)])
  | z, k => .inl (ascii ((oracleLabels z).getD k ""), parts (Hash.fields z))
/-- The answer from the streams f of the points, or the model's own answer a. -/
def out (σ : Reading) : (z : Oracle) → z.Ans → (ℕ → Stream) → z.Ans
  | .H _, a, _ | .expandA _, a, _ | .halvesSk _, a, _ | .halvesOk _, a, _ => a
  | .coinCommit .., _, f => (start (f 0) 64, start (f 1) 64)
  | .coin .., _, f => start (f 0) 64
  | .blockId .., _, f | .gate .., _, f => start (f 0) 48
  | .streams _, _, f => σ fun n =>
      (draws 2 (fun x => if x < 85 * 769 then some (x % 769) else none) (f (n / 512)) 512 0).getD (n % 512) 0
  | .wCommit .., _, f => (start (f 0) 64, below _ _ (f 1))
  | .lockMatrix .., _, f => fun (r : Fin 64) (k : Fin 4) (i : Fin 256) =>
      below P (64 * 4 * 256) (f 0) (.ofNat _ (1024 * r + 256 * k + i)) - 384
  | .zMask .., _, f => below _ _ (f 0)
variable (σ : Reading) (L : ℕ)
abbrev Block := Fin L → Fin 256
/-- The blocks at the points of an input. -/
abbrev Blocks (z : Oracle) := Fin (width z) → Block L
variable {L} in
def read (z : Oracle) (a : z.Ans) (B : Blocks L z) : z.Ans :=
  if width z = 0 then a else out σ z a fun k => if h : k < width z then ext (B ⟨k, h⟩) else 0
/-- Calls of the model's oracles, and calls for bytes. -/
abbrev Calls := Oracle ⊕ Point
abbrev Replies := Two Oracle.Ans fun _ : Point => Block L
/-- The oracles are read from the bytes. -/
def reading : (c : Calls) → Prog Calls (Replies L) (Replies L c)
  | .inl z => do
      let a : z.Ans ← call (R := Replies L) (.inl z)
      let B ← each (width z) fun k => (call (R := Replies L) (.inr (spot z k)) : Prog _ _ (Block L))
      pure (read σ z a B)
  | .inr x => call (R := Replies L) (.inr x)
/-- The private oracles of plain: the blocks of an input with a given answer, and the bytes at other points. -/
abbrev Kept := ((z : Oracle) × z.Ans) ⊕ Point
abbrev Held := Two (fun y : (z : Oracle) × z.Ans => Blocks L y.1) fun _ : Point => Block L
def held : (c : Kept) → PMF (Held L c) := laws (fun y => (given ((Oracle.dist y.1).bind fun a => (unif (Blocks L y.1)).map (a, ·))
  fun x => read σ y.1 x.1 x.2 = y.2).map (·.2)) fun _ => unif _
/-- A call for the bytes at a point of z takes the table's answer at z, and blocks that give it. -/
def plain : (c : Calls) → Prog (Oracle ⊕ Kept) (Two Oracle.Ans (Held L)) (Replies L c)
  | .inl z => call (R := Two Oracle.Ans (Held L)) (.inl z)
  | .inr x => if h : ∃ y : (z : Oracle) × Fin (width z), spot y.1 y.2 = x then do
      let v : h.choose.1.Ans ← call (R := Two Oracle.Ans (Held L)) (.inl h.choose.1)
      let B : Blocks L h.choose.1 ← call (R := Two Oracle.Ans (Held L)) (.inr (.inl ⟨_, v⟩))
      pure (B h.choose.2)
    else call (R := Two Oracle.Ans (Held L)) (.inr (.inr x))

/-- For each program with n calls, reading the oracles from uniform bytes differs from the model's table by at most
n 2 ^ (-359), and the program behind plain calls the table n times at most. -/
def Step : Prop := ∀ σ L (A : Prog Calls (Replies L) Bool) (n : ℕ), 2 ^ 25 ≤ L → Asks A n →
  |(lazy (laws Oracle.dist fun _ => unif _) (A.via (reading σ L)) (fun _ => none) true).toReal -
    (lazy Oracle.dist (aside (held σ L) (A.via (plain L))) (fun _ => none) true).toReal| ≤ n * (1 / 2 ^ 359) ∧
  Law.Calls Sum.isLeft (A.via (plain L)) n
/-- On the first bytes of the standards' functions, the answer that is read is that of the standard table, whatever the model's own
answer is. -/
def Real : Prop := ∀ σ L O, 2 ^ 25 ≤ L → Standard σ O → ∀ z a, width z ≠ 0 →
  read σ z a (fun k => start (stream (spot z k)) L) = O z
end Refine.Graupel.Raw
