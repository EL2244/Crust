import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Counted.Proof.Forgery.LawAt
import MoulinMajority.Counted.Proof.Forgery.LawWay
/-! # Streams by chunks, for any type of cells -/
open Cost
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Chunk
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
export MoulinMajority.Counted.Programs (worth)
export MoulinMajority.Adaptive.OnBytes.Stored (whole head way)
open MoulinMajority.Counted.Programs (Only Pieces worth_map worth_each lazy_calls lazy_call unif_onto At.tag)
open MoulinMajority.Counted.Forgery (pieceAt)
open MoulinMajority.Counted.Forgery.Laws (law_at tag_piece)
variable {Z : Type}

/-! ## Chunks give the stream -/
def glued (v : Fin (2 ^ 14) → Counted.Chunk) : Stream := fun i => v ⟨i / 2048, by omega⟩ (.ofNat 2048 i)
theorem chunk_at (u : Stream) (j : Fin (2 ^ 14)) (i : Fin 2048) : Counted.chunk j u i = u ⟨2048 * j + i, by omega⟩ := dif_pos _
theorem chunk_glued (v : Fin (2 ^ 14) → Counted.Chunk) (j : Fin (2 ^ 14)) : Counted.chunk j (glued v) = v j := funext fun i =>
  (chunk_at ..).trans (congrArg₂ v (Fin.ext (show (2048 * j.val + i.val) / 2048 = j by omega)) (Fin.ext (show (2048 * j.val + i.val) % 2048 = i by omega)))
theorem glued_chunk (u : Stream) : glued (fun j => Counted.chunk j u) = u := funext fun i =>
  (chunk_at ..).trans (congrArg u (Fin.ext (show 2048 * (i.val / 2048) + i.val % 2048 = i by omega)))
theorem only_whole (z : Z) : Only (fun u : Z × Part => u.1 = z) (whole z) := Only.map _ (Only.each fun _ => ⟨rfl, fun _ => trivial⟩)
theorem lazy_whole (z : Z) {_ : Fintype Stream} : lazy (V := Parts Z) (fun u => Stored.Part.law u.2) (whole z) (fun _ => none) = unif Stream := by
  have e : lazy (V := Parts Z) (fun u => Stored.Part.law u.2) (each (2 ^ 14) fun j => call (R := Parts Z) (z, .chunk j)) (fun _ => none) = unif _ :=
    lazy_calls _ (fun j (u : Z × Part) => u.2 = .chunk j) (fun _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ _ a b => Stored.Part.chunk.inj (a.symm.trans b))
      fun _ => lazy_call _
  refine (lazy_map glued _ _).trans ?_
  rw [e]
  exact unif_onto _ (fun u j => Counted.chunk j u) (fun v => funext (chunk_glued v)) glued_chunk
/-- The stream at z, where P gives the value of each part, and its first chunk followed by zeros. -/
def streamAt (P : (z : Z × Part) → Parts Z z) (z : Z) : Stream := glued fun j => P (z, .chunk j)
def front (u : Stream) : Stream := fun i => if i.val < 2048 then u i else 0
variable (P : (z : Z × Part) → Parts Z z) (z : Z)
theorem chunk_streamAt (j : Fin (2 ^ 14)) : Counted.chunk j (streamAt P z) = P (z, .chunk j) := chunk_glued _ j
theorem worth_whole : worth P (whole z) = some (streamAt P z) := worth_map (worth_each (v := fun j => P (z, .chunk j)) fun _ => rfl) _
theorem worth_head : worth P (head z) = some (front (streamAt P z)) := congrArg some (funext fun i => if_congr Iff.rfl rfl rfl |>.trans (by
  unfold front streamAt glued
  split_ifs with h
  exacts [by rw [show (⟨i / 2048, by omega⟩ : Fin (2 ^ 14)) = 0 from Fin.ext (show i.val / 2048 = 0 by omega)], rfl]))

/-! ## The points of the machine's private oracle -/
instance : Inj Part := ⟨fun
  | .short, .short, _ => rfl | .short, .chunk _, h => nomatch h | .chunk _, .short, h => nomatch h
  | .chunk _, .chunk _, h => congrArg _ (Fin.ext (Nat.succ.inj (num.inj h)))⟩
instance : Inj Fun := ⟨fun x y h => by
  cases x <;> cases y <;> try cases congrArg Val.fst h
  exacts [congrArg _ (Inj.out (α := Bytes) (pair.inj h).2), by cases Inj.out (α := Bytes × Bytes) (a₁ := (_, _)) (a₂ := (_, _)) (pair.inj h).2; rfl,
    by cases Inj.out (α := Bytes × Bytes × Bytes) (a₁ := (_, _, _)) (a₂ := (_, _, _)) (pair.inj h).2; rfl]⟩
instance : Inj UniformCell := ⟨fun
  | .pub f, .pub f', h => congrArg _ (Inj.out (a₁ := f) (a₂ := f') (pair.inj h).2) | .pub _, .own _, h => nomatch (pair.inj h).1
  | .own x, .own x', h => congrArg _ (Inj.out (a₁ := x) (a₂ := x') (pair.inj h).2) | .own _, .pub _, h => nomatch (pair.inj h).1⟩
variable [Data Z] (tag : ℕ)
theorem spot_inj [Inj Z] : Injective (spot (Z := Z) tag) := fun _ _ h =>
  Inj.out (α := Z × Part) (pair.inj (pair.inj (Prod.mk.inj h).2).1).2
theorem tag_spot (z : Z × Part) : At.tag (spot tag z) = tag := rfl
theorem spot_apart {Y : Type} [Data Y] {tag tag' : ℕ} (h : tag ≠ tag') (z : Z × Part) (y : Y × Part) : spot tag z ≠ spot tag' y :=
  fun e => h (congrArg At.tag e)
theorem spot_piece {tag : ℕ} (h : 10 ≤ tag) (z : Z × Part) (p) : spot tag z ≠ pieceAt p := fun e => by
  have := tag_piece p; rw [← e, tag_spot] at this; simp at this; omega
theorem spot_law (E : Library) [Flips E] : ∀ z : Z × Part, (E.law (spot tag z).1 (spot tag z).2).map (partOf z.2) = Stored.Part.law z.2
  | (_, .short) => law_at E rfl _ | (_, .chunk _) => law_at (n := 2048) E rfl _

/-! ## The cells of the relay -/
theorem pieces_cells : Pieces (V' := Parts UniformCell) UniformCell.law (fun z => Stored.Part.law z.2) (fun z => way (true, z)) Prod.fst where
  only | .pub (.hash _) => Only.call rfl | .pub (.g ..) => only_whole _ | .pub (.prf ..) => only_whole _ | .own _ => only_whole _
  law | .pub (.hash _) => lazy_call _ | .pub (.g ..) => lazy_whole _ | .pub (.prf ..) => lazy_whole _ | .own _ => lazy_whole _
variable (P : (z : UniformCell × Part) → Parts UniformCell z)
/-- The value of a cell, where P gives the value of each part. -/
def cellVal : (c : UniformCell) → c.Ans
  | .pub (.hash y) => P (.pub (.hash y), .short) | .pub (.g w y) => streamAt P (.pub (.g w y))
  | .pub (.prf key w y) => streamAt P (.pub (.prf key w y)) | .own x => streamAt P (.own x)
theorem worth_way : ∀ c, worth P (way (true, c)) = some (cellVal P c)
  | .pub (.hash _) => rfl | .pub (.g ..) => worth_whole .. | .pub (.prf ..) => worth_whole .. | .own _ => worth_whole ..
def cellFront : (c : UniformCell) → c.Ans → c.Ans | .pub (.hash _) => id | .pub (.g ..) => front | .pub (.prf ..) => front | .own _ => front
theorem worth_light : ∀ c, worth P (way (false, c)) = some (cellFront c (cellVal P c))
  | .pub (.hash _) => rfl | .pub (.g ..) => worth_head .. | .pub (.prf ..) => worth_head .. | .own _ => worth_head ..
end MoulinMajority.Adaptive.OnBytes.Code.Chunk
