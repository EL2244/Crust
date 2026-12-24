import TfCore.Funs
/-! # Models of `BitMatrix` -/
open Aeneas Aeneas.Std Result Faest TfCore

namespace tf_core.bits

/-- A matrix stands for its entries. The padding of a row, which is zero, has no counterpart. -/
structure BitMatrix where
  rows : Nat
  lanes : Nat
  data : _root_.Array (_root_.Array Bool)

namespace BitMatrix

def entry (M : BitMatrix) (row lane : Nat) : Bool := (M.data.getD row #[]).getD lane false
def ofFn (rows lanes : Nat) (f : Nat → Nat → Bool) : BitMatrix :=
  ⟨rows, lanes, .ofFn (n := rows) fun row => .ofFn (n := lanes) fun lane => f row lane⟩
/-- A row, padded to whole bytes. -/
def rowBytes (M : BitMatrix) (row : Nat) : List U8 := bytes ((M.lanes + 7) / 8) (tab M.lanes (M.entry row))
/-- The code can read or write this row. -/
abbrev Has (M : BitMatrix) (row : Usize) : Prop := row.val < M.rows ∨ M.lanes = 0

def zero (rows lanes : Usize) : Result BitMatrix := ok (ofFn rows.val lanes.val fun _ _ => false)
def from_bytes (rows lanes : Usize) (encoding : Slice U8) : Result BitMatrix :=
  let width := (lanes.val + 7) / 8
  let all := (bits encoding.val).toArray
  if encoding.length = rows.val * width then
    ok (ofFn rows.val lanes.val fun row lane => all.getD (8 * width * row + lane) false)
  else fail .panic
def to_bytes (M : BitMatrix) : Result (alloc.vec.Vec U8) :=
  let all := (List.range M.rows).flatMap M.rowBytes
  if h : all.length ≤ Usize.max then ok (.from all h) else fail .panic
def row_bytes (M : BitMatrix) (row : Usize) : Result (Slice U8) :=
  if h : M.Has row ∧ (M.rowBytes row.val).length ≤ Usize.max then ok (.from _ h.2) else fail .panic
def from_elements (elements : Slice gf128.Gf128) : Result BitMatrix :=
  ok (ofFn elements.length 128 fun row => (elements.val.getD row 0).val.getLsbD)
def to_elements (M : BitMatrix) : Result (alloc.vec.Vec gf128.Gf128) :=
  let all : List gf128.Gf128 := tab M.rows fun row => ⟨bvOfFn 128 (M.entry row)⟩
  if h : M.lanes = 128 ∧ all.length ≤ Usize.max then ok (.from all h.2) else fail .panic
def get (M : BitMatrix) (row lane : Usize) : Result Bool :=
  if row.val < M.rows ∧ lane.val < M.lanes then ok (M.entry row.val lane.val) else fail .panic
def slice_lanes (M : BitMatrix) (range : core.ops.range.Range Usize) : Result BitMatrix :=
  if range.end.val ≤ M.lanes then
    ok (ofFn M.rows (range.end.val - range.start.val) fun row lane => M.entry row (range.start.val + lane))
  else fail .panic
def xor_row (M : BitMatrix) (row : Usize) (source : BitMatrix) («from» : Usize) : Result BitMatrix :=
  if source.lanes ≤ M.lanes ∧ M.Has row ∧ source.Has «from» then
    ok (ofFn M.rows M.lanes fun r lane =>
      M.entry r lane ^^ (r = row.val && lane < source.lanes && source.entry «from».val lane))
  else fail .panic
def mix_rows (M «public» : BitMatrix) : Result BitMatrix :=
  if «public».lanes = M.rows then
    ok (ofFn «public».rows M.lanes fun row lane =>
      Nat.rec false (fun j sum => sum ^^ («public».entry row j && M.entry j lane)) M.rows)
  else fail .panic
def transpose (M : BitMatrix) : Result BitMatrix := ok (ofFn M.lanes M.rows fun row lane => M.entry lane row)
def Insts.CoreOpsBitBitXorShared0BitMatrixBitMatrix.bitxor (M N : BitMatrix) : Result BitMatrix :=
  if M.rows = N.rows ∧ M.lanes = N.lanes then ok (ofFn M.rows M.lanes fun row lane => M.entry row lane ^^ N.entry row lane)
  else fail .panic

end BitMatrix
end tf_core.bits
