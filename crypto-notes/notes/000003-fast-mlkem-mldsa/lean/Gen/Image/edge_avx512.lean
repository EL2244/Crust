import Isa.LinkHoles
/-! # Written by tools/Images.lean -/
namespace PQ.Image.edge_avx512
open Isa Isa.Link
set_option maxRecDepth 100000
def labels0 : List Nat := [0, 4, 16, 22, 26, 30, 32, 33]
def labels : List Nat := labels0 ++ ([])
def piece0 : List (BitVec 8) × List Nat := (unpack [159724892153866319122272243, 319623534691975581288696493314922115426] [195], [])
/-- 1 pieces of 512 instructions -/
def object (p : Core.Program) : Object := ⟨false, [piece0], labels, p.data⟩
def linked : Choice := (fun j => .ofNat 64 ([].getD j 0), fun j k => .ofNat 32 (([[]].getD j []).getD k 0))
end PQ.Image.edge_avx512
