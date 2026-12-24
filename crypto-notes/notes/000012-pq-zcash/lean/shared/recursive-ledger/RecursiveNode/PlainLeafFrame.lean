import RecursiveNode.WideLayout
/-! The recursive design: the frame of the plain leaf lk: a header of 10 words, root = H_lk(f, kw) (cv = the tag's chaining value); ports f, kw. The frame of ra (port: its root) and its list, laid out from raR. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
def lkS (id : K) (ka cv : Dg) : Stm := ⟨xr (v 0) (cs id) :: (zip xr (v4 6) (fT 0 64 10 (mapD cs cv) (v4 20) (v4 24))).l, (kx fT (cs 0) 10 (fun i => v (0 + i)) (mapD cs ka)).l ++ [v 0, v 1, cs 0], (v4 20).l ++ (v4 24).l⟩
def plS (id : K) (ka : Dg) : Stm := { lkS id ka ka with zs := [xr (v 0) (cs id)], port := (v4 6).l }
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows List in
/-- words 1..n the row words under bits on; f, kw from n + 2 on; ports: the list, then f, kw, .. -/
def raR (n : Nat) : Rel Ck := ⟨fun A v => (range' 1 n).map fun i => (.slot 1, .eqW A.tt (v.w i) (A.H 1051 [v.w (n + 2 * i), v.w (n + 2 * i + 1)])), fun _ v => v.w 0,
  fun A v => chA A v A.z (range' 1 n) :: (range' 1 n).flatMap fun i => [v.w (n + 2 * i), v.w (n + 2 * i + 1)]⟩
end CompiledCircuits.FrameRows
