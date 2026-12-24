import LedgerRules.BuiltLaneNode
import LedgerRules.LaneMintRows
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe _root_.Lane
variable {net : Prim} {o : Ops W4} {c : Cf W4 Bytes}
theorem st_lim {B s} (h : cSt c s ⊆ B) : stDig (c.lim B) s = stDig c s := by
  have h5 := List.append_subset.mp h
  have h6 := List.append_subset.mp h5.2
  unfold stDig; rw [tr_lim c h5.1, tr_lim c h6.1]
  exact th_lim h6.2 fun _ h => th_lim h fun _ h => lim_h (h (.head _))
/-- a joiner holds the state after the last block, on listed calls -/
theorem join_ok {H s n lb hs ms t U seen u} (g : LaneTies c H) (h : (laneNet net o c).block s n lb hs ms = .ok t)
    (j : join net o c lb U seen = some u) (nc : NC H (zero o) ((cSt c t.1 ++ cSt c u.1).map toW)) :
    u.1.U.Perm t.1.U ∧ u.1.seen.Perm t.1.seen ∧ u.1.B = t.1.B := by
  obtain ⟨b, A⟩ := block_ok (y := ((cutG lb).1, hs, ms)) g.on (net_block h)
  have d : c.dec (cutG lb).1 = some b := A.dec
  simp only [join, d, Option.bind_eq_bind, Option.bind_some, Option.ite_none_right_eq_some, beq_iff_eq] at j
  obtain ⟨a, j⟩ := j; cases j
  have := st_binds (c := c.lim _) (lim_nc g nc) ((st_lim (List.subset_append_right ..)).trans a) ((st_lim (List.subset_append_left ..)).trans A.tail.2)
  exact ⟨this.1, this.2, A.tail.1⟩
#print axioms join_ok
