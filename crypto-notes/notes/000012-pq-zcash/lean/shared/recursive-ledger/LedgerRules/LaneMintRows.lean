import LedgerRules.LaneNetworkRun
/-! Mint rows are the block's mints; every mint output (kind ≠ 0) is a row; marks for the screen. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {net : Prim} {o : Ops W4} {c : Cf W4 Bytes}
theorem net_block {s n lb hs ms s'} (h : (laneNet net o c).block s n lb hs ms = .ok s') : block o c s.1 n (cutG lb).1 hs ms = .ok s'.1 := by
  simp only [laneNet, laneG, Except.bind] at h
  split at h; · cases h
  split at h <;> cases h
  assumption
theorem rows_ms (on : c.off = 0) (dn : c.dn = W4.ofNat) {s n lb hs ms s'} (h : (laneNet net o c).block s n lb hs ms = .ok s') :
    (mintRows c lb hs).map (·.2) = ms := by
  obtain ⟨b, A⟩ := block_ok (y := ((cutG lb).1, hs, ms)) on (net_block h)
  refine .trans ?_ A.owed.symm
  have k : ∀ l : List ((Nat × Bool × Sec Bytes) × W4 × Int), (((l.flatMap (idsX c)).filter (·.2.kind != 0)).map fun m => (m.1, W4.ofNat m.2.w, UInt64.ofNat m.2.v)) =
      l.flatMap fun x => conv c (itemMints c.P x.1.1 (item c x.1 x.2.1 x.2.2)) := fun l => by
    rw [List.filter_flatMap, List.map_flatMap]; congr 1; funext x
    unfold idsX itemIds itemMints conv; cases hMu c.P _ <;> simp [mints_ids, isMint, dn]
  rw [mintRows, List.map_map]; exact k _
theorem out_row (on : c.off = 0) {s n lb hs ms s'} (h : (laneNet net o c).block s n lb hs ms = .ok s') {x} (hx : x ∈ (reads c).secs ((cutG lb).1, hs, ms))
    {q} (hq : q ∈ x.1.2.2.outs) (k : q.kind ≠ 0) : ∃ i, (q.d + 2 ^ 96 * q.kind, i, W4.ofNat q.w, UInt64.ofNat q.v) ∈ mintRows c lb hs := by
  obtain ⟨b, A⟩ := block_ok (y := ((cutG lb).1, hs, ms)) on (net_block h)
  have d := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (A.ctx x hx)).2
  have oi : (item c x.1 x.2.1 x.2.2).outs = x.1.2.2.outs := by unfold item; split <;> simp [Item.outs, Sec.tx]
  have : (idsX c x).map (·.2) = x.1.2.2.outs := by
    unfold idsX itemIds at d ⊢; rw [oi] at d ⊢
    cases g : hMu c.P _ <;> simp only [g, Option.toList, List.flatMap_nil, List.flatMap_singleton] at d ⊢
    · exact (List.eq_nil_of_length_eq_zero d.symm).symm
    · exact ids_all d
  obtain ⟨m, a, rfl⟩ := List.mem_map.mp (this ▸ hq)
  exact ⟨m.1, List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x, hx, a⟩, by simpa using k⟩, rfl⟩⟩
/-- own mints are marked, never kept; test: the payment protocol's ((X.minted o P au vr ·).isSome) -/
def marks (test : Nat × Nat × W4 × U → Bool) (x : Sec Bytes) : List (Out Nat) := x.outs.filter fun q => q.kind != 0 && test (q.d + 2 ^ 96 * q.kind, 0, .ofNat q.w, .ofNat q.v)
/-- the lane press with no bundle: screen, marks, signed section -/
def pressFree (net : Prim) (c : Cf W4 Bytes) (seed label kt y : Nat) (test) (x : Sec Bytes) (rnd : Bytes) :=
  if (x.dig c).isSome && vO x.outs ≤ x.vin then some (marks test x, signSec net c seed label kt y x (x.head c).1 0 rnd) else none
example {a e} : (cfNet net a e).dn = W4.ofNat := rfl
#print axioms rows_ms
#print axioms out_row
end LedgerRules.ChainCircuits.TransparentLane
