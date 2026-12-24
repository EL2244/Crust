import LedgerRules.MintLaneCredit
/-! The stream against the node: the true answer passes both tests, and an answer that passes is the block's bodies, mints and rows, unless it shows a hash collision. -/
namespace LedgerRules.ChainCircuits.PS
open List HeaderBytes TransparentLane
variable (P : Par) (o : Ops W4)
def strOf (x : Bytes) : Str := (((blkC P).parse x).map fun y => ⟨HeaderBytes.txs (unw y.1), (unw y.1).map (stampW P o), y.2⟩).getD ⟨[], [], []⟩
variable {P o}
theorem own_ok {x r} (a : rootOf P o x = some r) : (strOf P o x).ok P o r = true := by
  obtain ⟨⟨ws, ms⟩, p, rfl⟩ := Option.map_eq_some_iff.1 a
  have k := (Codec.enc_parse _ p).1
  obtain ⟨⟨a, b⟩, c, d⟩ := (blkC_ok P).1 k
  rw [← unw_wire k] at a b; rw [length_map] at a
  have b := fun y m => (packC_ok P).1 (b _ (mem_map_of_mem (a := y) m))
  have t := txs_len fun y m => by simpa [wire] using (b y m).1.1
  have w : ∀ z ∈ HeaderBytes.txs (unw ws), z.wf P := fun z m => let ⟨y, u, v⟩ := mem_flatMap.1 m; (b y u).1.2 z v
  have n : ∀ l : List (Body W4), (∀ z ∈ l, z.wf P) → (l.flatMap (·.leaves)).length ≤ l.length * 2 ^ 16 := fun l h => by
    induction l with
    | nil => exact Nat.le_refl _
    | cons z l ih =>
      have := ih fun y m => h y (.tail _ m); have := h z (.head _)
      simp only [Body.wf, Body.leaves, flatMap_cons, length_append, length_map, length_cons, length_nil] at *; omega
  have := n _ w
  simp only [strOf, p, Option.map_some, Option.getD_some, Str.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨w, d⟩, by simp only [Str.nl, length_map]; omega⟩, own_root P o _ _ _⟩
theorem node_str {Hs L Ln Check s x s' b ms} (h : checkBytes P o Hs L Ln Check s x = .ok (s', b, ms)) :
    (strOf P o x).bs = b.flatten.map (·.1) ∧ (strOf P o x).ms = ms := by
  unfold checkBytes at h
  split at h; · cases h
  split at h; · cases h
  split at h; rotate_left; · cases h
  split at h; · cases h
  split at h
  · next ws _ a _ l c _ _ _ _ _ =>
    cases h; rw [strOf, a, mapM_res c]
    simp [HeaderBytes.txs, unw, wire, zip_map', map_flatten, flatMap_def, Function.comp_def]
  · cases h
/-- STREAM. y, lb': a server's answer for a block that the node accepted -/
theorem stream_node {net k Hs L Check hd lb x b ms} {c : Cf W4 Bytes} {s s'} (n : ChainCircuits.NumInj o) (on : ∀ c, P.off c = false) (hC : 0 < P.C) (off : c.off = 0)
    (cw : c.word = wordM net.H) (cd : c.dec = decB net.H k) (h : checkNode P o Hs L (laneNet net o c) Check s hd lb x = .ok (s', b, ms)) :
    ((strOf P o x).ok P o hd.1.2 = true ∧ laneOk net o c lb hd.2 = true) ∧ ∀ (y : Str) lb' hs, y.ok P o hd.1.2 = true → laneOk net o c lb' hd.2 = true →
      (y.bs = b.flatten.map (·.1) ∧ y.ms = ms ∧ mintRows c lb' hs = mintRows c lb hs) ∨
      (∃ u ∈ y.calls P o, ∃ v ∈ (strOf P o x).calls P o, u ≠ v ∧ o.H u.1 u.2 = o.H v.1 v.2) ∨
      ∃ u ∈ laneC net lb', ∃ v ∈ laneC net lb, u ≠ v ∧ net.H u.1 u.2 = net.H v.1 v.2 := by
  obtain ⟨_, ⟨r, w⟩, bl⟩ := (withLane_ok ..).1 h
  obtain ⟨_, A⟩ := block_ok (y := ((cutG lb).1, Blk.heads o P b, ms)) off (net_block bl)
  have d := A.dec; rw [cd] at d
  obtain ⟨_, d, _⟩ := Option.map_eq_some_iff.1 d
  have lo : laneOk net o c lb hd.2 = true := Bool.and_eq_true_iff.2 ⟨by rw [(Option.filter_eq_some_iff.1 d).1]; rfl, beq_iff_eq.2 w⟩
  have e := node_str (checkNode_inv _ _ _ _ _ h).1
  exact ⟨⟨own_ok r, lo⟩, fun y lb' hs a a' => (stream_bind n on hC a (own_ok r)).elim
    (fun q => (lane_bind cw cd a' lo).imp (fun t => ⟨q ▸ e.1, q ▸ e.2, t⟩) .inr) fun q => .inr (.inl q)⟩
/-- found reads bodies and mints only -/
theorem found_str {W} [DecidableEq W] {o : Ops W} {Xs au vr ms} (ch : List (Blk W)) : found o P Xs au vr ch ms =
    (ch.map (·.flatten.map (·.1))).flatten.flatMap (fun b => Xs.flatMap (·.scan o P au vr b)) ++ ms.flatMap fun m => Xs.filterMap (·.minted o P au vr m) := by
  simp only [found, ← flatMap_def, flatMap_assoc, flatMap_map]
end LedgerRules.ChainCircuits.PS
#print axioms LedgerRules.ChainCircuits.PS.stream_node
