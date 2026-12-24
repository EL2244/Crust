import LedgerRules.LiveBytes
import LedgerRules.LanePort
/-! The node (checkNode): what pool and lane accept passes as header, lane bytes and pool bytes; undo. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Lb : LaneB W} {s s' : St W (Hs.S W) × Lb.S} {lb b ms}
theorem fold_unit {α} (l : List α) : l.foldlM (fun (_ : Unit) _ => (pure () : Except Ck Unit)) () = .ok () := by
  induction l with | nil => rfl | cons _ _ ih => exact ih
theorem applyN_iff (hP : P.Ok) : applyN o P Hs Lb s lb b ms = .ok s' ↔ (∀ m ∈ ms, m.2.2 ≤ P.MAX ∧ m.1 < 2 ^ 256) ∧
    apply o P Hs s.1 b (ms.map (mintCm o)) = .ok s'.1 ∧ Lb.block s.2 s.1.n lb (b.heads o P) ms = .ok s'.2 := by
  rw [applyN_ok, ← and_assoc]
  refine and_congr_left fun _ => ?_
  simp only [applyL, lane_, bind_ok, need_ok hP, all_eq_true, Bool.and_eq_true, decide_eq_true_eq, exists_const, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq, and_true]
  exact and_congr_right fun _ => ⟨fun ⟨_, _, _, a, _, _, e⟩ => e ▸ a, fun a => ⟨(), fold_unit _, _, a, (), fold_unit _, rfl⟩⟩
/-- with a lane whose undo inverts its block step, the node's undo does -/
theorem applyN_undo (hP : P.Ok) (law : Law o P Hs) {vs as} (h : Spec o P Hs vs as s.1) (a : applyN o P Hs Lb s lb b ms = .ok s')
    (u : ∀ l n lb hs ms l', Lb.block l n lb hs ms = .ok l' → Lb.undo l' (Lb.mark l) = l) :
    (undo Hs s'.1 (mark P Hs s.1), Lb.undo s'.2 (Lb.mark s.2)) = s :=
  let ⟨_, a, c⟩ := (applyN_iff hP).1 a; Prod.ext (h.undo hP law a) (u _ _ _ _ _ _ c)
end
variable {o : Ops W4} {P : Par} {Hs : Hist} {L : Lim} {Lb : LaneB W4} {Check : List W4 → Bytes → Bool} {vs as}
  {s s' : St W4 (Hs.S W4) × Lb.S} {l : List (Pack W4 × Bytes)} {ms : List Mint} {lb}
theorem node_live (hP : P.Ok) (wd : P.Wide) (law : Sound o P Hs) (h : Spec o P Hs vs as s.1)
    (ap : applyN o P Hs Lb s lb (l.map (·.1)) ms = .ok s') (cnt : l.length < 2 ^ 16)
    (ne : ∀ p ∈ l, p.1 ≠ [] ∧ p.2.length < 2 ^ 32 ∧ ∀ y ∈ p.1, y.1.till.toNat < 2 ^ 32)
    (c : ∀ y ∈ l, Check (y.1.stmt o P L) y.2 = true) (z : L.fits (printBlk P l ms).length l) (r : Blk.sorted o P (l.map (·.1))) :
    checkNode P o Hs L Lb Check s (header P o s'.1 l ms, Lb.word lb) lb (printBlk P l ms) = .ok (s', l.map (·.1), ms) :=
  let ⟨a, b⟩ := (applyN_ok ..).1 ap
  (withLane_ok ..).2 ⟨bytes_live (Ln := lane_) (s := (s.1, ())) (s' := (s'.1, ())) hP wd law h a cnt ne c z r,
    ⟨rootOf_print P o _ (wire_ok (Ln := lane_) (s := (s.1, ())) (s' := (s'.1, ())) hP wd law h a cnt ne), rfl⟩, b⟩
end LedgerRules.ChainCircuits
