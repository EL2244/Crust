import LedgerRules.MultiVersionDevice
import LedgerRules.EitherVersionStream
/-! The device's other entry points with several versions: mints take no version; SHOW reads the row; honest presses pass chkB. -/
namespace LedgerRules.ChainCircuits.BranchPress
open List TransparentLane PS
/-- memo version 1's par and keys; no KEM field is read -/
def v1 : PS W4 := ps1 ⟨0, 0, 0, 0, fun _ => [], fun _ => true, fun _ m => ([], m), fun k _ => k.1, fun x _ => x, fun _ => 0, fun _ _ => true⟩
def shwM (o : Ops W4) (P : Par) := v1.shwM o P
def ownRow (o : Ops W4) (P : Par) := PS.ownRow o P v1
def shw {W} [DecidableEq W] (o : Ops W) (P : Par) (row : U → List (Vs W × Bool)) (d : Nat) (sd : W) (c : Card W) (en : W) (j : Nat) : Option (Adr W × W) := do
  match ← (row P.branch).find? (·.1.s.has j) with | (.inl X, _) => X.shw o P d sd c en j | (.inr X, _) => X.shw o P d sd c en j
/-- SHOWN, PAID, FOUND by every reader, whatever other versions it knows -/
theorem shown_found {net K Xs ch rows} {o : Ops W4} {P : Par} {Hs : Hist} {c : Cf W4 Bytes} {a : Arch W4 (Hs.S W4)} (on : ∀ c, P.off c = false)
    (off : c.off = 0) (dn : c.dn = W4.ofNat) {s n lb hs ms s' x l d sd cd en k} {q : Lane.Out Nat}
    (h : (laneNet net o c).block s n lb hs ms = .ok s') (hx : x ∈ (TransparentLane.reads c).secs ((cutG lb).1, hs, ms)) (m : q ∈ x.1.2.2.outs)
    (sh : shwM o P d sd cd en k = some (q.kind, q.d, .ofNat q.w)) (r : mintRows c lb hs ⊆ rows) (ml : l ∈ a.leaves) (f : ms.map (mintCm o) ⊆ l) :
    q ∈ TransparentLane.marks (ownRow o P (cd.avk o d sd) (cd.view o sd)) x.1.2.2 ∧
    Minted o P v1 (cd.avk o d sd) (cd.view o sd) (mintRows c lb hs) q (PD.Has o P Hs (.inl (ps1 K) :: Xs) a ch rows (cd.avk o d sd) (cd.view o sd)) :=
  ⟨shown_marked on sh m, PD.shown_found (X := .inl (ps1 K)) on off dn h hx m sh (.head _) r ml f⟩
theorem shw_row {W} [DecidableEq W] {o : Ops W} {P row d sd c en j r} (h : shw o P row d sd c en j = some r) :
    ∃ V ∈ row P.branch, V.1.s.has j = true := let ⟨V, a, _⟩ := Option.bind_eq_some_iff.1 h; ⟨V, mem_of_find?_eq_some a, find?_some (p := fun V : Vs W × Bool => V.1.s.has j) a⟩
/-- a press that passes its version's check passes the row's: whole_pay*, whole_seed* lift -/
theorem press_row {W} [DecidableEq W] {o : Ops W} {P : Par} {row : U → List (Vs W × Bool)} {Y fl ys d sd R c en ln own x} {q : SReq W}
    (m : (Y, fl) ∈ row q.hd.branch) (u : ∀ V ∈ row q.hd.branch, V.1.s.par o = Y.s.par o → V = (Y, fl)) (e : (Y.s.parse o q.hd.memo).isSome = true) :
    pressL o P d sd R (chkB o P row ys) c en ln own q x = pressL o P d sd R (if fl then Y.chk o P ys else Y.chkPayee o P ys) c en ln own q x := by
  simp only [pressL, pressN, press, chkB_eq (pick_of m u e)]; cases fl <;> rfl
end LedgerRules.ChainCircuits.BranchPress
#print axioms LedgerRules.ChainCircuits.BranchPress.shown_found
#print axioms LedgerRules.ChainCircuits.BranchPress.shw_row
#print axioms LedgerRules.ChainCircuits.BranchPress.press_row
