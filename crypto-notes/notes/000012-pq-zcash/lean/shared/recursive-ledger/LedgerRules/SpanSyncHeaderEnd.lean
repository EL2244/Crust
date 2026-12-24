import LedgerRules.SpanSyncMasked
import LedgerRules.SpanSyncHeaders
/-! span_sync for the syncing program, with state and headers. -/
set_option maxRecDepth 20000
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane
open TowerProofs (OP)
open TowerProofs.SliceQuantum TowerProofs.SliceQuantum.TL TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes
open Leaf (Dg d4)
variable {σ τ ρ : Type}
namespace Cfg
variable {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt}
variable (b l g) in
/-- The test; tables of 2^13 places, as stmU fills them (needed for compact proofs to pass, not for safety) -/
def syncOk : Bool := (b :: l).all (fun x => SharedImage.hw x.2.1.m 14 = 13) && mixOkS b l g
attribute [local irreducible] NestKS SafeT GivesKS okKS ckK tabOk UnitsA mixOkS in
/-- End. State = replay; equal header roots give equal bodies, mints, pool state (bodies under 2^32), or a hash collision among header claims; no proof read; and span_sync's end. -/
theorem span_head (o : syncOk b l g = true) : ∃ k : tabOk b l = true, let h := tab_el k; let cs := cfg b l; let R := rw b l; let I := I0 h; let P := (cs 0).P
    let Syn := fun L Lb Ck bl deep => SynH I P (H0 cs) (schC cs) (idx l) L Lb Ck bl deep fun t => (R (idx l t)).cap; let F := fam h QuadByteHash.p12
    (∀ L Lb Ck bl deep es ch s A, Syn L Lb Ck bl deep es ch s A → (archS I.o P (H0 cs) (schC cs) (ch.map (mb I.o))).st = s.1 ∧ ∀ L' Lb' Ck' bl' deep' es' ch' s' A', Syn L' Lb' Ck' bl' deep' es' ch' s' A' →
      es.map (·.1.1.2) = es'.map (·.1.1.2) → (∀ b ∈ ch ++ ch', (bods b).1.length < 2 ^ 32) →
      (ch.map bods = ch'.map bods ∧ s.1 = s'.1) ∨ ∃ c ∈ headCl (I := I) F (es.map (·.1)) ch, ∃ d ∈ headCl (I := I) F (es'.map (·.1)) ch', c ≠ d ∧ I.o.H c.1 c.2 = I.o.H d.1 d.2) ∧
    ∃ (n : ∀ r, (R r).c.ts = 1) (Dn : ℕ → _), (∀ r, TowerProofs.GSeal.ImagePinning.fdOf TowerProofs.GSeal.ImagePinning.gB (R r).m = (R r).pin ∧ GivesKS ((b :: l).getD r b) (n r) (Dn r) (g (R r).pin)) ∧
    ∀ ptr pa bl L (Ck : ℕ → Ask → Bool), (∀ t q, let r := R (idx l t); Ck t q = true → ∃ cp, ckK ptr pa bl cp r.m (g r.pin).isSome q = true) →
      let End := fun Fr ch (A : List (ℕ × Ask)) => let As := fun r => (A.filter (idx l ·.1 = r)).map (·.2)
        NestKS (fun r => Dn r ptr pa bl (As r)) (fun r => (R r).c.UnitsA (n r) (As r)) (fun Y => SafeT h Fr ch (Y ∘ idx l)) (range (l.length + 1)) fun _ => []
      (∀ Lb deep es ch s A, Syn L Lb Ck bl deep es ch s A → End (Fresh ch) ch A) ∧
      ∀ ln v0 sub must, let q := laneC b l ln v0 sub must
        ∀ deep es ch s A, Syn L (laneNet (primL ln v0) I.o q) Ck bl deep es ch s A → ∀ Sh Bx, Sm Bx → let lz := (es.map (·.2.2)).map fun x => (cutG x).1; let BL := laneB I.o q Sh Bx (lblks I.o P lz ch)
          OrBreak shaW (shaIn ln) (shaH ln) (zero I.o) (BL.map toW) ([] : List Unit) (fun _ => []) (LaneSafe I.o P q (q.lim BL) Sh lz ch s.2.1 ∧ End True ch A) := by
  obtain ⟨k, n, Dn, p, z⟩ := span_sync (Bool.and_eq_true_iff.1 o).2
  have u : ∀ t t', idx l t = idx l t' → (fam (tab_el k) QuadByteHash.p12).sch t = (fam (tab_el k) QuadByteHash.p12).sch t' := fun t t' e => by show schC _ t = schC _ t'; simp only [schC, cfg, e]
  exact ⟨k, fun _ _ _ _ _ _ _ _ _ a => ⟨SynH.state (I := I0 (tab_el k)) u a, fun _ _ _ _ _ _ _ _ _ => SynH.same (I := I0 (tab_el k)) (I0 (tab_el k)).num u a⟩, n, Dn, p, fun ptr pa bl L Ck c =>
    ⟨fun _ _ _ _ _ _ a => (z ptr pa bl L Ck c).1 _ _ _ _ _ a.syn, fun _ _ _ _ _ _ _ _ _ a => (z ptr pa bl L Ck c).2 _ _ _ _ _ _ _ _ a.syn⟩⟩
#print axioms span_head
end Cfg
end CompiledCircuits
