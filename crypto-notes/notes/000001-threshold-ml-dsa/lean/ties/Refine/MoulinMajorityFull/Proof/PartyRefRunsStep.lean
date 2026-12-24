import Refine.MoulinMajorityFull.Proof.PartyRefRunsDrop
import Refine.MoulinMajorityFull.Proof.PartyTakes
open Common Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical Aeneas.Std.WP
namespace RefRuns

def mapStood : Stood runs.Done End → Stood (DoneQ batch.Ready) EndQ
  | .waiting m => .waiting m
  | .done o => .done (Parts.doneQ o)
  | .ended e => .ended (Parts.endQ e)

theorem refruns_chain_step (X : Rust.Ext) (hf : DutyFun X) {c : host.Chain runs.Done}
    {qc : Chain (DutyQ batch.Ready Signing)} (hc : ChainLike X c qc) (h : Host) (gg : Option Got)
    {y : Stood (DoneQ batch.Ready) EndQ × Chain (DutyQ batch.Ready Signing) × Host}
    (hq : Chain.step (Parts.run X) qc h gg = .ok y) :
    ∃ s c' h', Chain.step (fun f l => f l) c.c h gg = .ok (s, c', h') ∧ y.1 = mapStood s ∧ y.2.1.tape = c'.tape ∧
      y.2.1.left = c'.left ∧ y.2.1.duty = qc.duty ∧ y.2.2 = h' := by
  obtain ⟨d, hd, hdu, ht⟩ := hc
  have hex : ∃ d', Parts.DutyIs X qc.duty d' := ⟨d, hd⟩
  have hrun : ∀ l, Parts.run X qc.duty l = Parts.mapRun (c.c.duty) l := by
    intro l; unfold Parts.run; rw [dif_pos hex, hdu, hf _ _ _ hex.choose_spec hd]
  unfold Chain.step at hq ⊢
  dsimp only at hq ⊢
  simp only [hrun, Parts.mapRun, map_eq_pure_bind, bind_assoc_eq] at hq
  obtain ⟨⟨r, l⟩, e1, e2⟩ := okKeeps_bind_eq hq
  rw [ht, e1]
  simp only [bind_tc_ok, Std.uncurry_apply_pair] at e2 ⊢
  simp only [pure_bind] at e2
  have e2' := Result.ok_injective e2
  subst e2'
  refine ⟨_, _, _, rfl, ?_⟩
  cases hout : l.out with
  | some m => simp [mapStood]
  | none => cases r <;> simp [mapStood]

def StandIs : core.result.Result (link.line.Stand (Option (alloc.vec.Vec U8)) runs.Done) End →
    Stood (DoneQ batch.Ready) EndQ → Prop
  | .Ok (.Waiting m), .waiting m' => m.map (fun v => bytes v.val) = m'
  | .Ok (.Done o), .done o' => Parts.doneQ o = o'
  | .Err e, .ended e' => Parts.endQ e = e'
  | _, _ => False
def FitsV (m : Option Bytes) : Prop := ∀ b, m = some b → b.length ≤ Usize.max

theorem sentOf_spec {m : Option Bytes} (h : FitsV m) :
    host.Chain.sentOf m ⦃ v => v.map (fun v => bytes v.val) = m ⦄ := by
  cases m with
  | none => simp [host.Chain.sentOf, spec_ok]
  | some b =>
    have hb := h b rfl
    simp only [host.Chain.sentOf, vec, dif_pos hb, bind_tc_ok, spec_ok, Option.map_some]
    rw [Aeneas.Std.alloc.vec.Vec.from_val, bytes_unbytes]

theorem refruns_run_spec (X : Rust.Ext) (hf : DutyFun X) {c : host.Chain runs.Done}
    {qc : Chain (DutyQ batch.Ready Signing)} (hc : ChainLike X c qc) (h : Host) (g : Option (Option link.Reply))
    (hs : c.started = true → g.isSome) {y : Stood (DoneQ batch.Ready) EndQ × Chain (DutyQ batch.Ready Signing) × Host}
    (hq : Chain.step (Parts.run X) qc h (g.map link.line.got) = .ok y)
    (hfit : ∀ m, y.1 = .waiting m → FitsV m) :
    host.Chain.run c h g ⦃ z => StandIs z.1 y.1 ∧ z.2.1.c.tape = y.2.1.tape ∧ z.2.1.c.left = y.2.1.left ∧
      z.2.1.c.duty = c.c.duty ∧ z.2.1.started = true ∧ z.2.2 = y.2.2 ⦄ := by
  obtain ⟨s, c', h', e, e1, e2, e3, -, e5⟩ := refruns_chain_step X hf hc h _ hq
  have hdu : c'.duty = c.c.duty := by
    unfold Chain.step at e; dsimp only at e
    obtain ⟨⟨r, l⟩, -, e'⟩ := okKeeps_bind_eq e
    simp only [Std.uncurry_apply_pair] at e'
    have := Result.ok_injective e'
    cases hl : l.out <;> (try cases r) <;> simp [hl] at this <;> rw [← this.2.1]
  unfold host.Chain.run
  have hng : (c.started && g.isNone) = false := by
    cases hst : c.started
    · rfl
    · simp [hs hst]
  rw [hng, if_neg (by simp), e, bind_tc_ok]
  simp only [Std.uncurry_apply_pair]
  cases s with
  | waiting m =>
    simp only [mapStood] at e1
    refine spec_bind (sentOf_spec (hfit m e1)) fun v hv => (spec_ok _).2 ⟨?_, e2.symm, e3.symm, hdu, rfl, e5.symm⟩
    rw [e1]; exact hv
  | done o => exact (spec_ok _).2 ⟨by rw [e1]; rfl, e2.symm, e3.symm, hdu, rfl, e5.symm⟩
  | ended x => exact (spec_ok _).2 ⟨by rw [e1]; rfl, e2.symm, e3.symm, hdu, rfl, e5.symm⟩

theorem refruns_left_spec (c1 : host.Chain runs.Done) (hfit : ∀ m, c1.c.left = some m → FitsV m) :
    host.Chain.left c1 ⦃ z => z.1.map (fun o => o.map fun v => bytes v.val) = c1.c.left ∧
      z.2.c = { c1.c with left := none } ∧ z.2.started = c1.started ⦄ := by
  obtain ⟨⟨d, t, l⟩, st⟩ := c1
  unfold host.Chain.left
  cases l with
  | none => exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  | some m =>
    have hl : ({ c := { duty := d, tape := t, left := some m }, started := st } : host.Chain runs.Done).c.left
      = some m := rfl
    refine spec_bind (sentOf_spec (hfit m hl)) fun v hv => (spec_ok _).2 ⟨?_, rfl, rfl⟩
    simp [hv]
end RefRuns
end Refine.MoulinMajorityFull
