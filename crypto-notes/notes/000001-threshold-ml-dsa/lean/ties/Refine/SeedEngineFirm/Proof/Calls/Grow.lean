import Refine.SeedEngineFirm.Proof.Calls.Tells
import Refine.SeedEngine.Proof.After.Start
/-! # Firm parties: a run takes a longer plan -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Proof.After (deg_grow node_grow line_grow cell_prefix grown_spec masks_keeps drawsMasks extending_holds)
open seed_engine.program.firm (Test)
variable {r : run.Run} {x : Member} {P P' : Plan} {d : ℕ}

theorem unit_at (F : FirmOk P) {a : ℕ} (h : a < P.regions.val.length) : (region P a).unit = .Word ∨ (region P a).unit = .String ∨
    (region P a).unit = .Short ∨ ∃ b, (region P a).unit = .Number b := F.draw.2 _ (region_eq h ▸ List.getElem_mem h)
theorem _root_.Refine.SeedEngineFirm.FirmOk.growing (F : FirmOk P) : Growing P := by
  have l := F.lengths
  refine ⟨F.terms, F.kind.2.2.2.1, ⟨l.1, l.2.2.2.2.2.1⟩, fun n hn => ?_, fun w hw a b e => ?_⟩
  · cases c : P.run
    · exact ((F.batch c).ready.1 n hn).trans l.2.2.2.2.2.1
    · exact ((F.online c).wires n hn).1
  · have := (F.nodes w hw).2.2.2.2
    rw [e] at this
    have u := unit_at F this.1
    rcases this.2.2.2.2.2 with c | c | c <;> simp [c.1] at u
theorem not_small (F : FirmOk P) {w : ℕ} (hw : w < P.nodes.val.length) : ¬ FromSmall P w := fun ⟨a, i, e, u⟩ => by
  have := (F.nodes w hw).2.2.2.2
  rw [e] at this
  simpa [u] using unit_at F this.1
theorem masks_drawn (W : Words64) {X : Ext} {aes k} (A : Aes X aes) (L : Aligns X) (E : Either k) (F : FirmOk P) (c : P.run = true) :
    DrawsMasks X aes k P := drawsMasks W A L E.keyed F.draw.1 fun G hG u => by simpa [u] using ((F.online c).regions G hG).2

section Carry
variable (E : Extends P' P d)
include E
theorem bits_grow : firmBits P' = firmBits P ∨ firmBits P = 0 := by
  have k := E.kinds.1.kind
  have f := E.kinds.1.fixed
  unfold firmBits
  cases a : P'.firm <;> cases b : P.firm <;> simp [a, b] at k f ⊢
  exact f.2.1.imp_left (congrArg _)
theorem heldBits_grow (F : FirmOk P) (F' : FirmOk P') {w : ℕ} (hw : w < P.nodes.val.length) : heldBits P' w = heldBits P w := by
  simp only [heldBits, node_grow E hw, not_small F hw, not_small F' (hw.trans_le E.earlier.1.length_le), if_false, held, F.bits, F'.bits,
    E.runs.2.2.2.1]
  rcases bits_grow E with c | c
  · rw [c]
  · have := F.rings.2 _ (node_eq hw ▸ List.getElem_mem hw)
    split <;> rename_i e <;> first | rfl | skip
    rw [e, c] at this
    rcases this with (q | q | q | q) | (q | q) | ⟨n, h1, ⟨-, q⟩ | ⟨q, -⟩⟩ <;> first | omega | cases q
theorem tally_grow {c : ℕ} (h : c < (tallies P).length) : c < (tallies P').length ∧ (tallies P')[c]!.tests = (tallies P)[c]!.tests := by
  have pre : (tallies P).map (fun c => { c with rule := 0#u64 }) <+: (tallies P').map fun c => { c with rule := 0#u64 } := E.kinds.1.tallies.1
  have le : (tallies P).length ≤ (tallies P').length := by simpa using pre.length_le
  have := cell_prefix pre (i := c) (by simpa using h)
  rw [getElem!_pos _ c (by simp; omega), getElem!_pos _ c (by simpa using h), List.getElem_map, List.getElem_map] at this
  rw [getElem!_pos (tallies P) c h, getElem!_pos (tallies P') c (by omega)]
  exact ⟨by omega, congrArg (·.tests) this⟩
theorem sides_grow {R T : Type} [CommRing R] {C : Field R T} {t : Test} {l u σ} (ht : ∀ i ∈ Slots.order t, i < P.lines.val.length)
    (h : Slots.Sides C P t l u σ) : Slots.Sides C P' t l u σ := by
  have has {w g} (a : Slots.HasGroup C P t w g) : Slots.HasGroup C P' t w g := by
    obtain ⟨⟨i, hi, p, hp, e⟩, lt, a⟩ := a
    obtain ⟨u, hu⟩ := line_grow E (ht i (List.mem_append_left _ hi))
    exact ⟨⟨i, hi, p, by rw [hu]; exact hp, e⟩, lt.trans_le E.earlier.1.length_le, by rw [node_grow E lt]; exact a⟩
  refine ⟨E.runs.2.2.1 ▸ h.1, h.2.1.imp fun c p s => ?_, h.2.2⟩
  obtain ⟨g1, g2, g3, g4⟩ := s.grouped
  refine ⟨s.fine, s.lengths, ⟨g1, g2, g3, fun e he => ?_⟩, s.first, s.main⟩
  obtain ⟨a, b, c, w⟩ := g4 e he
  exact ⟨has a, has b, by rw [node_grow E a.2.1, node_grow E b.2.1]; exact c, w⟩
theorem work_grow (F : FirmOk P) {a w} (h : IsWork P a w) : IsWork P' a w := by
  obtain ⟨h1, h2, hc, hi, H⟩ := h
  obtain ⟨lt, e⟩ := tally_grow E hc
  have ht : ∀ i ∈ Slots.order (testAt P w.check w.ring), i < P.lines.val.length := fun i hi' => (F.size.2.2.2.checks _ hc).2 i <|
    List.mem_flatMap.2 ⟨_, by
      have hi : w.ring < (tallies P)[w.check]!.tests.val.length := by simpa [ringsOf] using hi
      rw [testAt, getElem!_pos (tallies P)[w.check]!.tests.val _ hi]; exact List.getElem_mem hi, hi'⟩
  refine ⟨h1, h2, lt, by rw [ringsOf, e]; exact hi, ?_⟩
  rw [show testAt P' w.check w.ring = testAt P w.check w.ring by rw [testAt, e]; rfl]
  generalize a.2.2 = u, w.claims = σ at H
  rcases σ with a | a | a | ⟨n, a⟩ <;> cases u <;> simp only [Spread.Held, deg_grow E] at H ⊢ <;> exact ⟨H.1, sides_grow E ht H.2⟩
end Carry

/-- What a stop keeps stays after a stop of the engine's part. -/
theorem Remains.stopped (R : Remains r x) : Remains r { x with toOnline := x.toOnline.stop } :=
  ⟨R.fixed, R.view, R.publics, R.waiting, R.tables, R.panels, R.bounds, R.unused, R.names, R.seals, R.firm, R.logs, R.joining⟩

theorem growsFirm : GrowsFirm := fun W X aes A L k P r x K F' F R => by
  obtain ⟨⟨s, e, T⟩, dead⟩ := R.firm
  unfold run.after.Run.grow Member.grow
  rw [if_pos (by simp [e])]
  simp only [phase_eq R, phaseNe_eq, stageEq_eq, bind_tc_ok]
  split <;> rename_i c0
  · rw [if_neg (by simpa using c0)]; exact (spec_ok _).2 ⟨rfl, R⟩
  have c0 : x.now = .Working := by simpa using c0
  rw [if_pos c0]
  let a : Online.Move Unit := if x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done then
    (x.toOnline.room P).masks aes k x.plan.regions.val.length else (.error .Order, x.toOnline)
  refine spec_bind (Pₘ := fun y : run.Run × core.result.Result Unit Abort => Matches Done y.2 a.1 ∧ Acts y.1 { x with toOnline := a.2 }) ?_ ?_
  swap
  · rintro ⟨r', o⟩ ⟨m, R'⟩
    refine ends_spec (a := ((Online.ends a).1, { x with toOnline := (Online.ends a).2 })) ?_
    generalize a = b at *
    obtain ⟨b1, b2⟩ := b
    cases o <;> cases b1 <;> simp only [Matches] at m
    exacts [⟨trivial, R'⟩, ⟨m, R'.remains.stopped⟩]
  have no (c : ¬ (x.stage = .Ready ∧ x.On k ∧ Extends P x.plan x.done)) : (ok (r, .Err .Order) : Result (run.Run × core.result.Result Unit Abort)) ⦃ y =>
      Matches Done y.2 a.1 ∧ Acts y.1 { x with toOnline := a.2 } ⦄ := (spec_ok _).2 (by simp only [a, if_neg c]; exact ⟨rfl, R⟩)
  split <;> rename_i c1
  swap
  · exact no fun d => c1 (by simp [R.view.2.1, d.1])
  have c1 : x.stage = .Ready := by simpa [R.view.2.1] using c1
  refine spec_bind (fits_spec W R.remains k) fun b hb => ?_
  split <;> rename_i c2
  swap
  · exact no fun d => c2 (hb.2 d.2.1)
  refine spec_bind (extending_holds _ _ _) fun b2 hb2 => ?_
  rw [R.fixed.1, R.view.2.2.1] at hb2
  split <;> rename_i c3
  swap
  · exact no fun d => c3 (hb2.2 d.2.2)
  have E := hb2.1 c3
  refine spec_bind (grown_spec W F'.growing (masks_drawn W A L K F' E.runs.1) r x.toOnline E (hb.1 c2).2.2.1 R.fixed.1 R.view.2.2.1 R.bounds.2.1
    R.store (fun w hw _ _ _ => heldBits_grow E F F' hw) R.waiting.1 R.waiting.2.2.1 R.waiting.2.2.2 (R.tables.1 E.runs.2.1) R.tables.2 R.names)
    fun ⟨o, r'⟩ ⟨m, e', s1, s2, s3⟩ => (spec_ok _).2 ?_
  simp only [a, if_pos (⟨c1, hb.1 c2, E⟩ : _ ∧ _ ∧ _)]
  refine ⟨m, ?_⟩
  rw [masks_keeps, e']
  obtain ⟨f1, f2, f3, f4, f5⟩ := R.fixed
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := R.unused
  have run := E.runs.2.1
  have nl : x.link = none := Option.eq_none_iff_forall_not_mem.2 fun y hy => by simpa [(F.online run).unlinked.1] using (R.link.2 y hy).1
  have rl := R.link.1
  rw [nl] at rl
  refine ⟨⟨rfl, f2, f3, f4, (deg_grow E).symm ▸ f5⟩, R.view, s1, ⟨?_, fun y hy => ?_⟩, s2, ⟨fun _ => s3.1, s3.2⟩,
    ⟨R.panels.1, E.runs.2.2.1.symm ▸ R.panels.2⟩, ⟨?_, R.bounds.2.1.trans E.runs.2.2.2.2, fun q => ?_⟩, ⟨u1, u2, u3, u4, u5, u6, u7.imp_right fun z => ?_⟩,
    R.names, R.seals, ⟨⟨s, e, T.fixed, T.logs, T.tally, T.works.imp fun _ _ => work_grow E F⟩, dead⟩, fun c hc => ?_, R.logs, fun q => ?_⟩
  · show Option.Rel _ r.link x.link
    rw [nl]; generalize r.link = l at rl; cases rl; exact .none
  · cases nl.symm.trans (show x.link = some y from hy)
  · show x.me ∈ listed (preparers P)
    rw [preparers, E.runs.2.2.2.1]; exact R.bounds.1
  · cases c1.symm.trans (show x.stage = .Sent from q)
  · show 0 < firmBits P ∧ ArePowersL (deg P) (firmBits P) r.z.val
    rw [deg_grow E, (bits_grow E).resolve_right z.1.ne']; exact z
  · cases run.symm.trans (R.crew c hc).2
  · cases run.symm.trans (R.joining q).1

end Refine.SeedEngineFirm.Proof
