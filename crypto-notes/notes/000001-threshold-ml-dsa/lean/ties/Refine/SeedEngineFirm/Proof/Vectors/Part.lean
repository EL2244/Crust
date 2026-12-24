import Refine.SeedEngineFirm.Proof.Vectors.PartWide
import Refine.SeedEngineFirm.Proof.Vectors.Scales
import Refine.SeedEngine.Proof.Bundle.Form
import Refine.SeedEngine.Proof.Terms.Values
/-! # The form of a place less its mask -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
variable {P : Plan} {s : store.Store} {x : Mem} {t : Step}

/-- The points of a form modulo q or p, with its dot. -/
theorem points_on (W : Words64) (hs : Stands P s x) (h : Terms.Rules P t) {f} (hf : t.form = some f) (hr : t.ring = .Residue ∨ t.ring = .Short)
    (there : ∀ a ∈ formWires f ++ dotWires t, (x.points a).There) : terms.points_of s t ⦃ r =>
      IsVec (deg P) (deg P) t.ring t.count.val r (pointsAt x.points t f) ∧ (pointsAt x.points t f).There ⦄ := by
  rcases hr with c | c
  · have hd := h.no_dot (by simp [c]) (by simp [c])
    unfold terms.points_of
    simp only [hf, hd, Terms.pointsAt_none hd]
    exact spec_bind (Terms.evaluate_spec hs _ (.inl c) (h.form f hf) fun a ha => there a (List.mem_append_left _ ha)) fun r h => (spec_ok _).2 h
  · refine spec_mono (Dots.points_short W c (Terms.lanesShort.heldOn h hs c hf there (Terms.short_held hs))) ?_
    rintro _ ⟨v, rfl, r, e⟩
    rw [Terms.lanesShort.pointsOn h hs c hf there, c]
    exact ⟨⟨rfl, by simpa [placeLanes] using congrArg List.length e, r, e⟩, nofun⟩
theorem less_one {R : Type} [CommRing R] (l : List R) : l.map ((0 - 1) * ·) = l.map (- ·) := List.map_congr_left fun _ _ => by ring

theorem residue_part_spec (W : Words64) (hs : Stands P s x) (h : Terms.Rules P t) (hr : t.ring = .Residue ∨ t.ring = .Short)
    (send : Sendable x.points t .none) :
    bundle.firm.residue_part s t ⦃ r => IsVec (deg P) (deg P) t.ring t.count.val r (masked x.points t .none) ∧ (masked x.points t .none).There ⦄ := by
  obtain ⟨t1, t2⟩ := send
  cases hf : t.form with
  | none => rw [hf] at t2; exact (t2 rfl).elim
  | some f =>
    rw [hf] at t2
    unfold bundle.firm.residue_part
    rw [ringEq_eq, bind_tc_ok]
    refine spec_bind (points_on W hs h hf hr fun a ha => t2 a ((List.mem_append.1 ha).elim
      (fun c => List.mem_append_left _ (List.mem_append_left _ c)) (List.mem_append_right _))) fun out ⟨o1, o2⟩ => ?_
    simp only [masked, hf, Option.elim_some]
    cases hm : t.mask with
    | none => exact (spec_ok _).2 ⟨o1, o2⟩
    | some a =>
      have w := h.mask a hm
      refine spec_bind (point_is hs a w.1) fun d hd => spec_bind (residues_spec d) fun y ey => ?_
      rw [w.2.1, w.2.2] at hd
      simp only [Option.elim_some, Vec.sub]
      rcases hr with c | c <;> rw [c] at o1 hd ⊢
      · obtain ⟨u, rfl, eu, lu, ru⟩ := o1.residue o2
        obtain ⟨v, rfl, ev, lv, rv⟩ := hd.residue (t1 a hm)
        have ey : y.val = v.val := ey
        simp only [bundle.Field.sub, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
        refine spec_bind (subQ_spec _ _ (Residue.isQ_of_val (n := 0) rfl (by decide)) Residue.isQ_one) fun i hi => ?_
        simp only [bundle.firm.add_residues, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        refine spec_bind (field_scaled_spec u.slice y i hi ru (ey ▸ rv) (by rw [ey, lv]; exact lu.ge)) fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ?_
        rw [eu, ev, ey, Nat.cast_zero] at *
        exact ⟨⟨rfl, r1.trans lu, r2, (zip_scaled r1 (lv.trans lu.symm) r3).trans (congrArg _ (less_one _))⟩, nofun⟩
      · obtain ⟨u, rfl, eu, lu, ru⟩ := o1.ten o2
        obtain ⟨v, rfl, ev, lv, rv⟩ := hd.ten (t1 a hm)
        have ey : y.val = v.val := ey
        simp only [bundle.Field.sub, decide_true, if_true]
        refine spec_bind (fp.sub_spec _ _ (isS_of_val (n := 0) rfl (by decide)) isS_one) fun i hi => ?_
        simp only [bundle.firm.add_residues, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
        refine spec_bind (field_scaledS_spec u.slice y i hi ru (ey ▸ rv) (by rw [ey, lv]; exact lu.ge)) fun r ⟨r1, r2, r3⟩ => (spec_ok _).2 ?_
        rw [eu, ev, ey, Nat.cast_zero] at *
        exact ⟨⟨rfl, r1.trans lu, r2, (zip_scaled r1 (lv.trans lu.symm) r3).trans (congrArg _ (less_one _))⟩, nofun⟩

theorem part_spec (W : Words64) (ht : Valid P.terms) (hs : Stands P s x) (h : Terms.Rules P t)
    (hr : LaneRing t.ring ∨ ∃ n, t.ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41 ∧ t.mask = none ∧ Kept x t) (send : Sendable x.points t .none) :
    bundle.firm.part P s t ⦃ r => IsPoints (deg P) t.ring t.count.val r (narrowed t.ring (masked x.points t .none)) ⦄ := by
  unfold bundle.firm.part
  rcases hr with (c | c | c) | ⟨n, c, h1, h2, hm, kept⟩
  · have hf : t.form.isSome := by
      have := send.2
      cases e : t.form
      · rw [e] at this; exact (this rfl).elim
      · rfl
    simp only [c]
    refine spec_bind (small_spec _ ht) fun e he => spec_bind (form_on W e h hs he c hf send) fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
    show IsVec _ _ _ _ _ (masked ..) ∧ (masked ..).There
    rw [r2.1]
    exact ⟨⟨rfl, r1⟩, nofun⟩
  · have := residue_part_spec W hs h (.inl c) send
    simp only [c] at this ⊢
    exact this
  · have := residue_part_spec W hs h (.inr c) send
    simp only [c] at this ⊢
    exact this
  · simp only [c]
    exact spec_bind (small_spec _ ht) fun e he => spec_bind (wide_part_spec W e he hs h n c h1 h2 hm send kept) fun r hr => (spec_ok _).2 hr

/-- The rules of part_spec on a place of a firm plan. -/
theorem carried_ring (h : Carried P) {p : ℕ} (hp : p < P.steps.val.length) (hr : LaneRing (step P p).ring ∨ ∃ n, (step P p).ring = .Z n)
    (read : Readable x (step P p)) : LaneRing (step P p).ring ∨
      ∃ n, (step P p).ring = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41 ∧ (step P p).mask = none ∧ Kept x (step P p) :=
  hr.imp_right fun ⟨n, c⟩ =>
    have b := RingOk.bits (.inl (c ▸ (h.framed.sized hp).ring))
    ⟨n, c, b.1, b.2, h.wide _ (step_eq hp ▸ List.getElem_mem hp) n c, read.2.2⟩
theorem _root_.Refine.SeedEngineFirm.parts : Parts := fun W _ _ _ h hs _ hp _ hr read =>
  part_spec W h.framed.terms hs (Terms.rules h.framed hp) (carried_ring h hp hr read) read.1

end Refine.SeedEngineFirm.Proof.Vectors
