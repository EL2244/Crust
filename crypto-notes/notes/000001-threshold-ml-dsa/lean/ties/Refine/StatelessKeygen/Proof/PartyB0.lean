import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.SeedsMake3
/-! # The view on which a step of part B runs -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

/-- A step gave the result r and left x', as y says. -/
def Did (E : Setting) (y : Out Reply) (r : core.result.Result keygen.wire.Reply Abort) (x' : keygen.Party) : Prop :=
  Gives r y.1 (fun a b => toReply a = b ∧ GoodReply a) ∧ Holds E x' y.2
theorem Did.refuse {E : Setting} {x p} (h : Holds E x p) (a : Abort) : Did E (.error a, p) (.Err a) x := ⟨rfl, h⟩
theorem Holds.me {E : Setting} {x p} (h : Holds E x p) : x.me.val = p.disk.me := by rw [h.own.1, ← h.disk.1]; rfl
theorem Holds.me_lt {E : Setting} {x p} (h : Holds E x p) : x.me.val < 4 := h.own.1 ▸ h.disk.2.me
theorem Holds.disk_purpose {E : Setting} {x p} (h : Holds E x p) : bytes x.disk.purpose.val = E.π := by
  rw [← h.purpose.2.2.1, ← h.disk.1]; rfl
theorem views_eq (a b : Option (Std.Array U8 64#usize)) : core.option.Option.Insts.CoreCmpPartialEqOption.eq
    (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) a b =
    ok (decide (a.map (bytes ·.val) = b.map (bytes ·.val))) := by
  cases a <;> cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, array_eq, Array.eq_iff]
theorem words_clone (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) (by simp))
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem words_ne (a b : alloc.vec.Vec U32) (ha : Low a.val) (hb : Low b.val) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 a b = ok (decide (vals a.val ≠ vals b.val)) := by
  simp [vals_inj ha hb, vec_ext]

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
include law
theorem party_bound (h : Holds E x p) : ∃ b, keygen.disk.Disk.bound x.disk = ok b ∧
    b.map (bytes ·.val) = p.disk.commits.map (E.lambda ·.1) := by
  unfold keygen.disk.Disk.bound
  rw [← h.disk.1]
  cases e : x.disk.committed with
  | none => exact ⟨none, rfl, by simp [toDisk, e]⟩
  | some c =>
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (list_digest_spec law x.disk.purpose c.list h.disk_purpose
      (by simpa [toList] using (h.disk.2.commits c e).1.1))
    exact ⟨some a, by simp [ea], by simp [toDisk, e, ha]⟩
theorem party_mark (h : Holds E x p) : ∃ b, keygen.disk.Disk.mark x.disk = ok b ∧
    b.map (bytes ·.val) = p.disk.mark.map (E.lambda ·.1) := by
  unfold keygen.disk.Disk.mark
  rw [← h.disk.1]
  cases e : x.disk.marked with
  | none => exact ⟨none, rfl, by simp [toDisk, e]⟩
  | some c =>
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (list_digest_spec law x.disk.purpose c.list h.disk_purpose
      (by simpa [toList] using (h.disk.2.mark c e).1.1))
    exact ⟨some a, by simp [ea], by simp [toDisk, e, ha]⟩
/-- Either the party has a view on which it may step, or both calls and the specification refuse. -/
theorem run_cases (h : Holds E x p) :
    (∃ r v back, x.run = some r ∧ p.view = some v ∧ IsView E p r v ∧ (∀ f, E.onView p f = f v) ∧
      keygen.Party.run_ref x = ok (.Ok r) ∧ keygen.Party.run_mut x = ok (.Ok r, back) ∧
      ∀ r', back (.Ok r') = { x with run := some r' }) ∨
    ∃ back, (∀ f, E.onView p f = (.error .Order, p)) ∧ keygen.Party.run_ref x = ok (.Err .Order) ∧
      keygen.Party.run_mut x = ok (.Err .Order, back) ∧ back (.Err .Order) = x := by
  obtain ⟨b, eb, hb⟩ := party_bound law h
  have hv := h.view
  unfold keygen.Party.run_ref keygen.Party.run_mut
  simp only [eb, bind_tc_ok, core.option.Option.as_ref, core.option.Option.as_mut, views_eq]
  cases er : x.run with
  | none =>
    cases ev : p.view with
    | none => exact .inr ⟨_, fun f => by simp [Setting.onView, ev], rfl, rfl, by simp [← er]⟩
    | some v => simp [er, ev, Both] at hv
  | some r =>
    cases ev : p.view with
    | none => simp [er, ev, Both] at hv
    | some v =>
      rw [er, ev] at hv
      have hl := (show IsView E p r v from hv).names.1
      cases b with
      | none =>
        have c : p.disk.commits = none := by simpa using hb.symm
        exact .inl ⟨r, v, _, rfl, rfl, hv, fun f => by simp [Setting.onView, ev, Setting.Elsewhere, c], rfl, rfl, fun _ => rfl⟩
      | some a =>
        obtain ⟨m, em, c⟩ : ∃ m, p.disk.commits = some m ∧ E.lambda m.1 = bytes a.val := by simpa using hb.symm
        by_cases e : bytes a.val = bytes r.lambda.val
        · refine .inl ⟨r, v, fun y => { x with run := some (match y with | .Ok z => z | _ => r) }, rfl, rfl, hv,
            fun f => by simp [Setting.onView, ev, Setting.Elsewhere, em, c, ← hl, e], by simp [e], ?_, fun _ => rfl⟩
          show (if decide (some (bytes a.val) = some (bytes r.lambda.val)) = true then _ else _) = _
          rw [if_pos (by simp [e])]; rfl
        · refine .inr ⟨fun _ => { x with run := some r }, fun f => ?_, ?_, ?_, by simp [← er]⟩
          · rw [Setting.onView, ev]; exact if_pos ⟨m, em, by rw [c, ← hl]; exact e⟩
          · show (if decide (some (bytes a.val) = some (bytes r.lambda.val)) = true then _ else _) = _
            rw [if_neg (by simpa using e)]
          · show (if decide (some (bytes a.val) = some (bytes r.lambda.val)) = true then _ else _) = _
            rw [if_neg (by simpa using e)]

end Refine.StatelessKeygen
