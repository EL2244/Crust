import Refine.LargeEngine.Proof.Run.Kit
/-! The words of a part of the drafts, and the name of a list. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)

theorem forall₂_getD {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {i : ℕ} (hi : i < a.length) (d : β) :
    R a[i] (b.getD i d) := by
  have l := h.length_eq
  rw [List.getD_eq_getElem _ _ (l ▸ hi)]
  exact (List.forall₂_iff_get.1 h).2 i hi (l ▸ hi)
theorem lt_of_getD {α : Type} {l : List α} {i : ℕ} {d : α} (h : l.getD i d ≠ d) : i < l.length := by
  by_contra c
  exact h (List.getD_eq_default _ _ (by omega))
theorem Sized.grid {v : Vector} {ρ : Ring} {planes n : ℕ} (h : Sized v ρ planes n) :
    v = some (ρ, v.grid) ∧ v.grid.planes = planes ∧ v.grid.count = n := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨rfl, h⟩
@[simp] theorem wordsIn_count (D : List (List Vector)) (w : Words) (part count : ℕ) : (wordsIn D w part count).count = count := rfl
theorem Sized.wordsIn_planes {D : List (List Vector)} {w : Words} {part planes n : ℕ} {ρ : Ring}
    (h : Sized ((D.getD w.pool.val []).getD part none) ρ planes n) (count : ℕ) : (wordsIn D w part count).planes = planes := h.grid.2.1

theorem draft_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ] (r : run.Run)
    (D : List (List Vector)) (w : Words) (part count : Usize) (planes n : ℕ) (h : List.Forall₂ (fun a b => AreData a.val b) r.drafts.val D)
    (hs : Sized ((D.getD w.pool.val []).getD part.val none) ρ planes n) (hc : w.at.val + count.val ≤ n) :
    run.Run.draft H r w part count ⦃ x => Holds ρ x (wordsIn D w part.val count.val) ⦄ := by
  obtain ⟨e, -, c⟩ := hs.grid
  have h2 : part.val < (D.getD w.pool.val []).length := lt_of_getD (d := none) (by rw [e]; simp)
  have h1 : w.pool.val < r.drafts.val.length := h.length_eq ▸ lt_of_getD (d := []) (List.ne_nil_of_length_pos (by omega))
  have a := forall₂_getD h h1 []
  have h3 : part.val < r.drafts.val[w.pool.val].val.length := a.length_eq ▸ h2
  have b := forall₂_getD a h3 none
  rw [e] at b
  unfold run.Run.draft
  rw [Build.idx _ _ h1, bind_tc_ok, Build.idx _ _ h3, bind_tc_ok]
  step with Calls.seen_spec H _ _ b as ⟨p, hp, _⟩
  exact Calls.Planes.part_spec H.BaseInst p _ hp w.at count (c ▸ hc)

/-- Part number part of the words of a code stands in the drafts. -/
theorem Party.Ready.part {s : Party} (h : s.Ready) (hp : ¬ s.Passed) {w : Words} {code : Code} {count : ℕ} (hl : Lies s.plan w code count)
    {part : ℕ} {ρ : Ring} (e : ((partsOf code).map (·.1))[part]? = some ρ) :
    Sized ((s.drafts.getD w.pool.val []).getD part none) ρ (coords ρ) (poolAt s.plan w.pool.val).2.val := by
  have a := ((h.drafts hp).2.1 _ hl.1).flip
  rw [hl.2.1] at a
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
  rw [List.getElem_map]
  exact forall₂_getD a (by simpa using hi) none

theorem stageEq (a b : Stage) : places.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  unfold places.Stage.Insts.CoreCmpPartialEqStage.eq
  cases a <;> cases b <;> simp [read_discriminant, places.Stage.read_discriminant, Std.lift, core.cmp.impls.PartialEqUsize.eq]

theorem list_name_spec [Fact Words64] (r : run.Run) (s : Party) (σ : Stage) (h : bytes r.view.val = s.view) :
    run.Run.list_name r σ ⦃ d => bytes d.val = s.listNamed σ ⦄ := by
  obtain ⟨i, e, -⟩ := spec_imp_exists Calls.rule.LAST_SUM_spec
  simp only [run.Run.list_name, stageEq, e, run.Run.off, rule.off, bind_tc_ok, Bool.false_eq_true, if_false, ite_self, Std.lift]
  refine spec_mono (Calls.macs.list_name_spec _ _) fun d hd => ?_
  rw [hd, h, Party.listNamed]
  by_cases c : σ = .Last <;> simp [c]

end Refine.LargeEngine
