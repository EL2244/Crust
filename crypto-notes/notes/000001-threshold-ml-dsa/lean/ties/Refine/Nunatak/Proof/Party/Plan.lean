import Refine.Nunatak.Proof.Party.Marks
import Refine.Nunatak.Proof.Party.Frame
/-! # What a valid plan meets -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem most_val : nunatak.engine.MOST.val = 64 := by simp [global_simps]
theorem valid_loop1 (v : alloc.vec.Vec Usize) (n : Usize) (used : alloc.vec.Vec Bool) (hu : used.val.length = n.val) :
    nunatak.engine.Plan.valid_loop1 ⟨0#usize, v.len⟩ v n used true ⦃ w all => w.val.length = n.val ∧
      (all = true → ∀ a ∈ v.val, a.val < n.val) ⦄ := by
  unfold nunatak.engine.Plan.valid_loop1
  refine index_loop (fun y : Span × alloc.vec.Vec Bool × Bool => nunatak.engine.Plan.valid_loop1.body v n y.1 y.2.1 y.2.2)
    (fun i y => y.1.val.length = n.val ∧ (y.2 = true → ∀ a ∈ v.val.take i, a.val < n.val)) _ _ _ _ (by simp)
    ⟨hu, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w, all⟩ hi en ⟨p1, p2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok] at p1 p2 ⊢
    step as ⟨a, ha⟩
    by_cases c : a.val < n.val
    · rw [if_pos (by scalar_tac)]
      step as ⟨a', ha'⟩
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simp [hb, p1], fun g b hb' => ?_⟩
      rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at hb'
      rcases hb' with q | rfl
      · exact p2 g b q
      · rwa [← ha]
    · rw [if_neg (by scalar_tac)]
      exact (WP.spec_ok _).2 ⟨_, rfl, p1, by simp⟩
  · rintro it it' ⟨w, all⟩ en h
    simp only [nunatak.engine.Plan.valid_loop1.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem valid_loop2 (n : Usize) (used : alloc.vec.Vec Bool) (all : Bool) (hu : used.val.length = n.val) :
    nunatak.engine.Plan.valid_loop2 ⟨0#usize, n⟩ used all ⦃ r => r = true → all = true ⦄ := by
  unfold nunatak.engine.Plan.valid_loop2
  refine WP.spec_mono (all_loop _ (fun j => used.val[j]! = true) _ _ all (by simp) ?_ ?_) fun r hr g => (hr.1 g).1
  · intro i it it' y _ hi en
    simp only [nunatak.engine.Plan.valid_loop2.body, en, bind_tc_ok]
    step as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [getElem!_pos used.val _ (by omega), ← hb]; simp⟩
  · intro it it' y en
    simp [nunatak.engine.Plan.valid_loop2.body, en]
theorem valid_inner (v : alloc.vec.Vec nunatak.engine.OldNonce) (o : Usize) (ho : o.val < v.val.length) (b : Bool) :
    nunatak.engine.Plan.valid_loop0_loop0 ⟨0#usize, o⟩ v b o ⦃ r => r = true → b = true ⦄ := by
  unfold nunatak.engine.Plan.valid_loop0_loop0
  refine index_loop (fun y : Span × Bool => nunatak.engine.Plan.valid_loop0_loop0.body v o y.1 y.2)
    (fun _ c => c = true → b = true) _ _ _ _ (by simp) id ?_ ?_
  · intro i it it' c hi en p
    have hi : i.val < v.val.length := by have : i.val < o.val := by simpa using hi
                                         omega
    simp only [nunatak.engine.Plan.valid_loop0_loop0.body, en, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · step as ⟨x', hx'⟩
      step as ⟨y', hy'⟩
      step with equal_spec as ⟨e, he⟩
      exact ⟨_, rfl, fun g => p (Bool.and_eq_true_iff.1 g).1⟩
    · simp only [bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, fun g => p (Bool.and_eq_true_iff.1 g).1⟩
  · intro it it' c en h
    simp only [nunatak.engine.Plan.valid_loop0_loop0.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem valid_loop0 (v : alloc.vec.Vec nunatak.engine.OldNonce) :
    nunatak.engine.Plan.valid_loop0 ⟨0#usize, v.len⟩ v true ⦃ r => r = true → ∀ o ∈ v.val, o.number.val < 64 ⦄ := by
  have := most_val
  unfold nunatak.engine.Plan.valid_loop0
  refine index_loop (fun y : Span × Bool => nunatak.engine.Plan.valid_loop0.body v y.1 y.2)
    (fun i b => b = true → ∀ o ∈ v.val.take i, o.number.val < 64) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b hi en p
    have hi : i.val < v.val.length := by simpa using hi
    simp only [nunatak.engine.Plan.valid_loop0.body, en, bind_tc_ok, Std.lift]
    step as ⟨o, ho⟩
    step with valid_inner v i hi as ⟨e, he⟩
    refine ⟨_, rfl, fun g o' ho' => ?_⟩
    replace g := he g
    rw [Bool.and_eq_true, decide_eq_true_iff] at g
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton] at ho'
    rcases ho' with q | rfl
    · exact p g.1 o' q
    · have := cast_u32 o.number; have := g.2; rw [← ho]; scalar_tac
  · intro it it' b en h
    simp only [nunatak.engine.Plan.valid_loop0.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem plan_valid {plan : nunatak.engine.Plan} (h : nunatak.engine.Plan.valid plan = ok true) :
    Valid plan.roles ∧ plan.fresh.val ≤ 64 ∧ plan.old.val.length ≤ 64 ∧ plan.attempts.val.length ≤ 64 ∧
      ∀ a ∈ plan.attempts.val, a.val < plan.fresh.val + plan.old.val.length := by
  have key : nunatak.engine.Plan.valid plan ⦃ r => r = true → Valid plan.roles ∧ plan.fresh.val ≤ 64 ∧
      plan.old.val.length ≤ 64 ∧ plan.attempts.val.length ≤ 64 ∧
      ∀ a ∈ plan.attempts.val, a.val < plan.fresh.val + plan.old.val.length ⦄ := by
    unfold nunatak.engine.Plan.valid
    have := most_val
    have := usize_room
    step as ⟨b, hb⟩
    cases b
    · simp
    simp only [if_true]
    by_cases c1 : plan.fresh > nunatak.engine.MOST
    · simp [c1]
    by_cases c2 : plan.old.len > nunatak.engine.MOST
    · simp [c1, c2]
    rw [if_neg c1, if_neg c2]
    step as ⟨e, he⟩
    cases e
    swap
    · simp
    simp only [Bool.false_eq_true, if_false]
    by_cases c3 : plan.attempts.len > nunatak.engine.MOST
    · simp [c3]
    rw [if_neg c3]
    step as ⟨n, hn⟩
    step with valid_loop0 plan.old as ⟨o, ho⟩
    cases o
    · simp
    simp only [if_true]
    step as ⟨used, hu⟩
    step with valid_loop1 plan.attempts n used (by simp [hu]) as ⟨w, all, q1, q2⟩
    refine WP.spec_mono (valid_loop2 n w all q1) fun r hr g =>
      ⟨hb.1 rfl, by scalar_tac, by scalar_tac, by scalar_tac, fun a ha => ?_⟩
    have := q2 (hr g) a ha
    scalar_tac
  rw [h] at key
  exact (WP.spec_ok _).1 key rfl

end Refine.Nunatak
