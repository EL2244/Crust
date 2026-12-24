import Refine.Ogive.Proof.Desk.Pools
/-! # Attempts that return to the coordinator's stock -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator}

/-- The lookup of the pool of an attempt passes exactly if this pool has not ended. -/
theorem kept_spec (h : IsDesk y c) {o a} (g : IsOpened o a) : coordinator.Coordinator.pool y o.pool ⦃ r =>
    ((∃ n, r = .Ok n) ∧ c.Keeps a) ∨ ((∃ e, r = .Err e) ∧ ¬ c.Keeps a) ⦄ := by
  refine spec_mono (desk_pool_spec h _) fun r hr => ?_
  rw [g.names.1] at hr
  rcases hr.cases with ⟨i, m, rfl, em, -⟩ | ⟨w, rfl, ew⟩
  · have := Coordinator.pool_ok em
    exact .inl ⟨⟨_, rfl⟩, c.pools[m]!, by rw [getElem!_pos c.pools m this.1]; exact List.getElem_mem _, this.2⟩
  · refine .inr ⟨⟨_, rfl⟩, fun ⟨z, hz, e⟩ => ?_⟩
    unfold Coordinator.pool at ew
    cases f : c.pools.findIdx? (nameOf ·.seen.pid = a.pool) with
    | some _ => rw [f] at ew; cases ew
    | none => simpa [e] using List.findIdx?_eq_none_iff.1 f z hz
theorem keeps_spec (h : IsDesk y c) (v : Slice coordinator.Opened) {l : List Opened} (hl : List.Forall₂ IsOpened v.val l) :
    coordinator.Coordinator.keeps y v ⦃ r => r = true ↔ ∀ a ∈ l, c.Keeps a ⦄ := by
  have len := hl.length_eq
  unfold coordinator.Coordinator.keeps coordinator.Coordinator.keeps_loop
  refine spec_mono (all_loop _ (fun j => c.Keeps l[j]!) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' z _ hi e
    have hi : i.val < v.val.length := by simpa using hi
    simp only [coordinator.Coordinator.keeps_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have g : IsOpened o l[i.val]! := rel_get hl (by rw [ho, List.getElem?_eq_getElem hi])
    refine spec_bind (kept_spec h g) ?_
    rintro _ (⟨⟨n, rfl⟩, k⟩ | ⟨⟨w, rfl⟩, k⟩) <;> simp only [core.result.Result.is_ok, bind_tc_ok] <;>
      exact (spec_ok _).2 ⟨_, rfl, by generalize l[i.val]! = a at k; simp [k]⟩
  · intro it it' z e
    simp [coordinator.Coordinator.keeps_loop.body, e]
  · rw [hr]
    refine ⟨fun k a ha => ?_, fun k => ⟨rfl, fun j _ hj => k _ ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have := k.2 j (by simp) (by simpa [len] using hj)
      rwa [getElem!_pos l j hj] at this
    · rw [getElem!_pos l j (by simpa [len] using hj)]
      exact List.getElem_mem _
theorem put_back_loop_spec (h : IsDesk y c) (v : alloc.vec.Vec coordinator.Opened) {l : List Opened} (hl : List.Forall₂ IsOpened v.val l) :
    coordinator.Coordinator.put_back_loop y v v.len ⦃ r => List.Forall₂ IsOpened r.val (l.filter c.Keeps) ⦄ := by
  unfold coordinator.Coordinator.put_back_loop
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ l.length ∧
    List.Forall₂ IsOpened s.1.val (l.take s.2.val ++ (l.drop s.2.val).filter c.Keeps)) _ _ _ ?_
    ⟨by simp [hl.length_eq], by simpa [hl.length_eq] using hl⟩
  rintro ⟨w, a⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  show coordinator.Coordinator.put_back_loop.body y w a ⦃ _ ⦄
  unfold coordinator.Coordinator.put_back_loop.body
  split
  · rename_i pos
    step as ⟨b, hb⟩
    have lb : b.val < l.length := by scalar_tac
    have ea : a.val = b.val + 1 := by scalar_tac
    have lw : b.val < w.val.length := by rw [h2.length_eq]; simp; omega
    refine spec_bind (vec_at _ _ lw) fun o ho => ?_
    have g := rel_get h2 ho
    rw [ea, List.take_add_one, List.getElem?_eq_getElem lb] at h2
    have eo : (l.take a.val ++ (l.drop a.val).filter c.Keeps)[b.val]! = l[b.val] := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    rw [eo] at g
    refine spec_bind (kept_spec h g) ?_
    rintro _ (⟨⟨n, rfl⟩, k⟩ | ⟨⟨e, rfl⟩, k⟩) <;> simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
    · refine (spec_ok _).2 ⟨lb.le, ?_, show b.val < a.val by omega⟩
      dsimp only
      rw [List.drop_eq_getElem_cons lb, List.filter_cons_of_pos (by simpa using k)]
      simpa only [Option.toList_some, List.append_assoc, List.singleton_append] using h2
    · refine spec_bind (remove_at _ _ lw) ?_
      rintro ⟨o', w'⟩ ⟨-, hw⟩
      refine (spec_ok _).2 ⟨lb.le, ?_, show b.val < a.val by omega⟩
      dsimp only at hw ⊢
      have := rel_erase h2 b.val
      rw [hw, List.drop_eq_getElem_cons lb, List.filter_cons_of_neg (by simpa using k)]
      convert this using 1
      rw [List.append_assoc, List.eraseIdx_append_of_length_le (by simp)]
      simp [lb.le]
  · rename_i z
    have : a.val = 0 := by scalar_tac
    exact (spec_ok _).2 (by simpa [this] using h2)
theorem put_back_spec (h : IsDesk y c) (v : alloc.vec.Vec coordinator.Opened) {l : List Opened} (hl : List.Forall₂ IsOpened v.val l)
    (room : l.length + c.free.length ≤ Usize.max) :
    coordinator.Coordinator.put_back y v ⦃ y' => IsDesk y' { c with free := l.filter c.Keeps ++ c.free } ⦄ := by
  unfold coordinator.Coordinator.put_back
  refine spec_bind (put_back_loop_spec h v hl) fun w hw => ?_
  have := List.length_filter_le (fun a => decide (c.Keeps a)) l
  refine spec_bind (append_spec _ w y.free (by rw [hw.length_eq, h.free.length_eq]; omega)) ?_
  rintro ⟨u, _⟩ ⟨hu, -⟩
  exact (spec_ok _).2 ⟨h.g, h.set, h.places, h.pools, by
    show List.Forall₂ _ u.val _
    rw [show u.val = _ from hu]; exact List.rel_append hw h.free, h.named⟩
end Refine.Ogive.Desk
