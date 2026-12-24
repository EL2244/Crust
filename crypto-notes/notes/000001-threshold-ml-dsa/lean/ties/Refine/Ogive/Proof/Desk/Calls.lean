import Refine.Ogive.Proof.Desk.Pools
import Refine.Ogive.Proof.Blocks.Calls
import Refine.Ogive.Proof.Blocks.Public
import Refine.Ogive.Proof.Sets
/-! # The calls that start a coordinator, record and drop pools, and ask for a block -/
noncomputable section
namespace Refine.Ogive.Desk
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
variable [X : ogive.Ext] {y : coordinator.Coordinator} {c : Coordinator}

theorem new_spec {x g} (h : IsGroup x g) (S : U16) :
    coordinator.Coordinator.new x S ⦃ r => Gave IsDesk r (Coordinator.new g S.val) ⦄ := by
  unfold coordinator.Coordinator.new Coordinator.new group.Group.serves
  refine spec_bind (serves_spec h.terms S) fun b hb => ?_
  split
  · rename_i e
    rw [need_pos (hb.1 e)]
    exact spec_bind (places_spec h.terms S) fun v hv => (spec_ok _).2 ⟨h, ⟨rfl, hb.1 e⟩, hv, .nil, .nil, rfl, le_rfl⟩
  · rename_i e
    rw [need_neg fun k => e (hb.2 k)]
    exact (spec_ok _).2 rfl
theorem keep_spec (h : IsDesk y c) {τ x a} (hx : IsSeen τ x a) (fit : a.gid = c.g.gid → τ = c.g.τ) :
    coordinator.Coordinator.keep y x ⦃ r y' => Moved IsDesk (bytes ·.val = ·) c (c.keep a) r y' ⦄ := by
  have := usize_big
  have ln : y.named.val.length = c.named.length := by simpa using congrArg List.length h.named.1
  unfold coordinator.Coordinator.keep Coordinator.keep coordinator.Coordinator.keep_loop
  refine spec_bind (name_of_eq _) fun n hn => ?_
  rw [hx.names.2] at hn
  refine spec_bind (all_loop _ (fun j => c.named[j]? ≠ some (nameOf a.pid)) _ _ _ (by simp) ?_ ?_) fun new hnew => ?_
  · intro i it it' z _ hi e
    simp only [coordinator.Coordinator.keep_loop.body, e, bind_tc_ok]
    refine spec_bind (vec_at _ i (by simpa using hi)) fun p ep => ?_
    rw [name_ne, bind_tc_ok, hn]
    exact (spec_ok _).2 ⟨_, rfl, by simp [← h.named.1, ep]⟩
  · intro it it' z e
    simp [coordinator.Coordinator.keep_loop.body, e]
  have fresh : new = true ↔ nameOf a.pid ∉ c.named := by
    rw [hnew]
    refine ⟨fun k m => ?_, fun k => ⟨rfl, fun j _ _ e => k (List.mem_of_getElem? e)⟩⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    exact k.2 j (by simp) (by simpa [ln] using hj) (by rw [List.getElem?_eq_getElem hj, e])
  rw [name_ne, hx.names.1, h.g.names.2.1, bind_tc_ok]
  split
  · rename_i e
    rw [need_neg fun k => by simp [k.1] at e]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i e
  have e : a.gid = c.g.gid := by simpa using e
  obtain rfl := fit e
  split
  · rename_i k
    rw [need_neg fun k' => by have := hx.set.1; have := h.set.1; have := k'.2.1; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i k
  have k : a.set = c.set := by have := hx.set.1; have := h.set.1; scalar_tac
  split
  swap
  · rename_i old
    rw [need_neg fun k' => old (fresh.2 k'.2.2.1)]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have unseen := fresh.1 ‹_›
  refine spec_bind (Pₘ := fun m => m.val = 2 ^ 16) names_spec fun m hm => ?_
  split
  · rw [need_neg fun k' => by have := k'.2.2.2; scalar_tac]
    exact (spec_ok _).2 ⟨rfl, h⟩
  have room : c.named.length < 2 ^ 16 := by scalar_tac
  have few := h.named.2
  rw [need_pos ⟨e, k, unseen, room⟩]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [ln]; omega)) fun w hw =>
    spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [h.pools.length_eq]; omega)) fun v hv => (spec_ok _).2 ?_
  refine ⟨hn, h.g, h.set, h.places, ?_, h.free, ?_, by simpa using few⟩
  · show List.Forall₂ _ v.val _
    rw [hv]
    exact rel_concat h.pools ⟨hx, ⟨rfl, Nat.zero_le _⟩, ⟨rfl, Nat.zero_le _⟩, rfl, .inl rfl⟩
  · show w.val.map (bytes ·.val) = c.named ++ [nameOf a.pid]
    rw [hw, List.map_append, h.named.1, ← hn]; rfl
theorem forget_loop_spec (v : alloc.vec.Vec coordinator.Opened) {l : List Opened} (h : List.Forall₂ IsOpened v.val l)
    (id : Array U8 16#usize) : coordinator.Coordinator.forget_loop v id v.len ⦃ r =>
      List.Forall₂ IsOpened r.val (l.filter (·.pool ≠ bytes id.val)) ⦄ := by
  unfold coordinator.Coordinator.forget_loop
  refine loop.spec_decr_nat (fun s => s.2.val) (fun s => s.2.val ≤ l.length ∧
    List.Forall₂ IsOpened s.1.val (l.take s.2.val ++ (l.drop s.2.val).filter (·.pool ≠ bytes id.val))) _ _ _ ?_
    ⟨by simp [h.length_eq], by simpa [h.length_eq] using h⟩
  rintro ⟨w, a⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  show coordinator.Coordinator.forget_loop.body id w a ⦃ _ ⦄
  unfold coordinator.Coordinator.forget_loop.body
  split
  · rename_i pos
    step as ⟨b, hb⟩
    have lb : b.val < l.length := by scalar_tac
    have ea : a.val = b.val + 1 := by scalar_tac
    have lw : b.val < w.val.length := by rw [h2.length_eq]; simp; omega
    refine spec_bind (vec_at _ _ lw) fun o ho => ?_
    have g := rel_get h2 ho
    rw [ea, List.take_add_one, List.getElem?_eq_getElem lb] at h2
    have eo : (l.take a.val ++ (l.drop a.val).filter (·.pool ≠ bytes id.val))[b.val]! = l[b.val] := by
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    rw [eo] at g
    rw [name_eq, g.names.1, bind_tc_ok]
    split
    · rename_i e
      refine spec_bind (remove_at _ _ lw) ?_
      rintro ⟨o', w'⟩ ⟨-, hw⟩
      refine (spec_ok _).2 ⟨lb.le, ?_, show b.val < a.val by omega⟩
      dsimp only at hw ⊢
      have := rel_erase h2 b.val
      rw [hw, List.drop_eq_getElem_cons lb, List.filter_cons_of_neg (by simpa using e)]
      convert this using 1
      rw [List.append_assoc, List.eraseIdx_append_of_length_le (by simp)]
      simp [lb.le]
    · rename_i e
      refine (spec_ok _).2 ⟨lb.le, ?_, show b.val < a.val by omega⟩
      dsimp only
      rw [List.drop_eq_getElem_cons lb, List.filter_cons_of_pos (by simpa using e)]
      simpa only [Option.toList_some, List.append_assoc, List.singleton_append] using h2
  · rename_i z
    have : a.val = 0 := by scalar_tac
    exact (spec_ok _).2 (by simpa [this] using h2)
theorem forget_spec (h : IsDesk y c) (id : Array U8 16#usize) :
    coordinator.Coordinator.forget y id ⦃ y' => IsDesk y' (c.forget (bytes id.val)) ⦄ := by
  unfold coordinator.Coordinator.forget
  refine spec_bind (forget_loop_spec _ h.free id) fun v hv => ?_
  have h' : IsDesk { y with free := v } { c with free := c.free.filter (·.pool ≠ bytes id.val) } := ⟨h.g, h.set, h.places, h.pools, hv, h.named⟩
  refine spec_bind (desk_pool_spec h' id) fun r hr => ?_
  unfold Coordinator.pool at hr
  rw [Coordinator.forget, List.eraseP_eq_eraseIdx]
  dsimp only at hr
  cases f : c.pools.findIdx? (nameOf ·.seen.pid = bytes id.val) with
  | none =>
    rw [f] at hr
    cases r with
    | Ok _ => exact hr.elim
    | Err _ => exact (spec_ok _).2 h'
  | some m =>
    rw [f] at hr
    cases r with
    | Err _ => exact hr.elim
    | Ok n =>
      obtain ⟨rfl, lt⟩ := hr
      refine spec_bind (remove_at _ _ (h.pools.length_eq ▸ lt)) ?_
      rintro ⟨_, w⟩ ⟨-, hw⟩
      exact (spec_ok _).2 ⟨h.g, h.set, h.places, by show List.Forall₂ _ w.val _; rw [show w.val = _ from hw]; exact rel_erase h.pools _, hv,
        h.named.1, (List.eraseIdx_sublist ..).length_le.trans h.named.2⟩
theorem commit_spec (h : IsDesk y c) (id : Array U8 16#usize) (K : Usize) :
    coordinator.Coordinator.commit y id K ⦃ r y' => Moved IsDesk (Sends IsStocking) c (c.commit (bytes id.val) K.val) r y' ⦄ := by
  have := sizes
  unfold coordinator.Coordinator.commit Coordinator.commit
  refine spec_bind (desk_pool_spec h id) fun r hr => ?_
  rcases hr.cases with ⟨n, m, rfl, em, rfl, lt⟩ | ⟨w, rfl, ew⟩
  swap
  · simp only [branch_err, residual_err, bind_tc_ok, ew, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [branch_ok, bind_tc_ok, em, step_ok]
  split
  · rw [need_neg fun k => by scalar_tac]; exact (spec_ok _).2 ⟨rfl, h⟩
  split
  · rw [need_neg fun k => by scalar_tac]; exact (spec_ok _).2 ⟨rfl, h⟩
  refine spec_bind (desk_left_spec h id) fun r hr => ?_
  simp only [Coordinator.left, em, step_ok, step_pure] at hr
  cases r with
  | Err _ => exact hr.elim
  | Ok p =>
    obtain ⟨i, j⟩ := p
    have hi : i.val = c.pools[n.val]!.seen.J - c.pools[n.val]!.next := congrArg Prod.fst hr
    simp only [branch_ok, bind_tc_ok]
    show (ite _ _ _) ⦃ _ ⦄
    split
    · rw [need_neg fun k => by scalar_tac]; exact (spec_ok _).2 ⟨rfl, h⟩
    have k : 1 ≤ K.val ∧ K.val ≤ 64 ∧ K.val ≤ c.pools[n.val]!.seen.J - c.pools[n.val]!.next := by scalar_tac
    rw [need_pos k]
    simp only [group.Group.form, form_ne, form_three, h.g.terms.form, bind_tc_ok]
    refine spec_bind (vec_at_mut _ _ (h.pools.length_eq ▸ lt)) ?_
    rintro ⟨x, back⟩ ⟨hx, hb⟩
    have g := rel_get h.pools hx
    have := g.seen.counts; have := g.next
    have eK : (UScalar.cast .U16 K).val = K.val := by scalar_tac
    simp only [lift, bind_tc_ok]
    step as ⟨e, he⟩
    refine spec_bind (put_head_spec id x.next K (by omega)) fun v hv => (spec_ok _).2 ⟨⟨?_, g.next.1 ▸ hv⟩, h.g, h.set, h.places, ?_, h.free,
      h.named.1, List.length_set.trans_le h.named.2⟩
    · exact ⟨⟨g.seen.names.2, g.next.1, rfl, rfl, rfl, rfl, rfl⟩, ⟨k.1, k.2.1, by dsimp only; omega⟩, fun l => of_decide_eq_true l,
        fun _ => ⟨rfl, rfl⟩, fun t => absurd rfl t⟩
    · show List.Forall₂ _ (back _).val _
      rw [hb]
      exact rel_set h.pools _ ⟨g.seen, ⟨by dsimp only; omega, by dsimp only; omega⟩, g.counter, g.taken⟩
end Refine.Ogive.Desk
