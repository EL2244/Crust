import Refine.Stateless.Proof.Total.CoordinatorPlan
import Refine.Stateless.Proof.Code
/-! # The coordinator's session in progress, and its jars -/
namespace Refine.Stateless.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open coordinator

variable {pk msg : Bytes} {b k : ℕ} (W : Words64)

theorem arr_put {T : Type} {n : Usize} (a : Std.Array T n) (i : Usize) (x : T) (h : i.val < n.val) :
    Array.update a i x ⦃ r => r.val = a.val.set i.val x ⦄ := by
  step as ⟨r, e⟩
  simp [e]
theorem arr_mut {T : Type} {n : Usize} (a : Std.Array T n) (i : Usize) (h : i.val < n.val) :
    Array.index_mut_usize a i ⦃ x back => a.val[i.val]? = some x ∧ ∀ y, (back y).val = a.val.set i.val y ⦄ := by
  step as ⟨x, back, ex, eb⟩
  exact ⟨by rw [ex, List.getElem?_eq_getElem], fun y => by simp [eb]⟩
theorem vec_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back => x ∈ v.val ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, ex, eb⟩
  exact ⟨ex ▸ List.getElem_mem _, fun y => by simp [eb]⟩
theorem all_set {T : Type} {P : T → Prop} {l : List T} (h : ∀ x ∈ l, P x) (i : ℕ) {y : T} (hy : P y) : ∀ x ∈ l.set i y, P x :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) (· ▸ hy)

/-! ## Reads of the session -/

theorem owed_ret (u : Current) (m : Usize) (hm : m.val < 3) :
    Current.owed u m ⦃ r => r = true → u.done.val[m.val]? = some false ⦄ := by
  unfold Current.owed
  step with arr_get as ⟨x, _, ex⟩
  split_ifs with e
  · simp
  have : x = false := by simpa using e
  step with arr_get as ⟨o, _, _⟩
  cases o
  · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    step
    exact fun _ => this ▸ ex
  · simp
theorem place_of_ret (u : Current) (p : Usize) : Current.place_of u p ⦃ m => m.val ≤ 3 ⦄ := by
  unfold Current.place_of
  step as ⟨o, _⟩
  rcases o with _ | _ | _ | _ <;> simp [adder.role_place]
theorem all_replied_ret (u : Current) : Current.all_replied u ⦃ _ => True ⦄ := by
  unfold Current.all_replied Current.all_replied_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < 3 := by simpa using hi
    simp only [Current.all_replied_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step
    split_ifs
    · simp
    · step with arr_get as ⟨o, _, _⟩
      cases o <;> simp
  · intro it it' s en _
    simp [Current.all_replied_loop.body, en]
theorem last_reply_ret (u : Current) (h : u.exchanges.val ≤ 6) (m : Usize) : Current.last_reply u m ⦃ _ => True ⦄ := by
  unfold Current.last_reply
  split_ifs
  · step
  all_goals
    refine spec_bind (kind_eq_spec _ _) fun x _ => ?_
    split_ifs <;> step
theorem may_report_ret (u : Current) (h : u.exchanges.val ≤ 6) (m : Usize) : Current.may_report u m ⦃ _ => True ⦄ := by
  unfold Current.may_report
  refine spec_bind (Pₘ := fun y => y.1 = u) ?_ fun ⟨w, s⟩ e => ?_
  · split_ifs
    · refine spec_bind (kind_eq_spec _ _) fun x _ => spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => by simp
      split_ifs
      · step
      · simp
    · simp
  obtain rfl : w = u := e
  simp only [Std.uncurry_apply_pair]
  split_ifs
  · refine spec_bind (last_reply_ret w h m) fun _ _ => ?_
    split_ifs <;> simp
  · simp
/-- The same session, with at most n facts told by each role. -/
def Told (u : Current) (n : ℕ) (w : Current) : Prop := w = { u with told := w.told } ∧ ∀ v ∈ w.told.val, v.val.length ≤ n
theorem Told.cur {u w : Current} (h : Cur k u) (t : Told u (4096 * (k + 1)) w) : Cur (k + 1) w := by
  rw [t.1]
  exact { h.mono (Nat.le_succ k) with told := ⟨h.told.1, t.2⟩ }
include W in
theorem note_one_ret {u w : Current} {n : ℕ} (t : Told u n w) (hn : n < 2 ^ 60) (m : Usize) (hm : m.val < 3) (f : link.Fact) :
    Current.note_one w m f ⦃ _ w' => Told u (n + 1) w' ⦄ := by
  unfold Current.note_one
  refine spec_bind (listed_fact_ret _ f) fun x _ => spec_bind (arr_get w.told m hm) fun v _ => ?_
  refine spec_bind (decided_ret _ f) fun y _ => spec_bind (arr_mut w.told m hm) fun ⟨v1, back⟩ ⟨e1, eb⟩ => ?_
  have l := t.2 v1 (List.mem_of_getElem? e1)
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (fact_clone_spec f) fun g _ => spec_bind (vec_add' W v1 g (by omega)) fun v2 e2 => ?_
  have : Told u (n + 1) { w with told := back v2 } := ⟨by rw [t.1], by
    dsimp only
    rw [eb]
    exact all_set (fun z hz => (t.2 z hz).trans (Nat.le_succ n)) _ (by simp [e2]; omega)⟩
  split_ifs <;> exact (spec_ok _).2 this
include W in
theorem admit_ret {u : Current} (h : Cur k u) (hk : k < 2 ^ 40) (m : Usize) (hm : m.val < 3) (r : link.Reply) (hr : Heard r) :
    Current.admit u m r ⦃ _ w => Cur (k + 1) w ∧ w.session = u.session ⦄ := by
  unfold Current.admit
  refine spec_bind (arr_get r.out m hm) fun o _ => ?_
  dsimp only
  split_ifs
  · exact (spec_ok _).2 ⟨h.mono (Nat.le_succ k), rfl⟩
  refine spec_bind (Pₘ := fun y => Told u (4096 * (k + 1)) y.2) ?_ fun ⟨x, w⟩ t => ?_
  · unfold Current.note
    refine spec_bind (Pₘ := fun _ => True) (by simp [core.slice.Slice.is_empty]) fun e _ => ?_
    refine spec_bind (Pₘ := fun _ => True) (by split_ifs; exacts [by simp, may_report_ret u h.told.1 m]) fun o _ => ?_
    have hl : r.report.deref.val.length ≤ 4096 := by simpa using hr.2.1
    unfold Current.note_loop
    refine index_loop _ (fun j (y : Current × Bool) => Told u (4096 * k + j) y.1) _ _ _ _ (by simp) ⟨rfl, h.told.2⟩ ?_ ?_
    · rintro i it it' ⟨w, x⟩ hi en t
      have hi : i.val < r.report.deref.val.length := by simpa using hi
      simp only [Current.note_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      split_ifs
      · step
        exact spec_bind (note_one_ret W t (by omega) m hm _) fun ⟨_, _⟩ y => (spec_ok _).2 ⟨_, rfl, y⟩
      · exact (spec_ok _).2 ⟨_, rfl, t.1, fun v z => (t.2 v z).trans (by omega)⟩
    · rintro it it' ⟨w, x⟩ en t
      have : (Slice.len r.report.deref).val ≤ 4096 := by simpa using hl
      simp only [Current.note_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, t.1, fun v z => (t.2 v z).trans (by omega)⟩
  have c : Cur (k + 1) w ∧ w.session = u.session := ⟨Told.cur h t, by rw [show w = _ from t.1]⟩
  simp only [Std.uncurry_apply_pair]
  split_ifs
  · refine spec_bind (last_reply_ret w c.1.told.1 m) fun _ _ => ?_
    split_ifs <;> exact (spec_ok _).2 c
  · exact (spec_ok _).2 c
theorem agreed_ret (u : Current) : Current.agreed u ⦃ _ => True ⦄ := by
  obtain ⟨v1, g1, -⟩ := spec_imp_exists (arr_get u.told 1#usize (by simp))
  obtain ⟨v2, g2, -⟩ := spec_imp_exists (arr_get u.told 2#usize (by simp))
  unfold Current.agreed Current.agreed_loop
  simp only [g1, g2, bind_tc_ok]
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < v1.val.length := by simpa using hi
    obtain ⟨x, get, -⟩ := spec_imp_exists (vec_get v1 i hi)
    simp only [Current.agreed_loop.body, en, g1, g2, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    · exact spec_bind (among_ret _ _) fun _ _ => by simp
    · simp
  · intro it it' s en _
    simp [Current.agreed_loop.body, en]
theorem passed_ret (u : Current) (ν : U32) : Current.passed u ν ⦃ _ => True ⦄ := by
  obtain ⟨v2, g2, -⟩ := spec_imp_exists (arr_get u.told 2#usize (by simp))
  unfold Current.passed Current.passed_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < u.session.items.val.length := by simpa using hi
    obtain ⟨⟨x, y⟩, get, -⟩ := spec_imp_exists (vec_get u.session.items i hi)
    simp only [Current.passed_loop.body, en, g2, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    · refine spec_bind (among_ret _ _) fun _ _ => ?_
      split_ifs <;> simp
    · simp
  · intro it it' s en _
    simp [Current.passed_loop.body, en]
theorem owes_ret (u : Current) : Current.owes_signature u ⦃ _ => True ⦄ := by
  obtain ⟨v2, g2, -⟩ := spec_imp_exists (arr_get u.told 2#usize (by simp))
  unfold Current.owes_signature
  refine spec_bind (nonces_total _) fun l _ => spec_bind (kind_eq_spec _ _) fun f _ => ?_
  unfold Current.owes_signature_loop
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi en _
    have hi : i.val < l.val.length := by simpa using hi
    obtain ⟨z, get, -⟩ := spec_imp_exists (vec_get l i hi)
    simp only [Current.owes_signature_loop.body, en, g2, alloc.vec.Vec.index_slice_index, get, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    · refine spec_bind (among_ret _ _) fun _ _ => ?_
      split_ifs
      · simp
      · exact spec_bind (passed_ret _ _) fun _ _ => by simp
    · simp
  · rintro it it' ⟨x, y⟩ en _
    simp [Current.owes_signature_loop.body, en]
theorem bytes_clone (o : Option (alloc.vec.Vec U8)) :
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneallocvecVec core.clone.CloneU8) o = ok o :=
  option_clone _ (fun v => clone_vec _ (fun _ => rfl) v) o
theorem message_ret {u : Current} (h : Cur k u) (l m : Usize) (hl : l.val < 3) (hm : m.val < 3) :
    Current.message u l m ⦃ o => ∀ x ∈ o, x.val.length ≤ 2 ^ 26 ⦄ := by
  unfold Current.message
  step with arr_get as ⟨o, ho, _⟩
  cases o with
  | none => simp
  | some r =>
    dsimp only
    step with arr_get as ⟨z, hz, _⟩
    rw [bytes_clone]
    exact (spec_ok _).2 ((h.replies _ ho r rfl).1 z hz)
theorem inbox_ret {u : Current} (h : Cur k u) (m : Usize) (hm : m.val < 3) :
    Current.inbox u m ⦃ a => ∀ z ∈ a.val, ∀ x ∈ z, x.val.length ≤ 2 ^ 26 ⦄ := by
  unfold Current.inbox Current.inbox_loop
  refine index_loop _ (fun _ (a : Std.Array (Option (alloc.vec.Vec U8)) 3#usize) => ∀ z ∈ a.val, ∀ x ∈ z, x.val.length ≤ 2 ^ 26)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' a hl en ha
    have hl : l.val < 3 := by simpa using hl
    simp only [Current.inbox_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs
    · refine spec_bind (message_ret h l m hl hm) fun o ho => ?_
      step
      refine spec_bind (arr_mut a l hl) fun ⟨x, back⟩ ⟨ex, eb⟩ => ?_
      refine spec_bind (arr_put _ l o hl) fun r er => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [er, eb, List.set_set]
      exact all_set ha _ ho
    · exact (spec_ok _).2 ⟨_, rfl, ha⟩
  · intro it it' a en ha
    simp only [Current.inbox_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ha⟩
theorem Cur.ends {u : Current} (h : Cur k u) {a : Std.Array Bool 3#usize} {m : ℕ} (e : a.val = u.done.val.set m true) :
    Cur k { u with done := a } := { h with
  live := fun j hj => h.live j (by
    dsimp only at hj
    rw [e, List.getElem?_set] at hj
    split_ifs at hj <;> simp_all) }

section Views
variable [nunatak_stateless.Ext] {T : Streams} (D : Draws T)
include W D
theorem slots_ret {u : Current} (h : Cur k u) (kd) : Current.slots u kd ⦃ _ => True ⦄ := by
  have := wide W
  unfold Current.slots Current.slots_loop0
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · intro i it it' s hi en _
    have hi : i.val < 3 := by simpa using hi
    simp only [Current.slots_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => by simp
    unfold Current.slots_loop0_loop0
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · intro l it it' s hl en _
      have hl : l.val < 3 := by simpa using hl
      simp only [Current.slots_loop0_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      split_ifs with ne
      · have ne : i.val ≠ l.val := fun e => by rw [UScalar.eq_of_val_eq e] at ne; simp at ne
        refine spec_bind (Pₘ := fun _ => True) ?_ fun o _ => ?_
        · unfold Current.slot
          step with arr_get as ⟨o, ho, _⟩
          cases o with
          | none => simp
          | some r =>
            dsimp only
            step with arr_get as ⟨z, hz, _⟩
            cases z with
            | none => simp
            | some x =>
              have := (h.replies _ ho r rfl).1 _ hz x rfl
              exact spec_bind (slot_hash_spec D kd x.deref (by simp; omega) (by simp; omega)) fun _ _ => by simp
        · step as ⟨j, _, hj⟩
          exact spec_bind (arr_put _ j o hj) fun _ _ => by simp
      · simp
    · intro it it' s en _
      simp [Current.slots_loop0_loop0.body, en]
  · intro it it' s en _
    simp [Current.slots_loop0.body, en]
theorem deliver_ret {u : Current} (h : Cur k u) (hk : k < 2 ^ 30) (slots) : Current.deliver u slots ⦃ Cur (k + 1) ⦄ := by
  have := h.round
  unfold Current.deliver
  let I (j : ℕ) (w : Current) : Prop := w = { u with deliveries := w.deliveries, done := w.done } ∧
    (∀ v ∈ w.deliveries.val, ∀ d ∈ v.val, ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 26) ∧
    ∀ m : ℕ, ∀ v ∈ w.deliveries.val[m]?, v.val.length ≤ u.round.val + (if m < j then 1 else 0) ∧
      (w.done.val[m]? = some false → v.val.length = u.round.val + if m < j then 1 else 0)
  refine spec_bind (Pₘ := I 3) ?_ fun w ⟨e, h1, h2⟩ => ?_
  · unfold Current.deliver_loop
    refine index_loop _ I _ _ _ _ (by simp)
      ⟨rfl, fun v hv => (h.deliveries v hv).2, fun m v hv => ⟨by simpa using (h.deliveries v (List.mem_of_getElem? hv)).1,
        fun d => by simpa using h.live m d v hv⟩⟩ ?_ ?_
    · rintro i it it' w0 hi en hw
      have hi : i.val < 3 := by simpa using hi
      simp only [Current.deliver_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (Pₘ := fun _ => True) ?_ fun x _ => spec_bind (Pₘ := I i.val) ?_ fun w ⟨e, h1, h2⟩ => ?_
      · unfold Current.finishes
        refine spec_bind (arr_get w0.replies i hi) fun o _ => ?_
        cases o <;> simp
      · split_ifs
        · refine spec_bind (arr_put w0.done i true hi) fun a ea => (spec_ok _).2 ⟨by rw [hw.1], hw.2.1, fun m v hv => ?_⟩
          refine ⟨(hw.2.2 m v hv).1, fun d => (hw.2.2 m v hv).2 ?_⟩
          dsimp only at d
          rw [ea, List.getElem?_set] at d
          split_ifs at d <;> simp_all
        · exact (spec_ok _).2 hw
      step with arr_get as ⟨x, _, ex⟩
      by_cases t : x = true
      · rw [if_pos t]
        refine (spec_ok _).2 ⟨_, rfl, e, h1, fun m v hv => ?_⟩
        have := h2 m v hv
        by_cases em : m = i.val
        · subst em; rw [ex, t] at *; simp at this ⊢; omega
        · simpa only [show (m < i.val + 1) = (m < i.val) from propext (by omega)] using this
      · rw [if_neg t]
        have xf : x = false := by simpa using t
        have cw : ∀ o ∈ w.replies.val, ∀ r ∈ o, Heard r := by rw [e]; exact h.replies
        refine spec_bind (inbox_ret (k := k) (u := { u with replies := w.replies }) { h with replies := cw } i hi |> fun s => ?_)
          fun inbox (hin : ∀ z ∈ inbox.val, ∀ x ∈ z, x.val.length ≤ 2 ^ 26) => ?_
        · have : Current.inbox w i = Current.inbox { u with replies := w.replies } i := by
            unfold Current.inbox Current.inbox_loop Current.inbox_loop.body Current.message; rfl
          rwa [this]
        refine spec_bind (arr_mut w.deliveries i hi) fun ⟨v, back⟩ ⟨ev, eb⟩ => ?_
        have lv := h2 _ v ev
        simp only [lt_self_iff_false, if_false] at lv
        have lv2 := lv.2 (xf ▸ ex)
        refine spec_bind (vec_add v ⟨inbox, slots⟩ (by omega)) fun v1 e1 => (spec_ok _).2 ⟨_, rfl, by rw [e], ?_, ?_⟩
        · dsimp only
          rw [eb]
          refine all_set h1 _ fun d hd => ?_
          rcases List.mem_append.1 (e1 ▸ hd) with y | y
          exacts [h1 v (List.mem_of_getElem? ev) d y, List.mem_singleton.1 y ▸ hin]
        · intro m y hy
          dsimp only at hy ⊢
          rw [eb, List.getElem?_set] at hy
          by_cases em : i.val = m
          · subst em
            rw [if_pos rfl, if_pos (by simpa using hi)] at hy
            obtain rfl := Option.some.inj hy
            simp [e1]; omega
          · rw [if_neg em] at hy
            simpa only [show (m < i.val + 1) = (m < i.val) from propext (by omega)] using h2 m y hy
    · rintro it it' w en hw
      simp only [Current.deliver_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hw⟩
  have lt {m v} (hv : w.deliveries.val[m]? = some v) : m < 3 := by simpa using (List.getElem?_eq_some_iff.1 hv).1
  refine spec_bind (next_view_spec D _ slots) fun a _ => ?_
  have er : w.round = u.round := by rw [e]
  step as ⟨i, ei⟩
  rw [er] at ei
  have m1 := h.mono (Nat.le_succ k)
  refine ⟨by rw [e]; exact h.session, by rw [e]; exact h.given, by dsimp only; omega, by rw [e]; exact m1.told,
    fun v hv => ⟨?_, h1 v hv⟩, fun m d v hv => ?_, by simp⟩
  · obtain ⟨m, hm⟩ := List.getElem?_of_mem hv
    simpa [lt hm, ei] using (h2 m v hm).1
  · simpa [lt hv, ei] using (h2 m v hv).2 d
end Views

/-! ## Filing reports -/

/-- A table of formed facts, at most b of them. -/
def Jars (b : ℕ) (j : alloc.vec.Vec Holding) : Prop := j.val.length ≤ b ∧ ∀ h ∈ j.val, Formed h.fact
theorem Base.held {c} (h : Base pk msg b c) : Jars b c.jars := ⟨h.jars, h.shape.jars⟩
theorem Base.refill {c} (h : Base pk msg b c) {j} (hj : Jars k j) (e : b ≤ k) : Base pk msg k { c with jars := j } :=
  { h.mono e with shape := ⟨h.shape.order, hj.2⟩, jars := hj.1 }
/-- A holding is taken out, to go back with the same fact. -/
theorem touch {j} (h : Jars b j) (i : Usize) (hi : i.val < j.val.length) : alloc.vec.Vec.index_mut_usize j i ⦃ x back =>
    ∀ y : Holding, y.fact = x.fact → Jars b (back y) ∧ i.val < (back y).val.length ⦄ :=
  spec_mono (vec_mut j i hi) fun ⟨x, back⟩ ⟨hx, eb⟩ y e =>
    ⟨⟨by simp [eb, h.1], eb y ▸ all_set h.2 _ (e ▸ h.2 x hx)⟩, by simp [eb, hi]⟩
theorem keep {j} (h : Jars b j) (i : Usize) (hi : i.val < j.val.length) : alloc.vec.Vec.index_mut_usize j i ⦃ x back =>
    ∀ y : Holding, y.fact = x.fact → Jars b (back y) ∧ (back y).val.length = j.val.length ⦄ :=
  spec_mono (vec_mut j i hi) fun ⟨x, back⟩ ⟨hx, eb⟩ y e =>
    ⟨⟨by simp [eb, h.1], eb y ▸ all_set h.2 _ (e ▸ h.2 x hx)⟩, by simp [eb]⟩
include W in
theorem holding_ret (c : Coordinator) (h : Jars b c.jars) (hb : b < 2 ^ 60) (f : link.Fact) (hf : Formed f) :
    Coordinator.holding c f ⦃ r c' => c' = { c with jars := c'.jars } ∧ Jars (b + 1) c'.jars ∧ r.val < c'.jars.val.length ⦄ := by
  unfold Coordinator.holding
  refine spec_bind (place_ret c f) fun r hr => ?_
  dsimp only
  split_ifs with e
  · have e : r.val = c.jars.val.length := by rw [e]; simp
    refine spec_bind (fact_clone_spec f) fun g eg => spec_bind (vec_add' W _ _ (by have := h.1; omega)) fun w ew =>
      (spec_ok _).2 ⟨rfl, ⟨by simp [ew, h.1], fun x hx => ?_⟩, by simp [ew, e]⟩
    rcases List.mem_append.1 (ew ▸ hx) with y | y
    exacts [h.2 x y, List.mem_singleton.1 y ▸ eg ▸ hf]
  · have : r.val ≠ c.jars.val.length := fun u => e (UScalar.eq_of_val_eq (by simpa using u))
    exact (spec_ok _).2 ⟨rfl, ⟨h.1.trans (Nat.le_succ b), h.2⟩, by omega⟩
include W in
theorem file_one_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 59) (p : Usize) (hp : p.val < 4) (r : link.Reported)
    (hf : Formed r.fact) : Coordinator.file_one c p r ⦃ c' => Base pk msg (b + 5) c' ∧ c'.current = c.current ⦄ := by
  unfold Coordinator.file_one
  refine spec_bind (holding_ret W c h.held (by omega) _ hf) fun ⟨i, c1⟩ ⟨e1, j1, l1⟩ => ?_
  simp only [Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (touch j1 i l1) fun ⟨x, back⟩ hx => spec_bind (arr_put x.cookie p _ hp) fun a _ => ?_
  refine spec_bind (Pₘ := Jars (b + 1)) ?_ fun v hv => ?_
  · unfold Coordinator.file_one_loop
    refine index_loop _ (fun _ v => Jars (b + 1) v ∧ i.val < v.val.length) _ _ _ _ (by simp) (hx _ rfl) ?_ ?_
    · rintro y it it' v hy en ⟨hv, lv⟩
      rw [parties] at hy
      simp only [Coordinator.file_one_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
      split_ifs
      · refine spec_bind (arr_get r.directed y hy) fun _ _ => ?_
        simp only [lift, bind_tc_ok]
        refine spec_bind (code_same_spec _ _) fun _ _ => ?_
        split_ifs
        · exact (spec_ok _).2 ⟨_, rfl, hv, lv⟩
        refine spec_bind (arr_get r.directed y hy) fun _ _ => spec_bind (touch hv i lv) fun ⟨z, back1⟩ hz => ?_
        refine spec_bind (arr_mut z.from y hy) fun ⟨a2, back2⟩ _ => spec_bind (arr_put a2 p _ hp) fun a3 _ => ?_
        exact (spec_ok _).2 ⟨_, rfl, hz _ rfl⟩
      · exact (spec_ok _).2 ⟨_, rfl, hv, lv⟩
    · rintro it it' v en ⟨hv, -⟩
      simp only [Coordinator.file_one_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  · rw [e1]
    exact (spec_ok _).2 ⟨(h.refill hv (Nat.le_succ b)).mono (by omega), rfl⟩
theorem well_formed_ret (f : link.Fact) : link.Fact.well_formed f ⦃ r => r = true → Formed f ⦄ := by
  unfold link.Fact.well_formed
  cases f with
  | Low ν a => exact (spec_ok _).2 fun _ => formed_low ν a
  | High ν => exact (spec_ok _).2 fun _ => formed_high ν
  | Rounding ν g =>
    simp only [lift, bind_tc_ok]
    refine spec_bind (Pₘ := fun y : U32 => y.val = 0 → g.val.length = 1280 ∧ ∀ j < g.val.length, (g.val[j]!).val < 8) ?_
      fun y hy => (spec_ok _).2 fun e => ?_
    · unfold link.Fact.well_formed_loop
      refine index_loop _ (fun k (y : U32) => y.val = 0 → g.val.length = 1280 ∧ ∀ j < k, (g.val[j]!).val < 8) _ _ _ _
        (by simp) ?_ ?_ ?_
      · have n : params.NONCE_LEN.val = 1280 := by unfold params.NONCE_LEN; rfl
        by_cases e : g.len = params.NONCE_LEN
        · exact fun _ => ⟨by rw [← n, ← e]; simp, by simp⟩
        · simp only [show (g.len != params.NONCE_LEN) = true by simpa using e, UScalar.cast_fromBool, if_true]
          exact fun h => absurd h (by decide)
      · intro i it it' y hi en hy
        have hi : i.val < g.val.length := by simpa using hi
        simp only [link.Fact.well_formed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index]
        step as ⟨x, ex⟩
        step as ⟨s, es, _⟩
        refine ⟨_, rfl, fun e => ?_⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff] at e
        have s0 : s.val = 0 := by simpa using e.2
        refine ⟨(hy e.1).1, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim ((hy e.1).2 j) fun u => ?_⟩
        rw [u, getElem!_pos g.val i.val hi, ← ex]
        rw [es, Nat.shiftRight_eq_div_pow] at s0
        omega
      · intro it it' y en hy
        simp only [link.Fact.well_formed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
    · obtain ⟨l, h⟩ := hy (by simpa [UScalar.eq_equiv] using e)
      exact ⟨.rounding ν.val fun i => ((g.val[i.val]!).val : ZMod 8), rfl, Nunatak.below_iff.2 ⟨l, fun i => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h i (by have := i.isLt; omega))]⟩⟩
include W in
theorem file_cookie_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 59) (p : Usize) (f : link.Fact) (x) :
    Coordinator.file_cookie c p f x ⦃ c' => Base pk msg (b + 1) c' ∧ c'.current = c.current ⦄ := by
  unfold Coordinator.file_cookie
  by_cases hp : p < params.PARTIES
  swap
  · rw [if_neg hp]; exact (spec_ok _).2 ⟨h.mono (Nat.le_succ b), rfl⟩
  rw [if_pos hp]
  have hp4 : p.val < 4 := by rw [← parties]; exact hp
  refine spec_bind (well_formed_ret f) fun y hy => ?_
  by_cases e : y = true
  swap
  · rw [if_neg e]; exact (spec_ok _).2 ⟨h.mono (Nat.le_succ b), rfl⟩
  rw [if_pos e]
  refine spec_bind (holding_ret W c h.held (by omega) _ (hy e)) fun ⟨i, c1⟩ ⟨e1, j1, l1⟩ => ?_
  simp only [Std.uncurry_apply_pair, alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (touch j1 i l1) fun ⟨z, back⟩ hz => spec_bind (arr_put z.cookie p _ hp4) fun a _ => ?_
  rw [e1]
  exact (spec_ok _).2 ⟨h.refill (hz { z with cookie := a } rfl).1 (Nat.le_succ b), rfl⟩
theorem drop_proofs_ret {c : Coordinator} (h : Base pk msg b c) (m : Usize) (hm : m.val < 3) (f : link.Fact) :
    Coordinator.drop_proofs c m f ⦃ Base pk msg b ⦄ := by
  unfold Coordinator.drop_proofs
  refine spec_bind (roles_ret c h.shape) fun roles hr => spec_bind (arr_get roles m hm) fun p ⟨hp, _⟩ => ?_
  have hp := hr p hp
  refine spec_bind (others_of_ret roles hr m hm) fun o ho => spec_bind (place_ret c f) fun i _ => ?_
  simp only [alloc.vec.Vec.index_mut_slice_index]
  split_ifs with e
  swap
  · exact (spec_ok _).2 h
  refine spec_bind (touch h.held i (by scalar_tac)) fun ⟨x, back⟩ hx => spec_bind (arr_put x.cookie p _ hp) fun a _ => ?_
  obtain ⟨j1, l1⟩ := hx { x with cookie := a } rfl
  refine spec_bind (touch j1 i l1) fun ⟨y, back1⟩ hy => spec_bind (arr_get o 0#usize (by simp)) fun i1 ⟨h1, _⟩ => ?_
  refine spec_bind (arr_mut y.from p hp) fun ⟨a1, back2⟩ _ => spec_bind (arr_put a1 i1 _ (ho i1 h1)) fun a2 _ => ?_
  obtain ⟨j2, l2⟩ := hy { y with «from» := back2 a2 } rfl
  refine spec_bind (touch j2 i l2) fun ⟨z, back3⟩ hz => spec_bind (arr_get o 1#usize (by simp)) fun i2 ⟨h2, _⟩ => ?_
  refine spec_bind (arr_mut z.from p hp) fun ⟨a4, back4⟩ _ => spec_bind (arr_put a4 i2 _ (ho i2 h2)) fun a5 _ => ?_
  exact (spec_ok _).2 (h.refill (hz { z with «from» := back4 a5 } rfl).1 le_rfl)
theorem drop_between_ret {c : Coordinator} (h : Jars b c.jars) (i p x : Usize) (hi : i.val < c.jars.val.length) (hp : p.val < 4)
    (hx : x.val < 4) :
    Coordinator.drop_between c i p x ⦃ c' => ∃ j, c' = { c with jars := j } ∧ Jars b j ∧ j.val.length = c.jars.val.length ⦄ := by
  unfold Coordinator.drop_between
  simp only [alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (keep h i hi) fun ⟨y1, back1⟩ hy1 => spec_bind (arr_mut y1.from p hp) fun ⟨a1, back2⟩ _ => ?_
  refine spec_bind (arr_put a1 x _ hx) fun a2 _ => ?_
  obtain ⟨j2, l2⟩ := hy1 { y1 with «from» := back2 a2 } rfl
  refine spec_bind (keep j2 i (by omega)) fun ⟨y2, back3⟩ hy2 => spec_bind (arr_mut y2.from x hx) fun ⟨a4, back4⟩ _ => ?_
  refine spec_bind (arr_put a4 p _ hp) fun a5 _ => ?_
  obtain ⟨j3, l3⟩ := hy2 { y2 with «from» := back4 a5 } rfl
  exact (spec_ok _).2 ⟨_, rfl, j3, l3.trans l2⟩
theorem drop_replaced_ret {c : Coordinator} (h : Jars b c.jars) (i p x : Usize) (hi : i.val < c.jars.val.length) (hp : p.val < 4) :
    Coordinator.drop_replaced c i p x ⦃ c' => ∃ j, c' = { c with jars := j } ∧ Jars b j ∧ j.val.length = c.jars.val.length ⦄ := by
  unfold Coordinator.drop_replaced
  refine spec_bind (Pₘ := fun d => ∃ j, d = { c with jars := j } ∧ Jars b j ∧ j.val.length = c.jars.val.length) ?_ ?_
  · unfold Coordinator.drop_replaced_loop
    refine index_loop _ (fun _ d => ∃ j, d = { c with jars := j } ∧ Jars b j ∧ j.val.length = c.jars.val.length) _ _ _ _ (by simp)
      ⟨_, rfl, h, rfl⟩ ?_ ?_
    · rintro y it it' _ hy en ⟨j, rfl, hj, lj⟩
      rw [parties] at hy
      have one := drop_between_ret (c := { c with jars := j }) hj i p y (by dsimp only; omega) hp hy
      simp only [Coordinator.drop_replaced_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      split_ifs
      iterate 2
        refine spec_bind one ?_
        rintro _ ⟨j', rfl, hj', lj'⟩
        exact (spec_ok _).2 ⟨_, rfl, j', rfl, hj', lj'.trans lj⟩
      exact (spec_ok _).2 ⟨_, rfl, j, rfl, hj, lj⟩
    · rintro it it' d en hd
      simp only [Coordinator.drop_replaced_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hd⟩
  rintro _ ⟨j, rfl, hj, lj⟩
  split_ifs
  · simp only [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (keep hj i (by omega)) fun ⟨y, back⟩ hy => spec_bind (arr_put y.cookie p _ hp) fun a _ => ?_
    obtain ⟨j1, l1⟩ := hy { y with cookie := a } rfl
    exact (spec_ok _).2 ⟨_, rfl, j1, l1.trans lj⟩
  · exact (spec_ok _).2 ⟨_, rfl, hj, lj⟩
theorem member_ret (r : Std.Array Usize 3#usize) (p : Usize) : member r p ⦃ _ => True ⦄ := by
  unfold member
  refine spec_bind (arr_get r 0#usize (by simp)) fun _ _ => ?_
  split_ifs
  · simp
  refine spec_bind (arr_get r 1#usize (by simp)) fun _ _ => ?_
  split_ifs
  · simp
  exact spec_bind (arr_get r 2#usize (by simp)) fun _ _ => by simp
theorem ask_again_ret {c : Coordinator} (h : Keeps pk msg b k c) (p : Usize) : Coordinator.ask_again c p ⦃ Keeps pk msg b k ⦄ := by
  obtain ⟨h, hc⟩ := h
  unfold Coordinator.ask_again
  cases e : c.current with
  | none => exact (spec_ok _).2 ⟨{ h with }, by simp [core.option.Option.take]⟩
  | some u =>
    have hu := hc u e
    simp only [core.option.Option.take, Std.uncurry_apply_pair]
    refine spec_bind (place_of_ret u p) fun i _ => ?_
    split_ifs with l
    · refine spec_bind (arr_put u.asked i false (by scalar_tac)) fun a _ => (spec_ok _).2 ⟨{ h with }, fun v ev => ?_⟩
      cases ev
      exact { hu with }
    · exact (spec_ok _).2 ⟨{ h with }, by simpa using hu⟩
theorem take_draw_ret {c : Coordinator} (h : Keeps pk msg b k c) (p x : Usize) (d : U8) (hp : p.val < 4) (hx : x.val < 4) :
    Coordinator.take_draw c p x d ⦃ _ c' => Keeps pk msg b k c' ⦄ := by
  unfold Coordinator.take_draw
  split
  · exact (spec_ok _).2 h
  refine spec_bind (arr_get c.draws p hp) fun a _ => spec_bind (arr_get a x hx) fun _ _ => ?_
  split_ifs
  · exact (spec_ok _).2 h
  refine spec_bind (arr_mut c.draws p hp) fun ⟨a1, back⟩ _ => spec_bind (arr_put a1 x d hx) fun a2 _ => ?_
  refine spec_bind (Pₘ := fun e => ∃ j, e = { c with draws := back a2, jars := j } ∧ Jars b j) ?_ ?_
  · unfold Coordinator.take_draw_loop
    refine index_loop _ (fun _ e => ∃ j, e = { c with draws := back a2, jars := j } ∧ Jars b j ∧
      j.val.length = c.jars.val.length) _ _ _ _ (by simp) ⟨_, rfl, h.1.held, rfl⟩ ?_ ?_
    · rintro i it it' _ hi en ⟨j, rfl, hj, lj⟩
      have hi : i.val < c.jars.val.length := by simpa using hi
      simp only [Coordinator.take_draw_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (drop_replaced_ret (c := { c with draws := back a2, jars := j }) hj i p x (by dsimp only; omega) hp) ?_
      rintro _ ⟨j', rfl, hj', lj'⟩
      exact (spec_ok _).2 ⟨_, rfl, j', rfl, hj', lj'.trans lj⟩
    · rintro it it' e en ⟨j, u, hj, -⟩
      simp only [Coordinator.take_draw_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, j, u, hj⟩
  rintro _ ⟨j, rfl, hj⟩
  have h1 := h.1.refill hj le_rfl
  refine spec_bind (ask_again_ret (c := { c with draws := back a2, jars := j }) ⟨{ h1 with }, h.2⟩ p) fun e stay => ?_
  refine spec_bind (roles_ret _ stay.1.shape) fun roles _ => spec_bind (member_ret roles p) fun _ _ => ?_
  split_ifs
  · exact spec_bind (member_ret roles x) fun _ _ => (spec_ok _).2 stay
  · exact (spec_ok _).2 stay
include W in
theorem rekeyed_ret {c : Coordinator} (h : Keeps pk msg b k c) (hb : b < 2 ^ 59) (p : Usize) (d) :
    Coordinator.rekeyed c p d ⦃ Keeps pk msg (b + 1) k ⦄ := by
  have stay := h.mono (Nat.le_succ b) le_rfl
  unfold Coordinator.rekeyed
  split_ifs with hp
  · exact (spec_ok _).2 stay
  have hp : p.val < 4 := by rw [← parties]; scalar_tac
  refine spec_bind (Pₘ := fun _ => True) ?_ fun x _ => ?_
  · unfold core.cmp.PartialEq.ne.trait_default
    cases c.status <;> simp [core.cmp.PartialEq.ne.default, Status.Insts.CoreCmpPartialEqStatus.eq, read_discriminant,
      Status.read_discriminant]
  split_ifs
  · exact (spec_ok _).2 stay
  refine spec_bind (Pₘ := fun s => Keeps pk msg b k s.1) ?_ ?_
  · unfold Coordinator.rekeyed_loop
    refine index_loop _ (fun _ s => Keeps pk msg b k s.1) _ _ _ _ (by simp) h ?_ ?_
    · rintro i it it' ⟨e, t⟩ hi en he
      rw [parties] at hi
      simp only [Coordinator.rekeyed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      refine spec_bind (arr_get d i hi) fun n _ => spec_bind (take_draw_ret he p i n hp hi) fun ⟨y, e'⟩ he' => ?_
      simp only [Std.uncurry_apply_pair]
      split_ifs <;> exact (spec_ok _).2 ⟨_, rfl, he'⟩
    · rintro it it' ⟨e, t⟩ en he
      simp only [Coordinator.rekeyed_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, he⟩
  rintro ⟨e, t⟩ he
  simp only [Std.uncurry_apply_pair]
  split_ifs
  · exact spec_mono (fail_triple_ret W he.1 (by omega)) fun d ⟨u, v, _⟩ => ⟨u, by simp [v]⟩
  all_goals exact (spec_ok _).2 (he.mono (Nat.le_succ b) le_rfl)
theorem leading_ret (x : Slice U8) : leading x ⦃ _ => True ⦄ := by
  unfold leading
  simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  split_ifs with l
  · have l : 64 ≤ x.val.length := by scalar_tac
    refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨64#usize⟩ x l) fun s es => ?_
    exact spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [es.1, l])) fun _ _ => by simp
  · simp
theorem unfile_ret {c : Coordinator} (h : Base pk msg b c) (m : Usize) (hm : m.val < 3) (f : link.Fact) :
    Coordinator.unfile c m f ⦃ Base pk msg b ⦄ := by
  have := limit
  unfold Coordinator.unfile
  refine spec_bind (drop_proofs_ret h m hm f) fun c1 h1 => ?_
  cases f
  iterate 2 exact (spec_ok _).2 h1
  dsimp only
  step
  exact drop_proofs_ret h1 m hm _
include W in
theorem file_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 58) (p : Usize) (hp : p.val < 4) (l : Slice link.Reported)
    (hl : l.val.length ≤ 4096) (hf : ∀ z ∈ l.val, Formed z.fact) :
    Coordinator.file c p l ⦃ c' => Base pk msg (b + 5 * 4096) c' ∧ c'.current = c.current ⦄ := by
  unfold Coordinator.file Coordinator.file_loop
  refine index_loop _ (fun j (d : Coordinator) => Base pk msg (b + 5 * j) d ∧ d.current = c.current) _ _ _ _ (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro i it it' d hi en ⟨hd, e⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [Coordinator.file_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨r, er⟩
    exact spec_bind (file_one_ret W hd (by omega) p hp r (hf r (er ▸ List.getElem_mem _))) fun d' ⟨u, v⟩ =>
      (spec_ok _).2 ⟨_, rfl, u.mono (by omega), v.trans e⟩
  · rintro it it' d en ⟨hd, e⟩
    have : (Slice.len l).val ≤ 4096 := by simpa using hl
    simp only [Coordinator.file_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hd.mono (by omega), e⟩

end Refine.Stateless.Steer
