import Refine.Stateless.Proof.Total.CoordinatorRound
import Refine.Mldsa.Proof.Verify
/-! # The coordinator's calls return, and it reports only a signature that verifies -/
namespace Refine.Stateless.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless
open coordinator

variable {pk msg : Bytes} {b k : ℕ} (W : Words64)

theorem forget_triple_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 60) (W : Words64) :
    Coordinator.forget_triple c ⦃ Base pk msg b ⦄ := by
  unfold Coordinator.forget_triple
  refine spec_bind (roles_ret _ h.shape) fun r _ => ?_
  have := h.sizes
  refine spec_bind (Pₘ := fun v => v.val.length ≤ b) ?_ fun v hv => (spec_ok _).2 { h with sizes := by dsimp only; omega }
  unfold Coordinator.forget_triple_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec (Std.Array Usize 3#usize)) => v.val.length ≤ j) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' v hi en hv
    have hi : i.val < c.failed.val.length := by simpa using hi
    obtain ⟨x, get, -⟩ := spec_imp_exists (vec_get c.failed i hi)
    obtain ⟨y, e⟩ := sizes_ne x r
    simp only [Coordinator.forget_triple_loop.body, en, alloc.vec.Vec.index_slice_index, get, e, bind_tc_ok,
      Std.uncurry_apply_pair]
    split_ifs
    · exact spec_bind (vec_add' W v x (by omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, by simp [ew]; omega⟩
    · exact (spec_ok _).2 ⟨_, rfl, by omega⟩
  · intro it it' v en hv
    have : (alloc.vec.Vec.len c.failed).val ≤ b := by simpa using this.2.2.1
    simp only [Coordinator.forget_triple_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by omega⟩
include W
theorem signs_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 59) (σ) : Coordinator.signs c σ ⦃ y c' =>
    Base pk msg (b + 1) c' ∧ (y = true → c'.current = none) ⦄ := by
  have := wide W
  have := h.counts
  unfold Counted at this
  unfold Coordinator.signs
  cases σ with
  | none => exact (spec_ok _).2 ⟨h.mono (Nat.le_succ b), by simp⟩
  | some σ =>
    refine spec_bind (h.sound σ.deref) fun y hy => ?_
    by_cases e : y = true
    · rw [if_pos e]
      step as ⟨i, ei⟩
      refine spec_bind (forget_triple_ret (b := b + 1) { h.mono (Nat.le_succ b) with
        counts := by unfold Counted; dsimp only; omega
        signed := fun x ex => by cases ex; simpa using hy e } (by omega) W) fun c' h' => (spec_ok _).2 ⟨{ h' with }, fun _ => rfl⟩
    · rw [if_neg e]
      exact (spec_ok _).2 ⟨h.mono (Nat.le_succ b), by simp⟩
theorem fail_keeps {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 60) {j : ℕ} (e : b + 1 ≤ j) :
    Coordinator.fail_triple c ⦃ Keeps pk msg j k ⦄ :=
  spec_mono (fail_triple_ret W h hb) fun _ ⟨u, v, _⟩ => ⟨u.mono e, by simp [v]⟩
theorem end_session_ret {c : Coordinator} (h : Base pk msg b c) (hc : c.current = none) (hb : b < 2 ^ 60) (u : Current) :
    Coordinator.end_session c u ⦃ Keeps pk msg (b + 1) k ⦄ := by
  have f := fail_keeps W (k := k) h hb le_rfl
  unfold Coordinator.end_session
  refine spec_bind (agreed_ret u) fun x _ => ?_
  split_ifs
  · refine spec_bind (owes_ret u) fun y _ => ?_
    split_ifs
    · exact f
    refine spec_bind (progress_ret _ h.shape) fun i _ => ?_
    split_ifs
    · exact f
    · exact (spec_ok _).2 ⟨h.mono (Nat.le_succ b), by simp [hc]⟩
  · exact f
theorem refused_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 59) (p a) :
    Coordinator.refused c p a ⦃ Keeps pk msg (b + 2) k ⦄ := by
  have := h.sizes
  have cap : REFUSALS_CAP.val = 64 := by unfold REFUSALS_CAP; rfl
  have close (v : alloc.vec.Vec (Usize × Abort)) (hv : v.val.length ≤ b + 1) :
      Coordinator.fail_triple { c with refusals := v } ⦃ Keeps pk msg (b + 2) k ⦄ :=
    fail_keeps W (b := b + 1) (c := { c with refusals := v }) { h.mono (Nat.le_succ b) with sizes := by dsimp only; omega } (by omega) le_rfl
  unfold Coordinator.refused
  dsimp only
  split_ifs with e
  · exact spec_bind (vec_add' W _ _ (by omega)) fun v ev => close v (by simp [ev]; omega)
  have e : 64 ≤ c.refusals.val.length := by scalar_tac
  refine spec_bind (Pₘ := fun v => v.val.length = c.refusals.val.length) ?_ fun v hv => ?_
  · unfold Coordinator.refused_loop
    refine index_loop _ (fun j (v : alloc.vec.Vec (Usize × Abort)) => 1 ≤ j ∧ v.val.length = c.refusals.val.length) _ _ _ _
      (by simp [cap]) ⟨by simp, rfl⟩ ?_ ?_
    · rintro i it it' v hi en ⟨lo, hv⟩
      simp only [Coordinator.refused_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
        alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (vec_get v i (by omega)) fun x _ => ?_
      step as ⟨j, ej⟩
      exact spec_bind (vec_mut v j (by omega)) fun ⟨_, back⟩ ⟨_, eb⟩ => (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, hv]⟩
    · rintro it it' v en ⟨-, hv⟩
      simp only [Coordinator.refused_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step as ⟨j, ej⟩
  exact spec_bind (vec_mut v j (by omega)) fun ⟨_, back⟩ ⟨_, eb⟩ => close _ (by simp [eb]; omega)
theorem take_refusal_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 59) {u : Current} (hu : Cur k u) (m : Usize)
    (hm : m.val < 3) (a : Abort) : Coordinator.take_refusal c u m a ⦃ Keeps pk msg (b + 2) k ⦄ := by
  have same (x y : Abort) : Abort.Insts.CoreCmpPartialEqAbort.eq x y ⦃ _ => True ⦄ := by
    unfold Abort.Insts.CoreCmpPartialEqAbort.eq; simp
  have stop {d : Coordinator} (hd : Base pk msg b d) :
      (do let i ← Array.index_usize u.session.roles m; Coordinator.refused d i a) ⦃ Keeps pk msg (b + 2) k ⦄ :=
    spec_bind (arr_get _ m hm) fun i _ => refused_ret W hd hb i a
  obtain ⟨v, gv, -⟩ := spec_imp_exists (arr_get u.given m hm)
  have pass : Coordinator.take_refusal_loop0 ⟨0#usize, v.len⟩ c u.given m ⦃ Base pk msg b ⦄ := by
    unfold Coordinator.take_refusal_loop0
    refine index_loop _ (fun _ d => Base pk msg b d) _ _ _ _ (by simp) h ?_ ?_
    · intro i it it' d hi en hd
      have hi : i.val < v.val.length := by simpa using hi
      simp only [Coordinator.take_refusal_loop0.body, en, gv, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
      exact spec_bind (vec_get v i hi) fun g _ => spec_bind (unfile_ret hd m hm _) fun d' y => (spec_ok _).2 ⟨_, rfl, y⟩
    · intro it it' d en hd
      simp only [Coordinator.take_refusal_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hd⟩
  have e1 : @Coordinator.take_refusal_loop1 = @Coordinator.take_refusal_loop0 := rfl
  have e2 : @Coordinator.take_refusal_loop2 = @Coordinator.take_refusal_loop0 := rfl
  have rest : (do
      let b2 ← Abort.Insts.CoreCmpPartialEqAbort.eq a Abort.Fact
      if b2 then do
        let d ← Coordinator.take_refusal_loop0 ⟨0#usize, v.len⟩ c u.given m
        let i ← Array.index_usize u.session.roles m
        Coordinator.refused d i a
      else do
        let i ← Array.index_usize u.session.roles m
        Coordinator.refused c i a) ⦃ Keeps pk msg (b + 2) k ⦄ := by
    refine spec_bind (same _ _) fun x _ => ?_
    split_ifs
    exacts [spec_bind pass fun d hd => stop hd, stop h]
  unfold Coordinator.take_refusal
  simp only [e1, e2, gv, bind_tc_ok]
  refine spec_bind (same _ _) fun x _ => ?_
  by_cases ex : x = true
  swap
  · rw [if_neg ex]; exact rest
  rw [if_pos ex]
  refine spec_bind (arr_get u.replay m hm) fun y _ => ?_
  by_cases ey : y = true
  · rw [if_pos ey]; exact rest
  rw [if_neg ey]
  by_cases er : u.round > 0#usize
  · rw [if_pos er]
    refine spec_bind (arr_put u.replay m true hm) fun r _ => (spec_ok _).2 ⟨{ h.mono (k := b + 2) (by omega) with }, fun w ew => ?_⟩
    obtain rfl := Option.some.inj ew
    exact { hu with }
  · rw [if_neg er]; exact rest

variable [nunatak_stateless.Ext] {O : Oracles} {T : Streams} (R : Runs O) (D : Draws T)
include D in
theorem advance_ret {c : Coordinator} (h : Base pk msg b c) (hc : c.current = none) (hb : b < 2 ^ 59) {u : Current}
    (hu : Cur k u) (hk : k < 2 ^ 30) : Coordinator.advance c u ⦃ Keeps pk msg (b + 2) (k + 1) ⦄ := by
  have := wide W
  unfold Coordinator.advance
  refine spec_bind (all_replied_ret u) fun x _ => ?_
  by_cases ex : x = true
  swap
  · rw [if_neg ex]
    exact (spec_ok _).2 ⟨{ h.mono (k := b + 2) (by omega) with }, by simpa using hu.mono (Nat.le_succ k)⟩
  rw [if_pos ex]
  refine spec_bind (slots_ret W D hu _) fun slots _ => spec_bind (deliver_ret W D hu hk slots) fun w hw => ?_
  have := h.counts
  unfold Counted at this
  step as ⟨i, ei⟩
  have h1 : Base pk msg (b + 1) { c with counts := { c.counts with rounds := i } } :=
    { h.mono (Nat.le_succ b) with counts := by unfold Counted; dsimp only; omega }
  have keep : Keeps pk msg (b + 2) (k + 1) { c with current := some w, counts := { c.counts with rounds := i } } :=
    ⟨{ h1.mono (k := b + 2) (by omega) with }, by simpa using hw⟩
  refine spec_bind (arr_get w.done 0#usize (by simp)) fun d0 _ => ?_
  split_ifs
  · refine spec_bind (arr_get w.done 1#usize (by simp)) fun d1 _ => ?_
    split_ifs
    · refine spec_bind (arr_get w.done 2#usize (by simp)) fun d2 _ => ?_
      split_ifs
      · exact end_session_ret W h1 hc (by omega) w
      · exact (spec_ok _).2 keep
    · exact (spec_ok _).2 keep
  · exact (spec_ok _).2 keep
include D in
theorem take_reply_ret {c : Coordinator} (h : Base pk msg b c) (hc : c.current = none) (hb : b < 2 ^ 57) {u : Current}
    (hu : Cur k u) (hk : k < 2 ^ 29) (m : Usize) (hm : m.val < 3) (r : link.Reply) (hr : Heard r) :
    Coordinator.take_reply c u m r ⦃ Keeps pk msg (b + 2 ^ 17) (k + 2) ⦄ := by
  unfold Coordinator.take_reply
  refine spec_bind (arr_get u.session.roles m hm) fun p ⟨hp, _⟩ => ?_
  refine spec_bind (admit_ret W hu (by omega) m hm r hr) fun ⟨y, w⟩ ⟨hw, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun _ => True) (by cases y <;> simp [core.result.Result.is_ok]) fun x _ => ?_
  refine spec_bind (Pₘ := fun s => Base pk msg (b + 5 * 4096) s.1 ∧ s.1.current = none ∧ s.2 = r) ?_ fun ⟨c1, _⟩ ⟨h1, e1, e⟩ => ?_
  · split_ifs
    · exact spec_bind (file_ret W h (by omega) p (hu.session.1 p hp) r.report.deref (by simpa using hr.2.1)
        (by simpa using hr.2.2)) fun c1 ⟨h1, e1⟩ => (spec_ok _).2 ⟨h1, e1.trans hc, rfl⟩
    · exact (spec_ok _).2 ⟨h.mono (by omega), hc, rfl⟩
  dsimp only at h1 e1 e
  subst e
  simp only [Std.uncurry_apply_pair]
  split_ifs
  · refine spec_bind (signs_ret W h1 (by omega) _) fun ⟨s, c2⟩ ⟨h2, e2⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    split_ifs with t
    · exact (spec_ok _).2 ⟨h2.mono (by omega), by simp [show c2.current = none from e2 t]⟩
    · exact spec_mono (refused_ret W h2 (by omega) _ _) fun _ v => v.mono (by omega) le_rfl
  cases y with
  | Err a => exact spec_mono (refused_ret W h1 (by omega) _ _) fun _ v => v.mono (by omega) le_rfl
  | Ok _ =>
    refine spec_bind (arr_put w.replay m false hm) fun a _ => ?_
    step
    refine spec_bind (arr_mut w.replies m hm) fun ⟨x, back⟩ ⟨_, eb⟩ => spec_bind (arr_put _ m (some _) hm) fun a2 e2 => ?_
    refine spec_mono (advance_ret W D h1 e1 (by omega) { hw with replies := ?_ } (by omega)) fun _ v => v.mono (by omega) le_rfl
    dsimp only
    rw [e2, eb, List.set_set]
    exact all_set hw.replies _ fun z ez => Option.some.inj ez ▸ hr
include D in
theorem take_named_ret {c : Coordinator} (h : Keeps pk msg b k c) (hb : b < 2 ^ 57) (hk : k < 2 ^ 29) (p y) :
    Coordinator.take_named c p y ⦃ _ c' => Keeps pk msg (b + 2 ^ 17) (k + 2) c' ⦄ := by
  obtain ⟨h, hc⟩ := h
  have m := h.mono (k := b + 2 ^ 17) (by omega)
  unfold Coordinator.take_named
  cases e : c.current with
  | none => exact (spec_ok _).2 ⟨{ m with }, by simp [core.option.Option.take]⟩
  | some u =>
    have hu := hc u e
    have same : Keeps pk msg (b + 2 ^ 17) (k + 2) { c with current := some u } :=
      ⟨{ m with }, by simpa using hu.mono (Nat.le_add_right k 2)⟩
    simp only [core.option.Option.take, Std.uncurry_apply_pair]
    refine spec_bind (place_of_ret u p) fun i hi => ?_
    by_cases e3 : i = 3#usize
    · rw [if_pos e3]; exact (spec_ok _).2 same
    have hi : i.val < 3 := by have : i.val ≠ 3 := fun v => e3 (UScalar.eq_of_val_eq v); omega
    rw [if_neg e3]
    refine spec_bind (arr_get u.asked i hi) fun x _ => ?_
    by_cases ex : x = true
    swap
    · rw [if_neg ex]; exact (spec_ok _).2 same
    rw [if_pos ex]
    obtain ⟨a, get, -⟩ := spec_imp_exists (arr_get u.sent i hi)
    simp only [get, bind_tc_ok]
    refine spec_bind (Pₘ := fun z => ∀ r, z = .Ok r → Heard r) ?_ fun z hz => ?_
    · unfold read_answer
      cases y with
      | Err s => simp
      | Ok x =>
        refine spec_bind (reply_decode_spec x.deref) fun r hr => ?_
        rcases hr with rfl | ⟨w, rfl, h1, h2, h3, -⟩
        · exact spec_bind (leading_ret _) fun _ _ => by simp
        · exact (spec_ok _).2 fun r er => by cases er; exact ⟨fun z u n v => (h1 z u n v).trans (by norm_num), by omega, h3⟩
    refine spec_bind (Pₘ := fun _ => True) (by unfold named; split <;> simp) fun a1 _ => ?_
    rw [array_ne, bind_tc_ok]
    split_ifs
    · exact (spec_ok _).2 same
    refine spec_bind (arr_mut u.asked i hi) fun ⟨_, back⟩ _ => ?_
    cases z with
    | Ok r =>
      exact spec_bind (take_reply_ret W D (c := { c with current := none }) { h with } rfl hb
        (u := { u with asked := back false }) { hu with } hk i hi r (hz r rfl)) fun _ v => (spec_ok _).2 v
    | Err s =>
      exact spec_bind (take_refusal_ret W (c := { c with current := none }) { h with } (by omega)
        (u := { u with asked := back false }) { hu with } i hi s.reason) fun _ v => (spec_ok _).2 (v.mono (by omega) (by omega))

/-! ## Requests -/

omit W [nunatak_stateless.Ext] in
theorem flat_le {α : Type} (l : List α) (f : α → Bytes) (n : ℕ) (h : ∀ x ∈ l, (f x).length ≤ n) :
    (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp); have := ih fun y u => h y (by simp [u])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; linarith
omit W [nunatak_stateless.Ext] in
theorem offered {v : List link.Given} (h : ∀ g ∈ v, Formed g.fact) :
    ∃ l, List.Forall₂ IsOffered v l ∧ l.length = v.length ∧ ∀ x ∈ l, x.code.length ≤ 550 := by
  induction v with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons g v ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun x u => h x (by simp [u])
    obtain ⟨y, hy⟩ := h g (by simp)
    refine ⟨⟨y, _⟩ :: l, .cons ⟨hy, rfl⟩ h1, by simp [h2], fun x u => ?_⟩
    rcases List.mem_cons.1 u with rfl | u
    · have := told_length y
      unfold Offered.code
      cases g.proof <;> simp <;> omega
    · exact h3 x u
omit W [nunatak_stateless.Ext] in
theorem carried (d : link.Delivery) (h : ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 26) :
    ∃ x, IsCarried d x ∧ (carriedCode x).length ≤ 2 ^ 28 := by
  refine ⟨(_, _), ⟨rfl, rfl⟩, ?_⟩
  have a := flat_le (d.inbox.val.map (·.map (bytes ·.val))) flagged (2 ^ 26 + 5) fun x u => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 u
    cases z with
    | none => simp [flagged]
    | some m => have := h _ hz m rfl; simp [flagged]; omega
  have b := flat_le (d.slots.val.map (·.map (bytes ·.val))) (fun s => s.elim [0] (1 :: ·)) 65 fun x u => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 u
    cases z <;> simp
  simp only [List.length_map, Array.length_eq] at a b
  simp only [carriedCode, List.length_append]
  scalar_tac
omit W [nunatak_stateless.Ext] in
theorem carrieds {v : List link.Delivery} (h : ∀ d ∈ v, ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 26) :
    ∃ l, List.Forall₂ IsCarried v l ∧ l.length = v.length ∧ ∀ x ∈ l, (carriedCode x).length ≤ 2 ^ 28 := by
  induction v with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons d v ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun x u => h x (by simp [u])
    obtain ⟨y, hy, ly⟩ := carried d (h d (by simp))
    exact ⟨y :: l, .cons hy h1, by simp [h2], fun x u => (List.mem_cons.1 u).elim (· ▸ ly) (h3 x)⟩
omit W [nunatak_stateless.Ext] in
theorem request_ret {u : Current} (h : Cur k u) (hk : k ≤ 2 ^ 22) (m : Usize) (hm : m.val < 3) (live : u.done.val[m.val]? = some false) :
    Current.request u m ⦃ q => ∃ y, IsAsked q y ∧ y.code.length < 2 ^ 52 ⦄ := by
  obtain ⟨g, gg, hg, -⟩ := spec_imp_exists (arr_get u.given m hm)
  obtain ⟨v, gv, hv, ev⟩ := spec_imp_exists (arr_get u.deliveries m hm)
  obtain ⟨l, f1, l1, c1⟩ := offered (h.given g hg).2
  obtain ⟨ds, f2, l2, c2⟩ := carrieds (h.deliveries v hv).2
  have := flat_le l _ _ c1; have := flat_le ds _ _ c2
  have := (h.given g hg).1; have := (h.deliveries v hv).1; have := h.round; have := h.session
  have sl := Listing.code_length (listing u.session)
  have : (listing u.session).msg.length = u.session.message.val.length := by simp [listing]
  have : (listing u.session).items.length = u.session.items.val.length := by simp [listing]
  have : l.length * 550 ≤ 2 ^ 17 * 550 := Nat.mul_le_mul_right _ (by omega)
  have : ds.length * 2 ^ 28 ≤ 2 ^ 22 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
  unfold Current.request
  simp only [clone_eq session_clone_spec, gg, gv, clone_vec link.Given.Insts.CoreCloneClone given_clone,
    clone_vec link.Delivery.Insts.CoreCloneClone delivery_clone, bind_tc_ok]
  split_ifs with z
  · exact (spec_ok _).2 ⟨.start _ l, ⟨rfl, f1⟩, by simp [Asked.code, -List.length_flatMap]; omega⟩
  refine spec_bind (arr_get u.replay m hm) fun x _ => ?_
  split_ifs
  · exact (spec_ok _).2 ⟨.replay _ l ds, ⟨rfl, f1, f2⟩, by simp [Asked.code, -List.length_flatMap]; omega⟩
  have := h.live _ live v ev
  have : u.round.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
  step as ⟨i, ei⟩
  step with vec_get as ⟨d, hd⟩
  obtain ⟨y, hy, ly⟩ := carried d ((h.deliveries v hv).2 d hd)
  rw [delivery_clone, bind_tc_ok]
  exact (spec_ok _).2 ⟨.next _ y, ⟨rfl, hy⟩, by simp [Asked.code]; omega⟩
include R
theorem answers_ok (kd : Std.Array U8 64#usize) (x : Slice U8) (h : x.val.length < 2 ^ 59) : link.answers kd x ⦃ _ => True ⦄ :=
  answers_of (Q := fun _ _ _ => True) R.view kd x h (by have := wide W; omega)
theorem stamp_ret (f kd mu n) : link.stamp f kd mu n ⦃ _ => True ⦄ := by
  have := wide W
  unfold link.stamp
  simp only [lift, bind_tc_ok]
  step with code_fixed_spec (alloc.vec.Vec.new U8) kd.to_slice (by simp; omega) as ⟨a, ha⟩
  have la : a.val.length = 64 := by simpa using congrArg List.length ha
  step with code_fixed_spec a mu.to_slice (by simp; omega) as ⟨b, hb⟩
  have lb : b.val.length = 128 := by simpa [la] using congrArg List.length hb
  step with code_fixed_spec b (core.num.U64.to_le_bytes n).to_slice (by simp; omega) as ⟨c, hc⟩
  have lc : c.val.length = 136 := by simpa [lb] using congrArg List.length hc
  refine spec_bind (R.derive _ _ _ (brief (by simp)) (brief (by simp; omega))) fun _ _ => ?_
  step
theorem ask_ret {c : Coordinator} (h : Base pk msg b c) (hb : b < 2 ^ 60) {u : Current} (hu : Cur k u) (hk : k ≤ 2 ^ 22) (m : Usize)
    (hm : m.val < 3) (live : u.done.val[m.val]? = some false) :
    Coordinator.ask c u m ⦃ _ c' u' => Base pk msg (b + 1) c' ∧ Cur k u' ⦄ := by
  have := wide W
  have := h.counts
  unfold Counted at this
  have m1 := h.mono (Nat.le_succ b)
  unfold Coordinator.ask
  refine spec_bind (Pₘ := Base pk msg (b + 1)) ?_ fun c1 h1 => ?_
  · split_ifs
    · refine spec_bind (arr_get u.replay m hm) fun x _ => ?_
      split_ifs
      · step as ⟨i, ei⟩
        exact { m1 with counts := by unfold Counted; dsimp only; omega }
      · exact (spec_ok _).2 m1
    · exact (spec_ok _).2 m1
  refine spec_bind (request_ret hu hk m hm live) fun q ⟨y, hy, ly⟩ => ?_
  refine spec_bind (stamp_ret W R _ _ _ _) fun st _ => ?_
  refine spec_bind (request_encode_spec q y hy st (by omega)) fun x ex => ?_
  have : x.val.length = 32 + y.code.length := by simpa using congrArg List.length ex
  simp only [lift, bind_tc_ok]
  refine spec_bind (arr_put u.asked m true hm) fun a _ => ?_
  refine spec_bind (answers_ok W R _ x.deref (by simp; omega)) fun a1 _ => ?_
  refine spec_bind (arr_put u.sent m a1 hm) fun a2 _ => ?_
  exact spec_bind (arr_get u.session.roles m hm) fun i _ => (spec_ok _).2 ⟨{ h1 with }, { hu with }⟩
omit W R [nunatak_stateless.Ext] in
theorem going_ret (s : Status) : Status.Insts.CoreCmpPartialEqStatus.eq s .Going ⦃ r => r = true → s = .Going ⦄ := by
  unfold Status.Insts.CoreCmpPartialEqStatus.eq
  cases s <;> simp [read_discriminant, Status.read_discriminant]
theorem requests_ret {c : Coordinator} (h : Keeps pk msg b k c) (hb : b < 2 ^ 59) (hk : k ≤ 2 ^ 22) :
    Coordinator.requests c ⦃ _ c' => Keeps pk msg (b + 2 ^ 27) k c' ⦄ := by
  have := wide W
  have ho := h.1.fixed.2.2.2.2
  unfold Coordinator.requests
  refine spec_bind (going_ret _) fun g _ => ?_
  let tup {α : Type} (d : Coordinator) (x : α) := (d.kd, d.mu, d.message, d.public, d.plan, d.live, d.spare, d.attempts,
    d.order, d.triple, d.sessions_in_triple, d.jars, d.current, d.before, d.status, d.failed, d.refusals, d.sessions_cap,
    d.passes, d.fresh, d.stamped, d.draws, d.counts, x)
  refine spec_bind (Pₘ := fun s => ∃ d g, Keeps pk msg (b + 64 * (2 ^ 20 + 2)) k d ∧ s = tup d g) ?_ ?_
  · unfold Coordinator.requests_loop0
    refine loop.spec_decr_nat (fun s => c.order.val.length + 2 - s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
      (fun s => ∃ (d : Coordinator) (g : Bool) (t : Usize), Keeps pk msg (b + 64 * t.val) k d ∧ d.order = c.order ∧
        t.val ≤ c.order.val.length + 2 ∧ (g = true → t.val ≤ c.order.val.length + 1) ∧ s = tup d (g, t)) _ _ _ ?_
      ⟨c, g, 0#usize, h, rfl, by simp, by simp, rfl⟩
    rintro _ ⟨d, g, t, hd, eo, ht, hg, rfl⟩
    have stop : Keeps pk msg (b + 64 * (2 ^ 20 + 2)) k d := ⟨hd.1.mono (by omega), hd.2⟩
    simp only [tup, Coordinator.requests_loop0.body]
    cases g with
    | false => exact (spec_ok _).2 ⟨d, false, stop, rfl⟩
    | true =>
      have hg := hg rfl
      cases e : d.current with
      | some u => exact (spec_ok _).2 ⟨d, true, stop, by simp only [e]⟩
      | none =>
        simp only [if_true, core.option.Option.is_none, Option.isNone_none]
        refine spec_bind (Pₘ := fun d' => Keeps pk msg (b + 64 * t.val + 64) k d' ∧ d'.order = c.order ∧
          (d'.status = .Going → t.val ≤ c.order.val.length)) ?_ fun d' ⟨h', eo', hs⟩ => ?_
        · split_ifs with u
          · exact (spec_ok _).2 ⟨⟨{ hd.1.mono (Nat.le_add_right _ 64) with signed := by simp }, by simp⟩, eo, by simp⟩
          · have : t.val ≤ c.order.val.length := by rw [← eo]; scalar_tac
            exact spec_mono (plan_session_ret W R (c := { d with current := none }) { hd.1 with } rfl (by omega))
              fun d' ⟨x, y⟩ => ⟨x, y.trans eo, fun _ => this⟩
        step as ⟨t1, e1⟩
        refine spec_bind (going_ret _) fun g1 hg1 => (spec_ok _).2 ⟨⟨d', g1, t1, by rw [e1]; exact h', eo', by omega,
          fun v => by have := hs (hg1 v); omega, rfl⟩, by dsimp only; omega⟩
  rintro _ ⟨d, g, ⟨hd, hc⟩, rfl⟩
  have m := hd.mono (k := b + 2 ^ 27) (by omega)
  simp only [tup, Std.uncurry_apply_pair]
  cases g with
  | false => exact (spec_ok _).2 ⟨m, hc⟩
  | true =>
    cases e : d.current with
    | none => exact (spec_ok _).2 ⟨{ m with }, by simp [core.option.Option.take]⟩
    | some u =>
      simp only [if_true, core.option.Option.take, Std.uncurry_apply_pair]
      refine spec_bind (Pₘ := fun y => Base pk msg (b + 2 ^ 27) y.1 ∧ Cur k y.2.1) ?_ fun ⟨c1, u1, out⟩ ⟨h1, h2⟩ =>
        (spec_ok _).2 ⟨{ h1 with }, by simpa using h2⟩
      unfold Coordinator.requests_loop1
      refine index_loop _ (fun j (y : Coordinator × Current × alloc.vec.Vec (Usize × alloc.vec.Vec U8)) =>
        Base pk msg (b + 64 * (2 ^ 20 + 2) + j) y.1 ∧ Cur k y.2.1 ∧ y.2.2.val.length ≤ j) _ _ _ _ (by simp)
        ⟨{ hd with }, hc u e, by simp⟩ ?_ ?_
      · rintro i it it' ⟨c1, u1, out⟩ hi en ⟨h1, h2, h3⟩
        have hi : i.val < 3 := by simpa using hi
        dsimp only at h3
        simp only [Coordinator.requests_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
        refine spec_bind (owed_ret u1 i hi) fun x hx => ?_
        split_ifs with ex
        · refine spec_bind (ask_ret W R h1 (by omega) h2 hk i hi (hx ex)) fun ⟨p, c2, u2⟩ ⟨y, z⟩ => ?_
          exact spec_bind (vec_add out p (by omega)) fun w ew => (spec_ok _).2 ⟨_, rfl, y, z, by simp [ew]; omega⟩
        · exact (spec_ok _).2 ⟨_, rfl, h1.mono (by omega), h2, by dsimp only; omega⟩
      · rintro it it' ⟨c1, u1, out⟩ en ⟨h1, h2, -⟩
        simp only [Coordinator.requests_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, h1.mono (by simp), h2⟩

end Refine.Stateless.Steer
