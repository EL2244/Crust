import Refine.PingoHelped.Proof.Dealt.Steps.PoolOpen
/-! # Drafts ahead, and the end of a block -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt ControlFlow
open dealt.engine (Engine)

section
variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live}

omit [Dealing] in
theorem BlockIs.used_iff {pid tr b u y} (h : BlockIs S O pid tr b u y) : u = .Used ↔ y = .used := by
  cases u <;> cases y <;> first | exact h.elim | simp
omit [Dealing] in
theorem mapM_filter {β : Type} (q : ℕ → Bool) (f : ℕ → Option β) (l : List ℕ) (a : List β) :
    l.foldlM (fun a x => if q x then (f x).map (a ++ [·]) else some a) a = ((l.filter q).mapM f).map (a ++ ·) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.foldlM_cons, List.filter_cons]
    cases q x
    · simpa using ih a
    · simp only [if_true, List.mapM_cons]
      rcases f x with _ | y
      · rfl
      · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ih]
        rcases (l.filter q).mapM f with _ | z <;> simp

theorem ahead_loop_runs {ℓ} (c : Ctx key S O live ℓ) (pid : Digest) (b : Usize) (v : alloc.vec.Vec (alloc.vec.Vec deal.Drafts)) (hb : b.val < v.length)
    (he : v.val[b.val] = alloc.vec.Vec.new _) :
    Runs (dealt.session.Pool.ahead_loop ⟨0#usize, key.group.val.d.row.t⟩ b key.group key.steering key.groups key.turn pid v)
      (S.others.mapM fun q => O.drafts (S.blockDeal (bytes pid.val) b.val q)) fun r _ => ∃ w : alloc.vec.Vec deal.Drafts, r.val = v.val.set b.val w ∧
        List.Forall₂ (fun d q => ∃ y ∈ O.drafts (S.blockDeal (bytes pid.val) b.val q), IsDrafts S.j d y) w.val S.others := by
  have t := c.isKey.group.sizes.1
  have m := c.words.max
  have e := mapM_filter (fun q => decide (q ≠ S.j)) (fun q => O.drafts (S.blockDeal (bytes pid.val) b.val q)) (List.range 25) []
  simp only [List.nil_append, Option.map_id'] at e
  rw [show S.others.mapM (fun q => O.drafts (S.blockDeal (bytes pid.val) b.val q)) = _ from e.symm, List.range_eq_range',
    show List.range' 0 25 = List.range' (0#usize).val (key.group.val.d.row.t.val - (0#usize).val) by simp [t]]
  unfold dealt.session.Pool.ahead_loop
  refine Runs.index_loop _ _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec deal.Drafts)) _ => ∃ w : alloc.vec.Vec deal.Drafts, r.val = v.val.set b.val w ∧
    List.Forall₂ (fun d q => ∃ y ∈ O.drafts (S.blockDeal (bytes pid.val) b.val q), IsDrafts S.j d y) w.val ((List.range k).filter (· ≠ S.j)))
    _ _ _ _ _ (by simp) ⟨.new _, by rw [← he]; simp, by simp⟩ ?_ ?_
  · rintro i it it' r a - hi e ⟨w, h1, h2⟩
    simp only [dealt.session.Pool.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine Runs.step (spec_mono (party_spec c) fun j hj => ?_)
    by_cases q : i.val = S.j
    · rw [if_neg (by simp; scalar_tac), if_neg (by simp [q])]
      exact Runs.ok ⟨_, rfl, w, h1, by rw [List.range_succ, List.filter_append]; simpa [q] using h2⟩
    rw [if_pos (by simp; scalar_tac), if_pos (by simp [q])]
    simp only [arc_deref, bind_tc_ok]
    refine Runs.step (spec_mono ((names' c.words _ ℓ _ c.isKey.group c.layout).2.2.2.2.2.2.2.1 pid b i (by omega)).2.2 fun d hd => ?_)
    refine Runs.map (c.meets.drafts d _ hd c.isKey.group.plan.2.1.symm (by rw [c.isKey.place.1]; exact q)) fun u y hy hu => ?_
    have lw : w.val.length ≤ 25 := by rw [h2.length_eq]; exact (List.length_filter_le ..).trans (by simp; omega)
    have lr : b.val < r.val.length := by rw [h1]; simpa using hb
    step as ⟨x, back, hx, hk⟩
    have ex : x = w := by rw [hx]; simp [h1]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, z, by rw [hk]; simp [h1], ?_⟩
    rw [hz, ex, List.range_succ, List.filter_append, show List.filter (fun x => decide (x ≠ S.j)) [i.val] = [i.val] by simp [q]]
    exact List.rel_append h2 (.cons ⟨y, hy, c.isKey.place.1 ▸ hu⟩ .nil)
  · rintro it it' r a e ⟨w, h1, h2⟩
    simp only [dealt.session.Pool.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, w, h1, by rwa [t] at h2⟩

variable {p : dealt.session.Pool} (c : Ctx key S O live p.layout) {s} (h : Stands S O live key p s)
include c h

theorem ahead_step (b : Usize) :
    Runs (dealt.session.Pool.ahead p b) (S.ahead O b.val s) fun r y => Res (fun _ _ => True) r.1 y.1 ∧ Stands S O live key r.2 y.2 := by
  obtain ⟨hk, hl, this⟩ := id h
  unfold dealt.session.Pool.ahead
  simp only [arc_deref, bind_tc_ok, hk]
  cases e : p.stage <;> rw [e] at this <;> cases s <;> first | exact this.elim | exact Runs.ok ⟨rfl, h⟩ | skip
  rename_i r k x tr linked v
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, l1, l2, l3, l4, g9⟩, g10⟩ := this
  simp only [Signer.ahead]
  by_cases q : b.val < S.blocks
  swap
  · rw [if_pos (by scalar_tac), if_neg (fun k => q (l2 ▸ k.1))]; exact Runs.ok ⟨rfl, h⟩
  rw [if_neg (by scalar_tac)]
  refine Runs.step ?_; step as ⟨u, hu⟩
  have bu := ((g9 _ q).1 u (by rw [hu]; exact List.getElem?_eq_getElem _)).used_iff
  by_cases q2 : u = .Used
  · subst q2
    rw [if_neg (fun k => k.2.1 (bu.1 rfl))]
    simp only [bind_tc_ok, if_true]
    exact Runs.ok ⟨rfl, h⟩
  refine Runs.step (spec_mono (show _ ⦃ (r : Bool) => r = false ⦄ by cases u <;> first | exact (spec_ok _).2 rfl | exact (q2 rfl).elim) ?_)
  rintro _ rfl
  simp only [Bool.false_eq_true, if_false]
  refine Runs.step ?_; step as ⟨w, hw⟩
  have nu : x.blocks[b.val]! ≠ .used := mt bu.2 q2
  have aw := ((g9 _ q).2.resolve_left nu) w (by rw [hw]; exact List.getElem?_eq_getElem _)
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  cases ha : x.ahead[b.val]!
  swap
  · rw [ha, if_pos rfl] at aw
    have : w.val ≠ [] := fun k => by
      have := aw.length_eq
      rw [k] at this
      have j := c.isKey.place.2.1
      have m : (if S.j = 0 then 1 else 0) ∈ S.others := by unfold Signer.others; split <;> simp <;> omega
      rw [List.eq_nil_of_length_eq_zero this.symm] at m; cases m
    rw [if_neg (by simpa using this), if_neg (by simp)]
    exact Runs.ok ⟨rfl, h⟩
  rw [ha, if_neg (by simp)] at aw
  rw [if_pos (by simp [aw]), if_pos ⟨l2 ▸ q, nu, rfl⟩]
  have lp := ahead_loop_runs c r.pid b r.ahead (by scalar_tac) (by rw [← hw]; exact alloc.vec.Vec.ext _ _ aw)
  rw [g1] at lp
  refine Runs.map lp ?_
  rintro a _ - ⟨z, h1, h2⟩
  refine (spec_ok _).2 ⟨trivial, hk, hl, ⟨g1, g2, g3, g4, g5, g6, g7, g8, l1, l2, by show a.val.length = _; rw [h1]; simpa using l3,
    by simpa using l4, fun n hn => ⟨(g9 n hn).1, ?_⟩⟩, g10⟩
  dsimp only
  by_cases k : n = b.val
  · subst k
    refine .inr fun y hy => ?_
    rw [h1, List.getElem?_set_self (by scalar_tac)] at hy
    cases hy
    rw [getElem!_pos _ _ (by simpa [l4] using q), List.getElem_set_self, if_pos rfl]
    exact h2
  · rw [h1, List.getElem?_set_ne (Ne.symm k), getElem!_pos (x.ahead.set _ _) _ (by simpa [l4] using hn), List.getElem_set_ne (Ne.symm k),
      ← getElem!_pos x.ahead n (by omega)]
    exact (g9 n hn).2

theorem close_step (b : Usize) : dealt.session.Pool.close p b ⦃ p' => Stands S O live key p' (S.close b.val s) ⦄ := by
  obtain ⟨hk, hl, this⟩ := id h
  unfold dealt.session.Pool.close
  cases e : p.stage <;> rw [e] at this <;> cases s <;> first | exact this.elim | exact (spec_ok _).2 h | skip
  rename_i r k x tr linked v
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, l1, l2, l3, l4, g9⟩, g10⟩ := this
  simp only [Signer.close]
  by_cases q : b.val < S.blocks
  swap
  · rw [if_neg (by scalar_tac), if_neg (fun k => q (l2 ▸ k))]; exact (spec_ok _).2 h
  rw [if_pos (by scalar_tac), if_pos (l2 ▸ q)]
  step as ⟨u, back, hu, hb⟩
  step as ⟨w, back1, hw, hb1⟩
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  subst hb hb1
  have us : (x.blocks.set b.val .used)[b.val]! = .used := by rw [getElem!_pos _ _ (by simpa [l2] using q), List.getElem_set_self]
  refine spec_bind (forget_spec c (tr := tr) (r := { r with blocks := r.blocks.set b .Used, ahead := r.ahead.set b (.new _) }) (x := { x with blocks := x.blocks.set b.val .used }) ⟨g1, g2, g3, g4, g5, g6, g7, g8,
    by simpa using l1, by simpa using l2, by simpa using l3, l4, fun n hn => ?_⟩ b q us) fun r' hr => (spec_ok _).2 ⟨hk, hl, hr, g10⟩
  dsimp only
  by_cases k : n = b.val
  · subst k
    refine ⟨fun y hy => ?_, .inl us⟩
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (by scalar_tac)] at hy
    cases hy; rw [us]; trivial
  · rw [alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm k), List.getElem?_set_ne (Ne.symm k),
      getElem!_pos (x.blocks.set _ _) _ (by simpa [l2] using hn), List.getElem_set_ne (Ne.symm k), ← getElem!_pos x.blocks n (by omega)]
    exact g9 n hn

end

theorem closes : Closes := fun hw _ _ _ _ _ _ _ hk hm h b =>
  have c : Ctx _ _ _ _ _ := ⟨hw, hk, hm, h.2.1⟩
  ⟨ahead_step c h b, close_step c h b⟩

end Refine.PingoHelped.Dealt
