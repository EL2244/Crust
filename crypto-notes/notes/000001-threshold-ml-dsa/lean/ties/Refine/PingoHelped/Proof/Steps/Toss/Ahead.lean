import Refine.Pingo.Proof.Steps.Toss.Ahead
import Refine.PingoHelped.Proof.Steps.Base
/-! # Work ahead, and close -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
open ControlFlow
open Refine.Pingo.Signer (sizes kappaWidths)
variable {Γ : Family} [glaze_helped.Ext] [L : Loose] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem early_points_spec (pid : Digest) (b x : Usize) (p : Place Γ) (hx : x.val = p) : glaze_helped.session.early_points key pid b x ⦃ v =>
    p ≠ K.j → Holds v.val (intPoints K p "pingo/early" (input (bytes pid.val) [b.val, K.party p]) (sizes.take 258)) ⦄ := by
  unfold glaze_helped.session.early_points
  split
  · simp only [lift, bind_tc_ok]
    step with c.set_spec p x hx as ⟨i, hi⟩
    step with input_spec c.words pid as ⟨v, hv⟩
    step with sizes_eq as ⟨a, ha⟩
    have : params.LEAF.val = 258 := by simp [params.LEAF]
    step as ⟨t, ht⟩
    have et : nats t.val = sizes.take 258 := by rw [← ha, ht, this]; simp [nats, List.map_take]
    have ev : bytes (alloc.vec.Vec.deref v).val = input (bytes pid.val) [b.val, K.party p] := by
      rw [← hi]; simpa [nats] using hv
    have tl : t.val.length = 258 := by simpa [sizes_length] using congrArg List.length et
    step with points_is c (t := glaze_helped.session.EARLY) (l := "pingo/early") (by unfold glaze_helped.session.EARLY; exact named' _ (by simp)) p x hx
      (alloc.vec.Vec.deref v) t 0#usize (by have := congrArg List.length ev; simp [input_length] at this; simp [this])
      (fun k hk => sizes_small _ (List.mem_of_mem_take (by rw [← et]; exact List.mem_map_of_mem hk))) (by scalar_tac) (by simp) as ⟨m, hm⟩
    rw [ev, et] at hm
    intro _
    exact hm.1
  · rename_i n
    refine (spec_ok _).2 fun ne => (ne (Fin.ext ?_)).elim
    have : x.val = key.place.val := by simpa using n
    rw [← hx, this, c.isKey.set.2.2.2]

omit c in
theorem BlockIs.unused {pid tr b u y} (h : BlockIs K O pid tr b u y) (hu : u ≠ .Used) : y ≠ .used := by
  rintro rfl
  cases u <;> first | exact h.elim | exact hu rfl

variable {p s} (h : Stands K O live key p s)
include h

theorem ahead_step' (b) (he : Loose.leaf = Signer.sizes.take 258) : glaze_helped.session.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ Stands K O live key p' (ahead b.val s).2 ⦄ := by
  obtain ⟨hk, hl, hs⟩ := id h
  unfold glaze_helped.session.Pool.ahead
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  cases e : p.stage <;> rw [e] at hs <;> cases s <;> first | exact hs.elim | skip
  case Ready.ready pool rd x tr m =>
    obtain ⟨hr, ht, hm⟩ := hs
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := id hr
    have no (hn : ¬ (b.val < x.blocks.length ∧ x.blocks[b.val]! ≠ .used ∧ x.ahead[b.val]! = false)) :
        Res (fun _ _ => True) (.Err .Refused : core.result.Result Unit Abort) (ahead b.val (.ready x tr m)).1 ∧
          Stands K O live key p (ahead b.val (.ready x tr m)).2 := by
      simp only [ahead, if_neg hn]; exact ⟨rfl, h⟩
    dsimp only
    split
    · exact (spec_ok _).2 (no fun a => by scalar_tac)
    have hb : b.val < K.blocks := by scalar_tac
    step as ⟨u, hu⟩
    obtain ⟨g1, g2⟩ := r11 b.val u (by rw [hu]; exact List.getElem?_eq_getElem _)
    by_cases us : u = .Used
    · subst us
      simp only [bind_tc_ok, if_true]
      exact (spec_ok _).2 (no fun a => a.2.1 g1.used)
    have nu := g1.unused us
    refine spec_bind (show _ ⦃ b2 => b2 = false ⦄ by cases u <;> first | exact (spec_ok _).2 rfl | exact (us rfl).elim) ?_
    rintro _ rfl
    simp only [Bool.false_eq_true, if_false]
    step as ⟨v, hv⟩
    have g3 := g2.resolve_left nu v (by rw [hv]; exact List.getElem?_eq_getElem _)
    have f := c.facts
    step as ⟨z, hz⟩
    split
    swap
    · refine (spec_ok _).2 (no fun a => ?_)
      rw [AheadIs, a.2.2, if_neg (by simp)] at g3
      simp [hz, g3] at *
    have ve : v.val = [] := by simpa [hz] using ‹z = true›
    have mk : x.ahead[b.val]! = false := by
      by_contra a
      rw [AheadIs, if_pos (by simpa using a), ve] at g3
      have := g3.1; simp at this; omega
    rw [hk]
    step with c.actives_spec b as ⟨act, ha⟩
    obtain ⟨al, ag⟩ := get_of_map ha
    have lp : glaze_helped.session.Pool.ahead_loop ⟨0#usize, act.len⟩ b key.group key.set key.active key.order key.place key.seeds key.pairs
        key.links key.turns pool.pid pool.ahead act ⦃ w =>
        ∃ y, w.val = pool.ahead.val.set b.val y ∧ AheadIs K x.pid b.val y.val true ⦄ := by
      unfold glaze_helped.session.Pool.ahead_loop
      refine index_loop _ (fun i (w : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) => ∃ y, w.val = pool.ahead.val.set b.val y ∧ y.val.length = i ∧
        ∀ a : Slot Γ, K.seat b.val a ≠ K.j → ∀ u ∈ y.val[a.val]?, Holds u.val (intPoints K (K.seat b.val a) "pingo/early"
          (input x.pid [b.val, K.party (K.seat b.val a)]) (sizes.take 258))) _ _ _ _ (by simp) ⟨v, by simp [hv], by simp [ve], by simp [ve]⟩ ?_ ?_
      · rintro i it it' w hi e ⟨y, w1, w2, w3⟩
        have hi : i.val < Γ.row.active := by simpa [al] using hi
        have wl : w.val.length = K.blocks := by rw [w1, List.length_set]; exact r7
        have big := @usize_big
        simp only [glaze_helped.session.Pool.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨q, hq⟩
        have eq : q.val = K.seat b.val ⟨i.val, hi⟩ := by rw [hq]; exact ag ⟨i.val, hi⟩ _
        step with early_points_spec c pool.pid b q _ eq as ⟨pts, hp⟩
        step as ⟨y', back, hy', hback⟩
        have : y' = y := by rw [hy']; simp [w1]
        subst this
        step as ⟨y2, hy2⟩
        refine ⟨_, rfl, y2, by simp [hback, w1], by simp [hy2, w2], fun a na u hu => ?_⟩
        rw [hy2] at hu
        by_cases l : a.val < i.val
        · exact w3 a na u (by rwa [List.getElem?_append_left (by omega)] at hu)
        · have : a.val = i.val := by have := (List.getElem?_eq_some_iff.1 hu).1; simp at this; omega
          obtain rfl : a = ⟨i.val, hi⟩ := Fin.ext this
          rw [show ((⟨i.val, hi⟩ : Slot Γ) : ℕ) = y'.val.length from w2.symm, List.getElem?_concat_length] at hu
          cases hu
          exact r1 ▸ hp na
      · rintro it it' w e ⟨y, w1, w2, w3⟩
        simp only [glaze_helped.session.Pool.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, y, w1, by rw [AheadIs, if_pos rfl, he]; exact ⟨w2.trans (by simpa using al), w3⟩⟩
    step with lp as ⟨w, y, w1, w2⟩
    simp only [ahead, if_pos (show b.val < x.blocks.length ∧ x.blocks[b.val]! ≠ .used ∧ x.ahead[b.val]! = false from ⟨by omega, nu, mk⟩)]
    refine ⟨trivial, hk, hl, ⟨r1, r2, r3, r4, r5, r6, by simpa [w1] using r7, by simpa using r8, r9, r10, fun b' u' hu' => ⟨(r11 b' u' hu').1, ?_⟩⟩, ht, hm⟩
    refine (r11 b' u' hu').2.elim .inl fun g => .inr fun v' hv' => ?_
    dsimp only at hv' ⊢
    rw [w1] at hv'
    by_cases q : b.val = b'
    · subst q
      rw [List.getElem?_set_self (by scalar_tac)] at hv'
      cases hv'
      rwa [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
    · rw [List.getElem?_set_ne q] at hv'
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne q, ← List.getElem!_eq_getElem?_getD]
      exact g v' hv'
  all_goals exact (spec_ok _).2 ⟨rfl, h⟩

theorem close_step' (b) : glaze_helped.session.Pool.close p b ⦃ p' => Stands K O live key p' (close b.val s) ⦄ := by
  obtain ⟨hk, hl, hs⟩ := id h
  unfold glaze_helped.session.Pool.close
  cases e : p.stage <;> rw [e] at hs <;> cases s <;> first | exact hs.elim | skip
  case Ready.ready pool rd x tr m =>
    obtain ⟨hr, ht, hm⟩ := hs
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := id hr
    dsimp only
    split
    swap
    · refine (spec_ok _).2 ?_
      rw [close, List.set_eq_of_length_le (by scalar_tac)]
      exact h
    have hb : b.val < K.blocks := by scalar_tac
    step as ⟨u, back, hu, hback⟩
    step as ⟨v, back1, hv, hback1⟩
    step with wipe_lists v as ⟨z, hz⟩
    refine ⟨hk, hl, ⟨r1, r2, r3, r4, by simpa [hback] using r5, by simpa using r6, by simpa [hback1] using r7, r8, r9, r10, fun b' u' hu' => ?_⟩, ht, hm⟩
    dsimp only at hu' ⊢
    simp only [hback, hback1, alloc.vec.Vec.set_val_eq] at hu' ⊢
    by_cases q : b.val = b'
    · subst q
      rw [List.getElem?_set_self (by scalar_tac)] at hu'
      cases hu'
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
      exact ⟨trivial, .inl rfl⟩
    · rw [List.getElem?_set_ne q] at hu'
      rw [List.getElem?_set_ne q, List.getElem!_eq_getElem?_getD (l := x.blocks.set _ _), List.getElem?_set_ne q, ← List.getElem!_eq_getElem?_getD]
      exact r11 b' u' hu'
  all_goals exact (spec_ok _).2 h

end Refine.PingoHelped
