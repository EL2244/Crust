import Refine.Pingo.Proof.LateSteps.Draws
/-! # Work ahead -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Late
open Refine.Pingo.Bound (Kind Wait Free State)
variable {Γ : Family} [Keys] [Loose] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
set_option linter.unusedSectionVars false
include c
theorem points_spec (pid : Digest) (b x : Usize) (p : Place Γ) (hx : x.val = p) : session.bound.late.early_points key pid b x ⦃
    PointsIs K p "pingo/early" (input (bytes pid.val) [b.val, K.party p]) early 0 ⦄ := by
  unfold session.bound.late.early_points
  simp only [lift, bind_tc_ok]
  step with c.set_spec p x hx as ⟨i, hi⟩
  step with input_spec c.words pid as ⟨v, hv⟩
  step with sizes_spec as ⟨a, ha⟩
  step with leaf_spec as ⟨n, hn⟩
  step as ⟨t, ht⟩
  have et : nats t.val = early := by rw [early, ← ha, ht, hn]; simp [nats, List.map_take]
  have ev : bytes (alloc.vec.Vec.deref v).val = input (bytes pid.val) [b.val, K.party p] := by rw [← hi]; simpa [nats] using hv
  have tl : t.val.length = 274 := by rw [← early_length, ← et, nats_length]
  have := points_is c (t := session.EARLY) (l := "pingo/early") (by unfold session.EARLY; exact named' _ (by simp)) p x hx
    (alloc.vec.Vec.deref v) t 0#usize (by have := congrArg List.length ev; simp [input_length] at this; simp [this])
    (fun k hk => all_small _ (List.mem_of_mem_take (by rw [← early, ← et]; exact List.mem_map_of_mem hk))) (by scalar_tac) (by simp)
  rwa [ev, et] at this

variable {p s} (h : Pingo.Stands K O live key p s)
include h
theorem ahead_runs (b) (he : Loose.leaf = early) : session.bound.late.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ Pingo.Stands K O live key p' (ahead b.val s).2 ⦄ := by
  obtain ⟨hk, hl, hs⟩ := id h
  unfold session.bound.late.ahead
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  cases e : p.stage <;> rw [e] at hs <;> cases s <;> first | exact hs.elim | skip
  case Ready.ready pool rd x tr m =>
    obtain ⟨hr, ht, hm⟩ := hs
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := id hr
    have no (hn : ¬ (b.val < x.blocks.length ∧ x.blocks[b.val]! ≠ .used ∧ x.ahead[b.val]! = false)) :
        Res (fun _ _ => True) (.Err .Refused : core.result.Result Unit Abort) (ahead b.val (.ready x tr m)).1 ∧
          Pingo.Stands K O live key p (ahead b.val (.ready x tr m)).2 := by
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
    have := c.turns
    step with (Ctx.turns_spec c) as ⟨n, hn⟩
    step as ⟨k, hk'⟩
    rw [hn] at hk'
    step with actives_spec c.row K.j k (hk' ▸ Nat.mod_lt _ (by omega)) as ⟨act, ha⟩
    obtain ⟨al, ag⟩ := get_of_map ha
    have lp : session.bound.late.ahead_loop ⟨0#usize, act.len⟩ b key.group key.set key.place key.seeds key.pairs key.turns pool.pid pool.ahead act ⦃ w =>
        ∃ y, w.val = pool.ahead.val.set b.val y ∧ AheadIs K x.pid b.val y.val true ⦄ := by
      unfold session.bound.late.ahead_loop
      refine index_loop _ (fun i (w : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))) => ∃ y, w.val = pool.ahead.val.set b.val y ∧ y.val.length = i ∧
        ∀ a : Slot Γ, Γ.seat K.j b.val a ≠ K.j → ∀ u ∈ y.val[a.val]?, Holds u.val (intPoints K (Γ.seat K.j b.val a) "pingo/early"
          (input x.pid [b.val, K.party (Γ.seat K.j b.val a)]) early)) _ _ _ _ (by simp) ⟨v, by simp [hv], by simp [ve], by simp [ve]⟩ ?_ ?_
      · rintro i it it' w hi e ⟨y, w1, w2, w3⟩
        have hi : i.val < Γ.row.active := by simpa [al] using hi
        have wl : w.val.length = K.blocks := by rw [w1, List.length_set]; exact r7
        have big := @usize_big
        simp only [session.bound.late.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨q, hq⟩
        have eq : q.val = Γ.seat K.j b.val ⟨i.val, hi⟩ := by rw [hq, ← seat_mod, ← hk']; exact ag ⟨i.val, hi⟩ _
        refine spec_bind (Pₘ := fun v : alloc.vec.Vec field.Fe => Γ.seat K.j b.val ⟨i.val, hi⟩ ≠ K.j → Holds v.val (intPoints K (Γ.seat K.j b.val ⟨i.val, hi⟩)
          "pingo/early" (input (bytes pool.pid.val) [b.val, K.party (Γ.seat K.j b.val ⟨i.val, hi⟩)]) early)) ?_ fun pts hp => ?_
        · split
          · step as ⟨q2, hq2⟩
            step with points_spec c pool.pid b q2 _ (hq2 ▸ hq ▸ eq) as ⟨z, hz⟩
            simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair, spec_ok]
            exact fun _ => hz.1
          · refine (spec_ok _).2 fun ne => (ne (Fin.ext ?_)).elim
            have := c.isKey.set.2
            scalar_tac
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
        simp only [session.bound.late.ahead_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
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


end Late
end Refine.Pingo
