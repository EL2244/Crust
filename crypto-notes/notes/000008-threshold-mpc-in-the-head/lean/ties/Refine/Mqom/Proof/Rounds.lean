import Refine.Mqom.Proof.RoundsSums
/-! answer.rs -/
namespace Refine.Mqom
open Faest hiding Params PK
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom TfCore Faest.Thr.Shamir
open tf_core.gf128 mqom_threshold.answer
namespace Rounds

@[step] theorem one_spec : Gf128.ONE ⦃ y => y = 1 ⦄ := by simp [Gf128.ONE]
@[step] theorem mul_spec (x y : K) : Gf128.Insts.CoreOpsArithMulGf128Gf128.mul x y ⦃ z => z = x * y ⦄ := by
  simp [Gf128.Insts.CoreOpsArithMulGf128Gf128.mul]
@[step] theorem inverse_spec (x : K) : Gf128.inverse x ⦃ z => z = GF.inverse x ⦄ := by simp [Gf128.inverse]
@[step] theorem dot_spec {N : Usize} (a b : Std.Array K N) :
    Gf128.dot a b ⦃ z => z = (List.zipWith (· * ·) a.val b.val).sum ⦄ := by simp [Gf128.dot]
@[step] theorem eq_spec (x y : K) : Gf128.Insts.CoreCmpPartialEqGf128.eq x y ⦃ z => z = decide (x = y) ⦄ := by
  simp [Gf128.Insts.CoreCmpPartialEqGf128.eq]
theorem ne_eq' (x y : K) : core.cmp.PartialEq.ne.trait_default
    mqom_threshold.tf_core.gf128.Gf128.Insts.CoreCmpPartialEqGf128 x y = ok (!decide (x = y)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, Gf128.Insts.CoreCmpPartialEqGf128.eq]

@[step] theorem point_spec (a : U8) : point a ⦃ y => y = pointOf a.val ⦄ := by
  unfold point
  simp only [Std.lift, bind_tc_ok]
  step*
  rw [y_post, pointOf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have : i1.bv.toNat = a.val + 1 := by scalar_tac
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]

@[step] theorem vanishing_spec (l : Slice K) (p a : K) :
    mqom_threshold.answer.vanishing l p a ⦃ r => r = vanishing l.val p a ⦄ := by
  unfold mqom_threshold.answer.vanishing vanishing_loop
  step*
  refine index_loop _ (fun k (r : K) => r = vanishing (l.val.take k) p a) _ _ _ _ (by simp) product_post ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < l.val.length := by simpa using hi
    simp only [vanishing_loop.body, e, bind_tc_ok, ne_eq', List.take_succ_eq_append_getElem hi', vanishing_concat, ← hr]
    step
    split
    · step*
    · simp_all [GF.mul_one]
  · intro it it' r e hr
    simp [vanishing_loop.body, e, hr]

@[step] theorem weight_spec (q : Slice U8) (me : U8) : weight q me ⦃ r => r =
    prodL (q.val.map (pointOf ·.val)) fun x => if x = pointOf me.val then 1 else x * (x + pointOf me.val).inverse ⦄ := by
  have h : weight_loop ⟨0#usize, q.len⟩ q (alloc.vec.Vec.with_capacity K q.len) ⦃ r =>
      r.val = q.val.map (pointOf ·.val) ⦄ := by
    refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = (q.val.take k).map (pointOf ·.val)) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' r hi e hr
      have hi' : i.val < q.val.length := by simpa using hi
      have hl : r.val.length = i.val := by simp [hr]; omega
      simp only [weight_loop.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
      step*
      simp [*, -List.map_take]
    · intro it it' r e hr
      simp [weight_loop.body, e, hr]
  unfold weight lagrange
  step with h
  step*
  simp [*, lagrange_zero]

theorem a_spec : mqom_threshold.record.A ⦃ y => y = 4#usize ⦄ := by
  unfold mqom_threshold.record.A mqom_threshold.mqom.params.HIDDEN
  step*

theorem evaluate_spec (c : Slice K) (y : Std.Array K 2#usize) {u v : K} (hy : y.val = [u, v]) (hc : 4 ≤ c.val.length) :
    evaluate c y ⦃ r => r.val = evalList c.val u v ⦄ := by
  unfold evaluate evaluate_loop
  step with a_spec as ⟨a, ha⟩
  subst ha
  have := usize_big
  step as ⟨s, hs, _⟩
  step with extend_spec as ⟨w, hw⟩
  · exact fun _ _ => rfl
  · simp [alloc.vec.Vec.with_capacity, hs, List.slice]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  replace h3 : i3.val = (c.val.length - 4) / 3 := by scalar_tac
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = c.val.take 4 ++ tab k fun i =>
    c.val.getD (4 + 3 * i) 0 + (c.val.getD (4 + 3 * i + 1) 0 * u + c.val.getD (4 + 3 * i + 2) 0 * v)) _ _ _ _ (by simp)
    (by simp [hw, hs, List.slice, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro i it it' r hi e hr
    have hl : r.val.length = 4 + i.val := by simp [hr]; omega
    have h2 : 4 + 3 * i.val + 2 < c.val.length := by omega
    have h1 : 4 + 3 * i.val + 1 < c.val.length := by omega
    have h0 : 4 + 3 * i.val < c.val.length := by omega
    simp only [evaluate_loop.body, e, bind_tc_ok]
    step*
    simp [*, tab_succ, Array.make, GF.add_zero]
  · intro it it' r e hr
    simp [evaluate_loop.body, e, hr, evalList, h3]

theorem scale_spec (v : alloc.vec.Vec K) (w : K) :
    first_loop0 ⟨0#usize, v.len⟩ v w ⦃ r => r.val = v.val.map (w * ·) ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => r.val = (v.val.take k).map (w * ·) ++ v.val.drop k) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < v.val.length := by simpa using hi
    have hl : r.val.length = v.val.length := by simp [hr]; omega
    simp only [first_loop0.body, e, bind_tc_ok, List.take_succ_eq_append_getElem hi', List.map_append]
    step*
    rw [List.drop_eq_getElem_cons hi'] at hr
    simp [*, hi'.le, -List.map_take, -List.getElem_cons_drop]
  · intro it it' r e hr
    simp [first_loop0.body, e, hr]

theorem mask_spec (m : Slice K) (v : alloc.vec.Vec K) (h : 0 < v.val.length) :
    first_loop1 ⟨0#usize, m.len⟩ m v ⦃ r => r.val = addAt v.val 0 m.val ⦄ := by
  refine index_loop _ (fun k (r : alloc.vec.Vec K) => 0 < r.val.length ∧ addAt r.val k (m.val.drop k) = addAt v.val 0 m.val)
    _ _ _ _ (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro i it it' r hi e ⟨hl, hr⟩
    have hi' : i.val < m.val.length := by simpa using hi
    have hm := Nat.mod_lt i.val hl
    rw [List.drop_eq_getElem_cons hi', addAt] at hr
    simp only [first_loop1.body, e, bind_tc_ok, ← hr]
    step*
    simp [*]
  · rintro it it' r e ⟨-, hr⟩
    simp [first_loop1.body, e, ← hr, addAt]

theorem authentic_spec (δ : Vector K (4 + 2)) (β : K) (a : Vector K 4) (Y : Vector K 2) (m key hidden y)
    (hk : key.val = δ.toList ++ [β]) (ha : hidden.val = a.toList) (hy : y.val = Y.toList) :
    authentic key hidden y m ⦃ r => r = decide (m = β + ip δ (a ++ Y)) ⦄ := by
  rw [toList_eq_tab _ 0] at hk ha hy
  unfold authentic
  step*
  simp [*, Thr.ip_two, GF.sumOver, List.finRange_succ, tab, List.range_succ, Array.make, Vector.getD, GF.add_zero, GF.add_assoc]

end Rounds
open Rounds

open Selection.Protocol hiding K in
theorem answersFirst : ∀ P seeded [DecidableEq (PK P)] n t corrupt,
    let G := protocol P seeded n t corrupt
    ∀ (signers : List G.Party) (c : Coins G) i Q (Y : G.Digest) (masks : List G.Word) (pads : Slice K) y
      (quorum : Slice U8) (me : U8) (blocks : Slice K),
    pads.val = ticketOf signers c.s → y.val = Y.toList → quorum.val.map (·.val) = (G.members Q).map (·.val) →
    me.val = i.val → blocks.val = masks.flatMap (wordOf signers) →
    ∃ v, first pads y quorum me blocks = ok v ∧ v.val = wordOf signers (G.answer c i Q Y masks) := by
  intro P seeded _ n t corrupt G signers c i Q Y masks pads y quorum me blocks hp hy hq hm hb
  refine spec_imp_exists ?_
  have hY : y.val = [Y[0], Y[1]] := by
    rw [hy]; exact List.ext_getElem (by simp) fun | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, h, _ => by simp at h
  have hq' : quorum.val.map (pointOf ·.val) = (G.members Q).map (pointOf ·.val) := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map pointOf) hq
  have hs (j : Fin n) (h : Q[j] = true) : j.val < 256 := by
    obtain ⟨a, -, e⟩ := List.mem_map.1 (hq ▸ List.mem_map_of_mem (Thr.mem_members.2 h))
    scalar_tac
  unfold first
  step with Rounds.evaluate_spec _ _ hY (by rw [hp, ticketOf]; simp) as ⟨v, hv⟩
  step as ⟨w, hw⟩
  step with Rounds.scale_spec as ⟨v', hv'⟩
  rw [hq', hm] at hw
  replace hw : w = G.weight (G.members Q) i := hw.trans (weight_points _ i (by scalar_tac) hs)
  rw [hv, hp, evalList_ticket, ← wordOf_map] at hv'
  refine spec_mono (Rounds.mask_spec _ _ (by rw [hv', length_wordOf]; omega)) fun r hr => ?_
  rw [hr, hv', hb, hw]
  exact addAt_masks signers masks _ 0

open Selection.Protocol hiding K in
theorem checksMac : ∀ P seeded [DecidableEq (PK P)] n t corrupt,
    let G := protocol P seeded n t corrupt
    ∀ (c : Coins G) (a : G.S.Hidden) (Y : G.Digest) m key hidden y,
    key.val = c.δ.toList ++ [c.β] → hidden.val = a.toList → y.val = Y.toList →
    authentic key hidden y m = ok (decide (m = G.mac c a Y)) := by
  intro P seeded _ n t corrupt G c a Y m key hidden y hk ha hy
  obtain ⟨_, h, rfl⟩ := spec_imp_exists (authentic_spec c.δ c.β a Y m key hidden y hk ha hy)
  exact h

end Refine.Mqom
