import Refine.GlazeKeygen.Proof.All.Kept
/-! # The second program, and the key check on its rests -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Sto (vget vmut sget aget bang_set)
open ControlFlow
open Tb (side snoc_get)
open Blk

namespace Blk
abbrev Longs := Z (Vec (Std.Array I32 16#usize))
/-- The rests of all sets, at the 16 values of group s. -/
def Gave (k : Held) (s : ℕ) (v : Vec Longs) : Prop := v.val.map (·.val.val.map (ints ·.val)) = k.c.sizes.map fun z =>
  (k.level (k.c.N - z)).map fun I => (range 16).map fun c => -((2 ^ 29 - k.under z I (k.val · (16 * s + c)) k.levels) / 2 ^ 30)
theorem take_drop_succ {α : Type} (K : List α) (a t : ℕ) (h : a ≤ t) (ht : t < K.length) : (K.drop a).take (t + 1 - a) = (K.drop a).take (t - a) ++ [K[t]] := by
  rw [show t + 1 - a = t - a + 1 by omega, List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
  simp only [show a + (t - a) = t by omega]
theorem busy_at {k : Held} (F : Facts k.c) (hi : k.i < k.c.N) {z h} (hz : z ∈ k.c.sizes) (hh : h < (k.level (k.c.N - z)).length) :
    k.busy z h ⊆ Finset.range k.c.N ∧ k.i ∈ k.busy z h ∧ (k.busy z h).card = z ∧ k.idle (k.busy z h) = (k.level (k.c.N - z))[h]! := by
  have := F.listed.2.2.2.1 z hz
  have := F.sizes
  obtain ⟨a, b, c, d, -⟩ := busy_facts F.sizes.2.2.1 hi (size := z) (by omega) hh
  exact ⟨a, b, c, d⟩
variable [pingo.Keys]
theorem regroup_spec (hw : Words64) (kept : Slice Shorts) (parts : Usize) (hk : kept.length ≤ 2 ^ 20) (hp : parts.val ≤ 2 ^ 20) : rests.regroup kept parts ⦃ runs _ =>
    runs.val.map (·.val) = (range parts.val).map fun w => (kept.val.drop (kept.length * w / parts.val)).take
      (kept.length * (w + 1) / parts.val - kept.length * w / parts.val) ⦄ := by
  have := Pingo.Words64.max hw
  unfold rests.regroup rests.regroup_loop0
  refine index_loop _ (fun j (z : Slice Shorts × Vec (Vec Shorts)) => z.1.length = kept.length ∧ (∀ t, kept.length * j / parts.val ≤ t → z.1.val[t]? = kept.val[t]?) ∧
    z.2.val.map (·.val) = (range j).map fun w => (kept.val.drop (kept.length * w / parts.val)).take
      (kept.length * (w + 1) / parts.val - kept.length * w / parts.val)) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, rfl⟩ ?_ ?_
  · rintro w it it' ⟨v, runs⟩ hw' e ⟨l, h1, h2⟩
    dsimp only at l h1 h2
    have lv : v.len.val = kept.length := by simpa using l
    have lr : runs.val.length = w.val := by simpa using congrArg List.length h2
    simp only [rests.regroup_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (part_spec hw v.len w parts (by omega) hw' hp) ?_
    rintro ⟨a, b⟩ ⟨ea, eb, ab, hb⟩
    simp only [lv] at ea eb ab hb
    simp only [uncurry_apply_pair]
    step as ⟨d, ed⟩
    refine spec_bind (Pₘ := fun z : Slice Shorts × Vec Shorts => z.1.length = kept.length ∧ (∀ t, b.val ≤ t → z.1.val[t]? = kept.val[t]?) ∧
      z.2.val = (kept.val.drop a.val).take (b.val - a.val)) ?_ ?_
    · unfold rests.regroup_loop0_loop0
      refine span_loop stepsSize _ (fun j (z : Slice Shorts × Vec Shorts) => z.1.length = kept.length ∧ (∀ t, j ≤ t → z.1.val[t]? = kept.val[t]?) ∧
        z.2.val = (kept.val.drop a.val).take (j - a.val)) _ _ _ _ ⟨l, ea ▸ h1, by simp⟩ ?_ ?_
      · rintro t it it' ⟨u, run⟩ t1 t2 e ⟨l', g1, g2⟩
        dsimp only at l' g1 g2
        have lk : t.val < kept.val.length := by simp at hb; omega
        have lu : t.val < u.val.length := by simp at l'; omega
        have : run.val.length ≤ 2 ^ 20 := by rw [g2]; simp at hk ⊢; omega
        simp only [rests.regroup_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step as ⟨z, back, ez, eb⟩
        simp only [core.mem.take, zeroize.Zeroizing.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
        step as ⟨run', er⟩
        have := g1 _ le_rfl
        rw [List.getElem?_eq_getElem lu, List.getElem?_eq_getElem lk, Option.some.injEq] at this
        refine .inl ⟨_, rfl, by simp [eb, ← l'], fun x hx => ?_, by rw [er, g2, ez, this, take_drop_succ _ _ _ t1 lk]⟩
        rw [eb, ← g1 x (by omega), Slice.set_val_eq]; exact List.getElem?_set_ne (by omega)
      · rintro it it' ⟨u, run⟩ e g
        simp only [rests.regroup_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        rw [max_eq_right ab] at g
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    · rintro ⟨u, run⟩ ⟨l', g1, g2⟩
      simp only [uncurry_apply_pair]
      step as ⟨runs', er⟩
      exact ⟨_, rfl, l', eb ▸ g1, by rw [er, List.map_append, h2, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, ← ea, ← eb]; exact congrArg (_ ++ [·]) g2⟩
  · rintro it it' ⟨v, runs⟩ e g
    simp only [rests.regroup_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.2.2⟩
theorem blocks_spec (groups count : Usize) : rests.blocks groups count ⦃ r => ∃ v, r = .Ok v ∧ v.val.length = groups.val ∧
    ∀ s < groups.val, (v.val[s]!).val.val.length = count.val ⦄ := by
  unfold rests.blocks rests.blocks_loop
  refine index_loop _ (fun j (v : Vec Shorts) => v.val.length = j ∧ ∀ s < j, (v.val[s]!).val.val.length = count.val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨l, g⟩
    simp only [rests.blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (room_spec _ _ _ _ (Pingo.Rp.clone_array _ _ fun _ => rfl)) ?_
    rintro _ ⟨z, rfl, hz⟩
    simp only [Pingo.branch_ok, bind_tc_ok]
    step as ⟨u, eu⟩
    refine ⟨_, rfl, by simp [eu, l], fun s hs => ?_⟩
    rw [eu, snoc_get _ _ _ (by omega)]
    split
    · rw [hz, List.length_replicate]
    · exact g s (by omega)
  · rintro it it' v e g
    simp only [rests.blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, g⟩
variable (hw : Words64) {s} {k : Held} (h : IsSource s k)
include hw h
theorem starts_spec {p} (hp : IsPlan p k) (U : ℕ → List ℕ) (hU : U = fun w => k.upTo p.parts.val w k.c.m) : p.starts ⦃ v n =>
    nats v.val = (range p.parts.val).map (fun w => ((range w).map fun v => (U v).length).sum) ∧ n.val = ((range p.parts.val).flatMap U).length ⦄ := by
  have big : ((range p.parts.val).flatMap U).length ≤ 2 ^ 24 := by rw [hU, (cover k hp.parts.1).length_eq]; exact levels_le h.cls.facts
  have := hp.parts
  have := Pingo.Words64.max hw
  unfold rests.Plan.starts rests.Plan.starts_loop
  refine index_loop _ (fun j (z : Vec Usize × Usize) => nats z.1.val = (range j).map (fun w => ((range w).map fun v => (U v).length).sum) ∧
    z.2.val = ((range j).flatMap U).length) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro w it it' ⟨v, n⟩ hw' e ⟨g1, g2⟩
    dsimp only at g1 g2
    have : v.val.length = w.val := by simpa [nats] using congrArg List.length g1
    have le := flat_le U (show w.val + 1 ≤ _ from hw')
    rw [flat_succ, List.length_append] at le
    simp only [rests.Plan.starts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, eu⟩
    step with plan_count hw h hp w hw' as ⟨c, ec⟩
    have ec : c.val = (U w.val).length := by rw [ec, hU]
    step as ⟨m, em⟩
    refine ⟨_, rfl, ?_, by rw [em, g2, ec, flat_succ, List.length_append]⟩
    rw [eu, List.range_succ, List.map_append, ← g1]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, g2, List.length_flatMap]
  · rintro it it' ⟨v, n⟩ e g
    simp only [rests.Plan.starts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem passes_all {t} (ht : IsTables t k) (starts : Slice Usize) (hp : 1 ≤ starts.length ∧ starts.length ≤ 2 ^ 20)
    (hs : nats starts.val = (range starts.length).map fun w => ((range w).map fun v => (k.upTo starts.length v k.c.m).length).sum) (groups : Vec Shorts) (a : ℕ)
    (hl : groups.val.length ≤ 2 ^ 20) (hg : ∀ x (hx : x < groups.val.length), groups.val[x].val.val.map (ints ·.val) =
      ((range starts.length).flatMap fun w => k.upTo starts.length w k.c.m).map (row k (a + x))) :
    t.passes groups starts ⦃ r => ∃ out, r = .Ok out ∧ List.Forall₂ (Gave k) (List.range' a groups.val.length) out.val ⦄ := by
  have := Pingo.Words64.max hw
  unfold rests.Tables.passes rests.Tables.passes_loop
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  split
  · rename_i c
    exact (spec_ok _).2 ⟨_, rfl, by rw [List.isEmpty_iff.1 c]; exact .nil⟩
  step with memory_spec hw h.i.2 ht as ⟨y, r, er, hy⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  refine index_loop _ (fun j (z : Vec Shorts × Vec (Vec Longs) × rests.Memory) => z.1.val.length = groups.val.length ∧ (∀ x, j ≤ x → z.1.val[x]? = groups.val[x]?) ∧
    List.Forall₂ (Gave k) (List.range' a j) z.2.1.val ∧ IsMemory z.2.2 k) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, .nil, hy⟩ ?_ ?_
  · rintro x it it' ⟨v, out, y⟩ hx e ⟨l, g1, g2, g3⟩
    dsimp only at l g1 g2 g3
    have hx : x.val < groups.val.length := by simpa using hx
    have lo : out.val.length = x.val := by simpa using g2.length_eq.symm
    simp only [rests.Tables.passes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨z, back, ez, eb⟩
    have := g1 _ le_rfl
    rw [List.getElem?_eq_getElem (l ▸ hx), List.getElem?_eq_getElem hx, Option.some.injEq, ← ez] at this
    simp only [core.mem.take, zeroize.Zeroizing.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, deref_eq]
    step with pass_spec hw h.i.2 ht z.val.slice starts hp (fun c w => k.val w (16 * (a + x.val) + c)) (this ▸ hg _ hx) hs (fun z hz I hI c _ => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hI
      obtain ⟨b1, b2, b3, b4⟩ := busy_at h.cls.facts h.i.2 hz hj
      have := under_lt h.cls.listed h.i.2 b1 b2 (b3.symm ▸ hz) (16 * (a + x.val) + c)
      rw [b3, b4, getElem!_pos (k.level _) j hj] at this
      exact this.trans (by norm_num)) y g3 as ⟨r, y', m, u, er, hu⟩
    simp only [er, Pingo.branch_ok, bind_tc_ok]
    step as ⟨out', eo⟩
    refine ⟨_, rfl, by simp [eb, l], fun z hz => ?_, by rw [eo, List.range'_1_concat]; exact List.rel_append g2 (.cons hu .nil), m⟩
    rw [eb, ← g1 z (by omega)]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (by omega)
  · rintro it it' ⟨v, out, y⟩ e g
    simp only [rests.Tables.passes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, by simpa using g.2.2.1⟩
end Blk

variable [pingo.Keys]
section
variable (hw : Words64) {s k} (h : IsSource s k) {W} {I : Workers W} {w} (hI : Returns I w)
include hw h
omit [pingo.Keys] in
theorem IsAll.rest {a} (ha : IsAll a k) (n x : Usize) (hn : n.val < k.c.sizes.length) (hx : x.val < (k.level (k.c.N - k.c.sizes[n.val]!)).length)
    (out : Slice Ints) (ho : out.length = k.c.polys) : a.rest n x out ⦃ y => Holds y.val k.c.polys (k.rest (k.busy k.c.sizes[n.val]! x.val)) ⦄ := by
  obtain ⟨-, p2, -⟩ := Blk.polys_le h.cls.facts
  have la : a.slices.val.length = 16 * k.c.polys := ha.slices.1
  let J (m : ℕ) (y : Slice Ints) := y.val.length = k.c.polys ∧ ∀ e < m, (at' y.val e).val = k.rest (k.busy k.c.sizes[n.val]! x.val) e
  unfold rests.All.rest rests.All.rest_loop0
  refine index_loop _ (fun j y => J (16 * j) y) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro t it it' y ht e g
    have ht : t.val < 16 * k.c.polys := by simpa [la] using ht
    obtain ⟨q1, q2⟩ := ha.slices.2 _ ht
    obtain ⟨q3, q4⟩ := q2 _ hn
    simp only [rests.All.rest_loop0.body, e, bind_tc_ok, uncurry_apply_pair, side16]
    refine spec_bind (Pₘ := J (16 * (t.val + 1))) ?_ fun u hu => (spec_ok _).2 ⟨_, rfl, hu⟩
    unfold rests.All.rest_loop0_loop0
    refine index_loop _ (fun c u => J (16 * t.val + c) u) _ _ _ _ (by simp) g ?_ ?_
    · rintro c it it' u hc e ⟨l, g⟩
      have hc : c.val < 16 := hc
      simp only [rests.All.rest_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, side16, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        alloc.vec.Vec.index_slice_index]
      step with Pingo.Sto.uget a.slices t (by omega) as ⟨v1, e1⟩
      step with Pingo.Sto.uget v1 n (by rw [e1]; exact hn.trans_eq q1.symm) as ⟨z, ez⟩
      step with Pingo.Sto.uget z.val x (by rw [ez, e1]; exact hx.trans_eq q3.symm) as ⟨b, eb⟩
      step with aget b c hc as ⟨r, er⟩
      have er : r.val = k.rest (k.busy k.c.sizes[n.val]! x.val) (16 * t.val + c.val) := by rw [er, eb, ez, e1]; exact q4 _ (hx.trans_eq q3.symm) _ hc
      step with mul_ok hw t 16#usize (t.val * 16) rfl (by omega) as ⟨i1, f1⟩
      step as ⟨i2, f2⟩
      step with mul_ok hw t 16#usize (t.val * 16) rfl (by omega) as ⟨i3, f3⟩
      step as ⟨i4, f4⟩
      step with add_ok hw i4 c (t.val * 16 % 256 + c.val) (by rw [f4, f3]) (by omega) as ⟨i5, f5⟩
      have lu : i2.val < u.val.length := by omega
      step as ⟨o, back, eo, eb⟩
      step as ⟨o', eo'⟩
      refine ⟨_, rfl, by simp [eb, l], fun e he => ?_⟩
      rw [eb, eo', eo, Slice.set_val_eq, at_set _ _ _ lu (by omega)]
      split
      · rw [show e = 16 * t.val + c.val by omega, ← er]; scalar_tac
      · exact g e (by omega)
    · rintro it it' u e g
      simp only [rests.All.rest_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro it it' y e g
    simp only [rests.All.rest_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.1, fun e he => g.2 e (by simp [la]; omega)⟩
include hI
theorem all_spec (seeds : Slice U8) (hd : Seeded seeds.val k) : rests.all I s seeds w ⦃ r => if k.Good then ∃ a, r = .Ok a ∧ IsAll a k else r = .Err .Own ⦄ := by
  have F := h.cls.facts
  have := Pingo.Words64.max hw
  obtain ⟨p1, p2, m1, m2⟩ := Blk.polys_le F
  unfold rests.all rests.all_loop1
  refine spec_bind hI fun i _ => ?_
  step with pass_count_spec h.cls i as ⟨n, n1, n2⟩
  step with plan_new hw h n ⟨n1, n2⟩ as ⟨p, hp, ep⟩
  step with IsClass.polys h.cls as ⟨polys, epol⟩
  step with starts_spec hw h hp _ rfl as ⟨starts, count, es, ec⟩
  simp only [side16]
  step as ⟨i2, e2⟩
  step as ⟨g, eg⟩
  have eg : g.val = 16 * k.c.polys := by omega
  step with blocks_spec g count as ⟨v, r, er, v1, v2⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair, deref_eq]
  step with keep_all_spec hw h hp seeds hd I w starts.slice _ rfl es v.slice ⟨v1.trans eg, fun s hs => ⟨ec ▸ v2 s (eg ▸ hs), fun _ => rfl⟩⟩ as ⟨r, kept, hr⟩
  by_cases c : k.Good
  swap
  · rw [if_neg c] at hr
    simp only [hr, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  rw [if_pos c] at hr
  obtain ⟨sums, rfl, hs, hk⟩ := hr
  simp only [Pingo.branch_ok, bind_tc_ok, c, if_true]
  step with totals_new h.cls as ⟨t0, r, er, ht⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  obtain ⟨ls, gs⟩ := List.forall₂_iff_get.1 hs
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range] at ls gs
  have parts := hp.parts
  have : rests.all_loop0 ⟨0#usize, sums.len⟩ sums t0 ⦃ t => Summed t k k.levels p.parts.val ⦄ := by
    unfold rests.all_loop0
    refine index_loop _ (fun j t => Summed t k ((range j).flatMap fun w => k.upTo p.parts.val w k.c.m) j) _ _ _ _ (by simp) ht ?_ ?_
    · rintro j it it' t hj e g
      have hj : j.val < sums.val.length := by simpa using hj
      simp only [rests.all_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨u, eu⟩
      step with totals_add g (eu ▸ gs _ (by omega) hj) (by omega) as ⟨t', ht'⟩
      exact ⟨_, rfl, by rwa [flat_succ]⟩
    · rintro it it' t e g
      simp only [rests.all_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, (show Summed t k _ p.parts.val by simpa [← ls] using g).perm (cover k parts.1)⟩
  step with this as ⟨t, sm⟩
  have lc : t.carried.val.length = 2 * k.c.polys := sm.carried.1
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨a, back, a1, _, a3⟩
  step with settle_totals h.cls h.i.2 sm (by omega) a (epol ▸ a1) as ⟨b, hb⟩
  step with tables_new hw h.i.2 h.cls p.levels.slice hp.levels as ⟨tab, htab⟩
  have lk : kept.length = 16 * k.c.polys := hk.1
  step with regroup_spec hw kept p.parts (by omega) parts.2 as ⟨runs, _, hr⟩
  have lr : runs.val.length = p.parts.val := by simpa using congrArg List.length hr
  have lst : starts.slice.length = p.parts.val := show starts.val.length = _ by simpa [nats] using congrArg List.length es
  let f (w : ℕ) := 16 * k.c.polys * w / p.parts.val
  have mono (w) : f w ≤ f (w + 1) := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have top (w) (hw : w ≤ p.parts.val) : f w ≤ 16 * k.c.polys := Nat.div_le_of_le_mul (by rw [mul_comm p.parts.val]; exact Nat.mul_le_mul_left _ hw)
  refine spec_bind (each_loop _ (fun run => tab.passes run starts.slice) (alloc.vec.Vec.Insts.CoreDefaultDefault _) (alloc.vec.Vec.new _) rfl runs
    (fun w out => List.Forall₂ (Gave k) (List.range' (f w) (f (w + 1) - f w)) out.val) (fun _ => False) .Own
    (fun _ _ _ _ _ _ e => by simp only [rests.all_loop1.body, e, bind_tc_ok, uncurry_apply_pair, deref_eq])
    (fun _ _ _ _ _ e => by simp only [rests.all_loop1.body, e, bind_tc_ok, uncurry_apply_pair]) fun w hw' => ?_) ?_
  · have e : runs.val[w].val = (kept.val.drop (f w)).take (f (w + 1) - f w) := by
      have := congrArg (·[w]?) hr
      simpa only [List.getElem?_map, List.getElem?_eq_getElem hw', List.getElem?_range (lr ▸ hw'), Option.map_some, Option.some.injEq, lk] using this
    have := top (w + 1) (by omega)
    have := mono w
    have l : runs.val[w].val.length = f (w + 1) - f w := by rw [e]; simp at lk ⊢; omega
    simp only [if_false, ← l]
    refine passes_all hw h htab _ (lst ▸ parts) (lst ▸ es) _ _ (by omega) fun x hx => ?_
    obtain ⟨q1, q2⟩ := hk.2 (f w + x) (by omega)
    have q2 := q2 trivial
    rw [List.take_of_length_le q1.le, getElem!_pos kept.val _ (by simp at lk; omega)] at q2
    simp only [lst, e, List.getElem_take, List.getElem_drop]
    exact q2
  rintro ⟨made, refused⟩ g
  simp only [and_false, exists_false, if_false, lr] at g
  obtain ⟨(rfl : refused = none), g⟩ := g
  simp only [uncurry_apply_pair, bind_tc_ok, Pingo.branch_ok]
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  obtain ⟨lm, gm⟩ := List.forall₂_iff_get.1 g
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range] at lm gm
  have : rests.all_loop2 ⟨0#usize, made.len⟩ made (alloc.vec.Vec.with_capacity _ i7) ⦃ u => List.Forall₂ (Gave k) (range (16 * k.c.polys)) u.val ⦄ := by
    unfold rests.all_loop2
    refine index_loop _ (fun j (z : Vec (Vec (Vec Longs)) × Vec (Vec Longs)) => z.1.val.length = made.val.length ∧ (∀ x, j ≤ x → z.1.val[x]? = made.val[x]?) ∧
      List.Forall₂ (Gave k) (range (f j)) z.2.val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp [f]⟩ ?_ ?_
    · rintro j it it' ⟨m, u⟩ hj e ⟨l, g1, g2⟩
      dsimp only at l g1 g2
      have hj : j.val < made.val.length := by simpa using hj
      simp only [rests.all_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨z, back, ez, eb⟩
      have := g1 _ le_rfl
      rw [List.getElem?_eq_getElem (l ▸ hj), List.getElem?_eq_getElem hj, Option.some.injEq, ← ez] at this
      have q : List.Forall₂ (Gave k) (range (f (j.val + 1))) (u.val ++ z.val) := by
        rw [← Nat.add_sub_cancel' (mono j.val), List.range_add, ← List.range'_eq_map_range]
        exact List.rel_append g2 (this ▸ gm _ (by omega) hj)
      have := top (j.val + 1) (by omega)
      rw [alloc.vec.Vec.append, dif_pos (by rw [← q.length_eq, List.length_range]; omega)]
      simp only [bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, by simp [eb, l], fun x hx => ?_, by simpa only [alloc.vec.Vec.from_val] using q⟩
      rw [eb, ← g1 x (by omega)]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (by omega)
    · rintro it it' ⟨m, u⟩ e g
      simp only [rests.all_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [← lm, f, Nat.mul_div_cancel _ parts.1] using g.2.2⟩
  step with this as ⟨u, hu⟩
  obtain ⟨lu, gu⟩ := List.forall₂_iff_get.1 hu
  simp only [List.length_range, List.get_eq_getElem, List.getElem_range] at lu gu
  refine ⟨_, rfl, hb _ (epol ▸ a3 b), lu.symm, fun s hs => ?_⟩
  have q := gu s hs (lu ▸ hs)
  rw [← getElem!_pos u.val s (lu ▸ hs)] at q
  have l1 : (u.val[s]!).val.length = k.c.sizes.length := by simpa using congrArg List.length q
  refine ⟨l1, fun x hx => ?_⟩
  have q := congrArg (·[x]?) q
  simp only [List.getElem?_map, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (l1 ▸ hx), Option.map_some, Option.some.injEq] at q
  rw [← getElem!_pos (u.val[s]!).val x (l1 ▸ hx), ← getElem!_pos k.c.sizes x hx] at q
  have l2 := congrArg List.length q
  simp only [List.length_map] at l2
  refine ⟨l2, fun y hy c hc => ?_⟩
  have q := congrArg (fun l => (l[y]?).bind (·[c]?)) q
  simp only [List.getElem?_map, List.getElem?_eq_getElem hy, List.getElem?_eq_getElem (l2 ▸ hy), Option.map_some, Option.bind_some, List.getElem?_range hc, ints] at q
  obtain ⟨b1, b2, b3, b4⟩ := busy_at F h.i.2 (Pingo.Sto.bang_mem hx) (l2 ▸ hy)
  rw [rest_eq h.cls.listed h.i.2 b1 b2 (b3.symm ▸ Pingo.Sto.bang_mem hx), b3, b4, getElem!_pos (k.level _) y (l2 ▸ hy), getElem!_pos _ y hy,
    getElem!_pos _ c (by simpa using hc)]
  rw [List.getElem?_eq_getElem (by simpa using hc)] at q
  exact Option.some.inj q
theorem all_check {a} (ha : IsAll a k) : a.check I s.class w ⦃ r =>
    r = if ∀ S ⊆ Finset.range k.c.N, k.i ∈ S → S.card ∈ k.c.sizes → k.c.Passes S.card (k.rest S) then .Ok () else .Err .Own ⦄ := by
  have F := h.cls.facts
  obtain ⟨p1, p2, m1, m2⟩ := Blk.polys_le F
  have lz : s.class.sizes.val.length = k.c.sizes.length := by simpa [nats] using congrArg List.length h.cls.rows.2
  let B (x y : ℕ) := ¬ k.c.Passes k.c.sizes[x]! (k.rest (k.busy k.c.sizes[x]! y))
  let len (x : ℕ) := (k.level (k.c.N - k.c.sizes[x]!)).length
  have size (x a' b : Usize) (hx : x.val < k.c.sizes.length) (hb : b.val ≤ len x.val) (rest : Slice Ints) (hr : rest.length = k.c.polys) :
      a.check_size s.class x (a', b) rest ⦃ r u => u.length = k.c.polys ∧ if ∃ y, a'.val ≤ y ∧ y < b.val ∧ B x.val y then r = .Err .Own else r = .Ok () ⦄ := by
    unfold rests.All.check_size rests.All.check_size_loop
    refine span_loop stepsSize _ (fun n (u : Slice Ints) => u.length = k.c.polys ∧ ∀ y, a'.val ≤ y → y < n → ¬ B x.val y) _ _ _ _ ⟨hr, fun _ _ _ => by omega⟩ ?_ ?_
    · rintro n it it' u h1 h2 e ⟨l, g⟩
      simp only [rests.All.check_size_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with IsAll.rest hw h ha x n hx (h2.trans_le hb) u l as ⟨y, hy⟩
      step with Pingo.Sto.uget s.class.sizes x (lz ▸ hx) as ⟨z, ez⟩
      have ez : z.val = k.c.sizes[x.val]! := by rw [ez, Pingo.Sto.nats_at h.cls.rows.2 _ hx, getElem!_pos k.c.sizes _ hx]
      step with passes_spec h.cls z y hy as ⟨c, hc⟩
      rw [ez] at hc
      split
      · rename_i t
        exact (spec_ok _).2 (.inl ⟨_, rfl, hy.1, fun x x1 x2 => (Nat.lt_succ_iff_lt_or_eq.1 x2).elim (g x x1) fun e => e ▸ not_not.2 (hc.1 t)⟩)
      · rename_i t
        exact (spec_ok _).2 (.inr ⟨_, rfl, hy.1, (if_pos ⟨_, h1, h2, mt hc.2 t⟩).mpr rfl⟩)
    · rintro it it' u e ⟨l, g⟩
      simp only [rests.All.check_size_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, l, (if_neg fun ⟨x, x1, x2, b⟩ => g x x1 (by omega) b).mpr rfl⟩
  have part (w n : Usize) (h1 : w.val < n.val) (h2 : n.val ≤ 2 ^ 20) : a.check_part s.class w n ⦃ r => if ∃ x < k.c.sizes.length,
      ∃ y, len x * w.val / n.val ≤ y ∧ y < len x * (w.val + 1) / n.val ∧ B x y then r = .Err .Own else ∃ y, r = .Ok y ∧ True ⦄ := by
    unfold rests.All.check_part rests.All.check_part_loop
    step with IsClass.polys h.cls as ⟨polys, ep⟩
    refine spec_bind (room_spec _ _ _ _ (Pingo.Rp.clone_array _ _ fun _ => rfl)) ?_
    rintro _ ⟨z, rfl, hz⟩
    simp only [Pingo.branch_ok, bind_tc_ok]
    refine span_loop stepsSize _ (fun j (u : Z (Vec Ints)) => u.val.val.length = k.c.polys ∧
      ¬ ∃ x < j, ∃ y, len x * w.val / n.val ≤ y ∧ y < len x * (w.val + 1) / n.val ∧ B x y) _ _ _ _ ⟨by simp [hz, ep], by simp⟩ ?_ ?_
    · rintro x it it' u - hx e ⟨l, g⟩
      have hx : x.val < k.c.sizes.length := by rw [← lz]; simpa using hx
      obtain ⟨q1, q2⟩ := ha.slices.2 0 (by omega)
      simp only [rests.All.check_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
        alloc.vec.Vec.index_slice_index, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut]
      step with Pingo.Sto.uget a.slices 0#usize (by have : a.slices.val.length = _ := ha.slices.1; simp; omega) as ⟨v, ev⟩
      step with Pingo.Sto.uget v x (by rw [ev]; exact hx.trans_eq q1.symm) as ⟨b, eb⟩
      have lb : b.val.len.val = len x.val := by rw [eb, ev]; exact (alloc.vec.Vec.len_val _).trans (q2 _ hx).1
      have := F.listed.2.2.2.1 _ (Pingo.Sto.bang_mem hx)
      have small : len x.val ≤ 2 ^ 20 := level_le F (by unfold Class.m; omega)
      refine spec_bind (part_spec hw b.val.len w n (by omega) h1 h2) ?_
      rintro ⟨c, d⟩ ⟨ec, ed, -, hd⟩
      simp only [lb] at ec ed hd
      step with size x c d hx hd u.val.slice l as ⟨r, u', l', hr⟩
      rw [ec, ed] at hr
      split at hr <;> rename_i t <;> subst hr
      · simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
        exact .inr ⟨_, rfl, (if_pos ⟨_, hx, t⟩).mpr rfl⟩
      · simp only [Pingo.branch_ok, bind_tc_ok, spec_ok]
        exact .inl ⟨_, rfl, l', by rw [Nat.exists_lt_succ_right]; exact fun o => o.elim g t⟩
    · rintro it it' u e g
      simp only [rests.All.check_part_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      rw [max_eq_right (by simp), show s.class.sizes.len.val = k.c.sizes.length by simpa using lz] at g
      exact (spec_ok _).2 ⟨_, rfl, (if_neg g.2).mpr (by simp)⟩
  unfold rests.All.check rests.All.check_loop
  refine spec_bind hI fun i _ => ?_
  step with parts_spec i as ⟨n, n1, n2⟩
  step with numbers_spec as ⟨items, ei⟩
  obtain ⟨li, gi⟩ := item_eq ei
  refine spec_bind (each_loop _ (fun w => a.check_part s.class w n) core.default.DefaultUsize _ rfl items (fun _ _ => True)
    (fun w => ∃ x < k.c.sizes.length, ∃ y, len x * w / n.val ≤ y ∧ y < len x * (w + 1) / n.val ∧ B x y) .Own
    (fun _ _ _ _ _ _ e => by simp only [rests.All.check_loop.body, e, bind_tc_ok, uncurry_apply_pair])
    (fun _ _ _ _ _ e => by simp only [rests.All.check_loop.body, e, bind_tc_ok, uncurry_apply_pair]) fun w hw' => ?_) ?_
  · have := part items.val[w] n (by rw [gi]; omega) n2
    rw [gi] at this
    exact spec_mono this fun r g => by convert g
  rintro ⟨all, refused⟩ g
  have : (∃ w < n.val, ∃ x < k.c.sizes.length, ∃ y, len x * w / n.val ≤ y ∧ y < len x * (w + 1) / n.val ∧ B x y) ↔
      ¬ ∀ S ⊆ Finset.range k.c.N, k.i ∈ S → S.card ∈ k.c.sizes → k.c.Passes S.card (k.rest S) := by
    refine ⟨fun ⟨w, hw, x, hx, y⟩ c => ?_, fun c => ?_⟩
    · obtain ⟨y, hy, b⟩ := (some_part n1 (B x)).1 ⟨w, hw, y⟩
      obtain ⟨b1, b2, b3, -⟩ := busy_at F h.i.2 (Pingo.Sto.bang_mem hx) hy
      have := c _ b1 b2 (by rw [b3]; exact Pingo.Sto.bang_mem hx)
      rw [b3] at this
      exact b this
    · push Not at c
      obtain ⟨S, s1, s2, s3, b⟩ := c
      obtain ⟨x, hx, e⟩ := List.getElem_of_mem s3
      rw [← getElem!_pos k.c.sizes x hx] at e
      obtain ⟨y, hy, e'⟩ := busy_onto F.sizes.2.2.1 h.i.2 s1 s2
      obtain ⟨w, hw, z⟩ := (some_part (count := len x) n1 (B x)).2 ⟨y, by simp only [len, e]; exact hy, by simp only [B, e, e']; exact b⟩
      exact ⟨w, hw, x, hx, z⟩
  simp only [uncurry_apply_pair, li, this] at g ⊢
  split at g <;> rename_i c
  · simp only [g, c, if_false, bind_tc_ok, Pingo.branch_err, Pingo.residual_err, spec_ok]
  · simp only [g.1, bind_tc_ok, Pingo.branch_ok, spec_ok]
    rw [if_pos (not_not.1 c)]
end
omit [pingo.Keys] in
theorem programs : Programs := fun x k sid salt i seeds W I w hw hx h1 h2 h3 hi h4 h5 hI => by
  refine spec_mono (source_spec hx sid salt i h1 h2 h3 hi) fun s ⟨h, _⟩ => ⟨fun asked sets ha hl hs => ?_, ?_⟩
  · refine spec_mono (direct_spec hw h hI asked sets ha hl hs seeds ⟨h4, h5⟩) fun r g => ?_
    split <;> rename_i c
    · obtain ⟨d, e, hd⟩ := (if_pos c).mp g
      refine ⟨d, e, hd.totals, fun n S hS => ?_⟩
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hS
      have := IsDirect.get hw sets hl hd (Blk.polys_le hx.facts).2.1 n hn
      rw [getElem!_pos sets _ hn] at this
      exact ⟨spec_mono this.1 fun _ => polysOf_iff.2, spec_mono this.2 fun _ => polysOf_iff.2⟩
    · exact (if_neg c).mp g
  · refine spec_mono (all_spec hw h hI seeds ⟨h4, h5⟩) fun r g => ?_
    split <;> rename_i c
    · obtain ⟨a, e, ha⟩ := (if_pos c).mp g
      refine ⟨a, e, ha.totals, fun n y out size hz idle hy ho => ?_⟩
      obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hz
      obtain ⟨hy', e'⟩ := List.getElem?_eq_some_iff.1 hy
      subst e'
      have F := hx.facts
      have b := F.listed.2.2.2.1 _ (List.getElem_mem hn)
      have := F.sizes
      have l : (k.level (k.c.N - k.c.sizes[n.val])).length ≠ 0 := by
        rw [Held.level, lex_length]; exact (Nat.choose_pos (by omega)).ne'
      have l := (busy_facts F.sizes.2.2.1 hi (size := k.c.sizes[n.val]) (h := 0) (by omega) (by omega)).2.2.2.2
      have := IsAll.rest hw h ha n y hn (by rw [getElem!_pos k.c.sizes _ hn, ← l]; exact hy') out ho
      rw [getElem!_pos k.c.sizes _ hn, Held.busy, getElem!_pos (lex _ _) _ hy'] at this
      exact spec_mono this fun _ => polysOf_iff.2
    · exact (if_neg c).mp g

end Refine.GlazeKeygen
