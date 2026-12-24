import Refine.GlazeKeygen.Proof.Tables
import Refine.GlazeKeygen.Proof.Direct
/-! # The draws that the second program keeps -/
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

namespace Blk
abbrev Shorts := Z (Vec (Std.Array I16 16#usize))
/-- The 16 values of group s of a draw. -/
def row (k : Held) (s x : ℕ) : List ℤ := (range 16).map fun c => k.val x (16 * s + c)
/-- Each group has count places. If fine, its first places hold the draws of L. -/
def Kept (fine : Prop) (v : List Shorts) (k : Held) (count : ℕ) (L : List ℕ) : Prop := v.length = 16 * k.c.polys ∧ ∀ s < 16 * k.c.polys,
  (v[s]!).val.val.length = count ∧ (fine → ((v[s]!).val.val.take L.length).map (ints ·.val) = L.map (row k s))
theorem Kept.imp {f f' v k n L L'} (h : Kept f v k n L) (g : f' → f ∧ L' = L) : Kept f' v k n L' :=
  ⟨h.1, fun s hs => ⟨(h.2 s hs).1, fun c => (g c).2 ▸ (h.2 s hs).2 (g c).1⟩⟩
theorem levels_le {k : Held} (F : Facts k.c) : k.levels.length ≤ 2 ^ 24 := by
  have : ∀ n ≤ k.c.m, ((range n).flatMap k.level).length ≤ n * 2 ^ 20 := fun n hn => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := level_le F (show n < k.c.m by omega)
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]; omega
  have a := this _ le_rfl
  have := F.sizes.2.2.2.1
  rw [Held.levels]; omega
theorem flat_succ {α : Type} (U : ℕ → List α) (n : ℕ) : (range (n + 1)).flatMap U = (range n).flatMap U ++ U n := by simp [List.range_succ]
theorem flat_le {α : Type} (U : ℕ → List α) {a b : ℕ} (h : a ≤ b) : ((range a).flatMap U).length ≤ ((range b).flatMap U).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [flat_succ, List.length_append]; omega
theorem side16 : rests.SIDE = 16#usize := by simp [rests.SIDE]

theorem shorten_spec (hw : Words64) {k : Held} (polys s : Usize) (ep : polys.val = k.c.polys) (hp : k.c.polys ≤ 15) (hs : s.val < 16 * k.c.polys) (drawn : Slice Short)
    (B : List ℕ) (hl : B.length ≤ 16) (ld : drawn.length = 16 * k.c.polys)
    (hd : ∀ n < B.length, ∀ e < 256 * k.c.polys, (at' drawn.val (256 * k.c.polys * n + e)).val = k.val B[n]! e) (hb : ∀ w ∈ B, ∀ e, |k.val w e| < 2 ^ 13)
    (v : Slice (Std.Array I16 16#usize)) (lv : v.length = B.length) : rests.shorten polys s drawn v ⦃ r => r.val.map (ints ·.val) = B.map (row k s.val) ⦄ := by
  unfold rests.shorten rests.shorten_loop0
  refine index_loop _ (fun n (r : Slice (Std.Array I16 16#usize)) => r.val.length = B.length ∧ ∀ x < n, ∀ c < 16, ((r.val[x]!).val[c]!).val = k.val B[x]! (16 * s.val + c))
    _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro x it it' r hx e ⟨l, g⟩
    have hx : x.val < B.length := by rw [← lv]; simpa using hx
    simp only [rests.shorten_loop0.body, e, bind_tc_ok, uncurry_apply_pair, side16]
    refine spec_bind (Pₘ := fun u : Slice (Std.Array I16 16#usize) => u.val.length = B.length ∧ (∀ y, y ≠ x.val → u.val[y]! = r.val[y]!) ∧
      ∀ c < 16, ((u.val[x.val]!).val[c]!).val = k.val B[x.val]! (16 * s.val + c)) ?_ fun u ⟨a, b, c⟩ => (spec_ok _).2 ⟨_, rfl, a, fun y hy => by
        by_cases d : y = x.val
        · exact d ▸ c
        · rw [b y d]; exact g y (by omega)⟩
    unfold rests.shorten_loop0_loop0
    refine index_loop _ (fun n (u : Slice (Std.Array I16 16#usize)) => u.val.length = B.length ∧ (∀ y, y ≠ x.val → u.val[y]! = r.val[y]!) ∧
      ∀ c < n, ((u.val[x.val]!).val[c]!).val = k.val B[x.val]! (16 * s.val + c)) _ _ _ _ (by simp) ⟨l, fun _ _ => rfl, by simp⟩ ?_ ?_
    · rintro c it it' u hc e ⟨l', e1, e2⟩
      have hc : c.val < 16 := hc
      have : k.c.polys * x.val ≤ k.c.polys * 15 := Nat.mul_le_mul_left _ (by omega)
      simp only [rests.shorten_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, side16, lift]
      step with mul_ok hw polys x (k.c.polys * x.val) (by rw [ep]) (by omega) as ⟨i, ei⟩
      step with mul_ok hw s 16#usize (s.val * 16) rfl (by omega) as ⟨i1, e1'⟩
      step as ⟨i2, e2'⟩
      step with add_ok hw i i2 (k.c.polys * x.val + s.val * 16 / 256) (by rw [ei, e2', e1']) (by omega) as ⟨i3, e3⟩
      step with mul_ok hw s 16#usize (s.val * 16) rfl (by omega) as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step with add_ok hw i5 c (s.val * 16 % 256 + c.val) (by rw [e5, e4]) (by omega) as ⟨i6, e6⟩
      step with sget drawn i3 (by simp at ld; omega) as ⟨a, ea⟩
      step with aget a i6 (by simp; omega) as ⟨y, ey⟩
      have ey : y.val = k.val B[x.val]! (16 * s.val + c.val) := by
        rw [← hd _ hx _ (by omega), ey, ea, ← at_cell _ (by omega), e3, e6, mul_assoc]; congr 2; omega
      have lu : x.val < u.val.length := by omega
      step as ⟨o, back, eo, eb⟩
      step as ⟨o', eo'⟩
      refine ⟨_, rfl, by simp [eb, l'], fun z hz => by rw [eb, Slice.set_val_eq, bang_set _ _ _ _ lu, if_neg hz, e1 z hz], fun d hd => ?_⟩
      rw [eb, Slice.set_val_eq, bang_set _ _ _ _ lu, if_pos rfl, eo', Array.set_val_eq, bang_set _ _ _ _ (by simpa using hc)]
      split
      · subst d
        have := abs_lt.1 (hb _ (Pingo.Sto.bang_mem hx) (16 * s.val + c.val))
        rw [IScalar.cast_val_eq, ey, show min IScalarTy.I16.numBits IScalarTy.I32.numBits = 16 from rfl]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      · rw [eo, ← getElem!_pos u.val _ lu]; exact e2 d (by omega)
    · rintro it it' u e g
      simp only [rests.shorten_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  · rintro it it' r e ⟨l, g⟩
    simp only [rests.shorten_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine List.ext_getElem (by simp [l]) fun x p1 p2 => List.ext_getElem (by simp [ints, row]) fun c p3 p4 => ?_
    have p1 : x < r.val.length := by simpa using p1
    have p4 : c < 16 := by simpa [row] using p4
    have := g x (by simpa [lv, l] using p1) c p4
    rw [getElem!_pos r.val x p1, getElem!_pos _ c (by simpa using p4), getElem!_pos B x (by omega)] at this
    simpa [ints, row] using this
theorem keep_spec (hw : Words64) {k : Held} (polys : Usize) (ep : polys.val = k.c.polys) (hp : k.c.polys ≤ 15) (drawn : Slice Short)
    (B : List ℕ) (hl : B.length ≤ 16) (ld : drawn.length = 16 * k.c.polys)
    (hd : ∀ n < B.length, ∀ e < 256 * k.c.polys, (at' drawn.val (256 * k.c.polys * n + e)).val = k.val B[n]! e) (hb : ∀ w ∈ B, ∀ e, |k.val w e| < 2 ^ 13)
    {fine count L} (kept : Slice Shorts) (h : Kept fine kept.val k count L) (a b : Usize) (ha : a.val = L.length) (hb' : b.val = L.length + B.length)
    (hc : b.val ≤ count) : rests.keep polys drawn kept a b ⦃ r => Kept fine r.val k count (L ++ B) ⦄ := by
  unfold rests.keep rests.keep_loop
  refine index_loop _ (fun n (r : Slice Shorts) => r.val.length = 16 * k.c.polys ∧ ∀ s < 16 * k.c.polys, (r.val[s]!).val.val.length = count ∧
    (fine → let M := if s < n then L ++ B else L; ((r.val[s]!).val.val.take M.length).map (ints ·.val) = M.map (row k s))) _ _ _ _ (by simp) (by simpa [Kept] using h) ?_ ?_
  · rintro s it it' r hs e ⟨l, g⟩
    have hs : s.val < 16 * k.c.polys := by rw [← h.1]; simpa using hs
    have ls : s.val < r.val.length := by omega
    simp only [rests.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨z, back, ez, eb⟩
    rw [← getElem!_pos r.val _ ls] at ez
    obtain ⟨g1, g2⟩ := ez ▸ g _ hs
    step as ⟨u, back', a1, a2, a3⟩
    step with shorten_spec hw polys s ep hp hs drawn B hl ld hd hb u (by omega) as ⟨u', hu⟩
    have lu : u'.val.length = B.length := by simpa using congrArg List.length hu
    refine ⟨_, rfl, by simp [eb, l], fun t ht => ?_⟩
    rw [eb, Slice.set_val_eq, bang_set _ _ _ _ ls]
    split
    · subst t
      dsimp only
      rw [a3, put_val]
      refine ⟨by rw [List.length_setSlice!, g1], fun c => ?_⟩
      have := g2 c
      rw [if_neg (lt_irrefl _)] at this
      rw [if_pos (Nat.lt_succ_self _), Pingo.Four.setSlice_fit _ _ _ (by omega), List.take_left' (by simp; omega), List.map_append, List.map_append, ha, this, hu]
    · rename_i c
      simpa only [show t < s.val + 1 ↔ t < s.val by omega] using g t ht
  · rintro it it' r e ⟨l, g⟩
    simp only [rests.keep_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine ⟨l, fun s hs => ⟨(g s hs).1, fun c => ?_⟩⟩
    have := (g s hs).2 c
    rwa [if_pos (by rw [← h.1] at hs; simpa using hs)] at this

variable [pingo.Keys] (hw : Words64) {s} {k : Held} (h : IsSource s k) {p} (hp : IsPlan p k) (seeds : Slice U8) (hd : Seeded seeds.val k)
include hw h hp hd
theorem kept_level_spec (a w : Usize) (ha : a.val < k.c.m) (h1 : w.val < p.parts.val) {x L} (hx : IsWorker x k L) {fine count M} (kept : Slice Shorts)
    (hk : Kept fine kept.val k count M) (next : Usize) (hn : next.val = M.length) (hc : M.length + (k.cut p.parts.val w.val a.val).length ≤ count) (hc' : count ≤ 2 ^ 24) :
    rests.kept_level s seeds p a w x kept next ⦃ r y v => let C := k.cut p.parts.val w.val a.val
      if k.Fine C then r = .Ok () ∧ IsWorker y k (L ++ C) ∧ Kept fine v.val k count (M ++ C) else r = .Err .Own ∧ Kept False v.val k count [] ⦄ := by
  have F := h.cls.facts
  unfold rests.kept_level rests.kept_level_loop
  step with plan_sets hw h hp a w ha h1 as ⟨S, eS⟩
  have sub := eS ▸ cut_sub k p.parts.val w.val a.val
  rw [← eS] at hc ⊢
  have ls : M.length + S.val.length ≤ count := by simpa [nats] using hc
  simp only [batch16]
  step as ⟨n, en⟩
  refine span_loop stepsSize _ (fun j (y : rests.Worker × Slice Shorts) => k.Fine ((nats S.val).take (16 * j)) ∧ IsWorker y.1 k (L ++ (nats S.val).take (16 * j)) ∧
    Kept fine y.2.val k count (M ++ (nats S.val).take (16 * j))) _ _ _ _ ⟨by simp [Held.Fine], by simpa using hx, by simpa using hk⟩ ?_ ?_
  · rintro j it it' ⟨y, v⟩ - hj e ⟨g1, g2, g3⟩
    have hj : 16 * j.val < S.val.length := by simp at en; omega
    simp only [rests.kept_level_loop.body, e, bind_tc_ok, uncurry_apply_pair, batch16, deref_eq]
    step with mul_ok hw 16#usize j (16 * j.val) rfl (by omega) as ⟨i, ei⟩
    step with add_ok hw j 1#usize (j.val + 1) rfl (by omega) as ⟨i2, e2⟩
    step with mul_ok hw 16#usize i2 (16 * (j.val + 1)) (by rw [e2]; rfl) (by omega) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have e4 := min_val _ _ _ e4
    simp only [Slice.len_val, Slice.length, e3] at e4
    step as ⟨b, eb, lb⟩
    obtain ⟨b1, b2⟩ := batch_eq S.val b.val j.val _ _ ei e4 eb
    have mem (w) (hw : w ∈ nats b.val) : w ∈ nats S.val := List.mem_of_mem_drop (List.mem_of_mem_take (b1 ▸ hw))
    have l16 : b.length ≤ 16 := by omega
    have ln : (nats b.val).length = b.length := by simp [nats]
    step with worker_draw hw h hp g2 seeds hd p.factors.slice rfl a ha b (fun w hw => sub.subset (mem w hw)) l16 as ⟨r, y', hr⟩
    split at hr
    · rename_i c
      obtain ⟨rfl, r2, r3⟩ := hr
      simp only [Pingo.branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with IsClass.polys h.cls as ⟨polys, ep⟩
      step with add_ok hw next i (M.length + 16 * j.val) (by omega) (by omega) as ⟨i5, e5⟩
      step with add_ok hw next i4 (M.length + i4.val) (by omega) (by omega) as ⟨i6, e6⟩
      have lt : (M ++ (nats S.val).take (16 * j.val)).length = M.length + 16 * j.val := by simp [nats]; omega
      step with keep_spec hw polys ep (Blk.polys_le F).2.1 y'.batch.val.slice (nats b.val) (ln ▸ l16) r2.room.1 (ln ▸ r3)
        (fun w hw => val_lt h.cls.listed h.i.2 (List.mem_flatMap.2 ⟨_, List.mem_range.2 ha, sub.subset (mem w hw)⟩)) v g3 i5 i6 (by omega) (by omega) (by omega) as ⟨v', hv⟩
      exact .inl ⟨_, rfl, by rw [b2]; exact fine_append.2 ⟨g1, c⟩, by rwa [b2, ← List.append_assoc], by rwa [b2, ← List.append_assoc]⟩
    · rename_i c
      subst hr
      simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, (if_neg fun g => c fun w hw => g w (mem w hw)).mpr ⟨rfl, g3.imp False.elim⟩⟩
  · rintro it it' ⟨y, v⟩ e g
    simp only [rests.kept_level_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [nats] at en ⊢; omega)] at g
    exact ⟨_, rfl, (if_pos g.1).mpr ⟨rfl, g.2⟩⟩
theorem kept_part_spec (w : Usize) (h1 : w.val < p.parts.val) {fine count M} (kept : Slice Shorts) (hk : Kept fine kept.val k count M) (start : Usize)
    (hn : start.val = M.length) (hc : M.length + (k.upTo p.parts.val w.val k.c.m).length ≤ count) (hc' : count ≤ 2 ^ 24) :
    rests.kept_part s seeds p w kept start ⦃ r v => let U := k.upTo p.parts.val w.val k.c.m
      if k.Fine U then ∃ t, r = .Ok t ∧ Summed t k U 1 ∧ Kept fine v.val k count (M ++ U) else r = .Err .Own ∧ Kept False v.val k count [] ⦄ := by
  have lm : p.levels.len.val = k.c.m := by simpa using congrArg List.length hp.levels
  unfold rests.kept_part rests.kept_part_loop
  step with worker_new hw h as ⟨x, r, er, hx⟩
  simp only [er, Pingo.branch_ok, bind_tc_ok]
  refine span_loop stepsSize _ (fun a (z : Slice Shorts × rests.Worker × Usize) => let U := k.upTo p.parts.val w.val a
    k.Fine U ∧ Kept fine z.1.val k count (M ++ U) ∧ IsWorker z.2.1 k U ∧ z.2.2.val = (M ++ U).length) _ _ _ _
    ⟨by simp [Held.Fine, Held.upTo], by simpa [Held.upTo] using hk, hx, by simpa [Held.upTo] using hn⟩ ?_ ?_
  · rintro a it it' ⟨v, x, n⟩ - ha e ⟨g1, g2, g3, g4⟩
    rw [lm] at ha
    have le := flat_le (k.cut p.parts.val w.val) (show a.val + 1 ≤ k.c.m from ha)
    rw [flat_succ, List.length_append] at le
    have le : (M ++ k.upTo p.parts.val w.val a.val).length + (k.cut p.parts.val w.val a.val).length ≤ count := by
      rw [List.length_append]; unfold Held.upTo at hc ⊢; omega
    simp only [rests.kept_part_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with kept_level_spec hw h hp seeds hd a w ha h1 g3 v g2 n g4 le hc' as ⟨r, x', v', hr⟩
    split at hr
    · rename_i c
      obtain ⟨rfl, r2, r3⟩ := hr
      simp only [Pingo.branch_ok, bind_tc_ok]
      step with plan_sets hw h hp a w ha h1 as ⟨S, eS⟩
      have lS : S.len.val = (k.cut p.parts.val w.val a.val).length := by rw [← eS]; simp [nats]
      have g4 : n.val = _ := g4
      step with add_ok hw n S.len ((M ++ k.upTo p.parts.val w.val a.val).length + (k.cut p.parts.val w.val a.val).length) (by omega) (by omega) as ⟨n', en⟩
      refine .inl ⟨_, rfl, ?_⟩
      simp only [upTo_succ, ← List.append_assoc]
      exact ⟨fine_append.2 ⟨g1, c⟩, r3, r2, en.trans List.length_append.symm⟩
    · rename_i c
      obtain ⟨rfl, r2⟩ := hr
      simp only [Pingo.branch_err, Pingo.residual_err, bind_tc_ok, spec_ok]
      exact .inr ⟨_, rfl, (if_neg fun g => c (fine_upTo g ha)).mpr ⟨rfl, r2⟩⟩
  · rintro it it' ⟨v, x, n⟩ e g
    simp only [rests.kept_part_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [lm, max_eq_right (by simp)] at g
    exact ⟨_, rfl, (if_pos g.1).mpr ⟨_, rfl, g.2.2.1.totals, g.2.1⟩⟩
theorem keep_all_spec {W} (I : Workers W) (w : W) (starts : Slice Usize) (U : ℕ → List ℕ) (hU : U = fun w => k.upTo p.parts.val w k.c.m)
    (hs : nats starts.val = (range p.parts.val).map fun w => ((range w).map fun v => (U v).length).sum) (kept : Slice Shorts)
    (hk : Kept True kept.val k ((range p.parts.val).flatMap U).length []) : rests.keep_all I s seeds p starts kept w ⦃ r v =>
      if k.Good then ∃ all, r = .Ok all ∧ List.Forall₂ (fun w t => Summed t k (U w) 1) (range p.parts.val) all.val ∧
        Kept True v.val k ((range p.parts.val).flatMap U).length ((range p.parts.val).flatMap U) else r = .Err .Own ⦄ := by
  have F := h.cls.facts
  have big : ((range p.parts.val).flatMap U).length ≤ 2 ^ 24 := by rw [hU, (cover k hp.parts.1).length_eq]; exact levels_le F
  obtain ⟨ls, gs⟩ := Tb.map_at (show starts.val.map (·.val) = _ from hs)
  have := hp.parts
  have := Pingo.Words64.max hw
  unfold rests.keep_all rests.keep_all_loop
  step with numbers_spec as ⟨items, ei⟩
  obtain ⟨li, gi⟩ := item_eq ei
  refine spec_bind (index_loop _ (fun j (z : Slice Shorts × Vec Usize × Vec rests.Totals × Option Abort) => z.2.1.val.length = p.parts.val ∧
    (∀ w, j ≤ w → z.2.1.val[w]? = items.val[w]?) ∧ z.2.2.1.val.length ≤ j ∧ Kept (¬ ∃ w < j, ¬ k.Fine (U w)) z.1.val k ((range p.parts.val).flatMap U).length ((range j).flatMap U) ∧
    if ∃ w < j, ¬ k.Fine (U w) then z.2.2.2 = some .Own else z.2.2.2 = none ∧ List.Forall₂ (fun w t => Summed t k (U w) 1) (range j) z.2.2.1.val)
    (fun z : Slice Shorts × Vec rests.Totals × Option Abort => if k.Good then z.2.2 = none ∧ List.Forall₂ (fun w t => Summed t k (U w) 1) (range p.parts.val) z.2.1.val ∧
      Kept True z.1.val k ((range p.parts.val).flatMap U).length ((range p.parts.val).flatMap U) else z.2.2 = some .Own) _ _ _ (by simp) (by simpa [li] using hk) ?_ ?_) ?_
  · rintro j it it' ⟨v, x, all, refused⟩ hj e ⟨h1, h2, h3, h4, h5⟩
    have hj : j.val < p.parts.val := by simpa [li] using hj
    dsimp only at h1 h2 h3 h4 h5
    simp only [rests.keep_all_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨y, back, ey, eb⟩
    have ey : y.val = j.val := by
      have := h2 _ le_rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      rw [ey, Option.some.inj this, gi]
    simp only [core.mem.take, core.default.DefaultUsize, bind_tc_ok, uncurry_apply_pair]
    step with sget starts y (by omega) as ⟨b, eb'⟩
    have le := flat_le U (show j.val + 1 ≤ _ from hj)
    rw [flat_succ, List.length_append] at le
    step with kept_part_spec hw h hp seeds hd y (ey ▸ hj) v h4 b (by rw [eb', ey, List.length_flatMap]; exact gs _ hj) (by rw [ey]; rw [hU] at le ⊢; exact le) big as ⟨r, v', hr⟩
    rw [ey, show k.upTo p.parts.val j.val k.c.m = U j.val by rw [hU]] at hr
    have keep (z : Usize) (w) (hw : j.val + 1 ≤ w) : (back z).val[w]? = items.val[w]? := by
      rw [eb, ← h2 w (by omega)]; simp only [alloc.vec.Vec.set_val_eq]; exact List.getElem?_set_ne (by omega)
    have len (z : Usize) : (back z).val.length = p.parts.val := by simp [eb, h1]
    split at hr
    · rename_i c
      obtain ⟨t, rfl, q, r3⟩ := hr
      simp only [rests.noted, bind_assoc, bind_tc_ok, uncurry_apply_pair]
      step as ⟨all', ea⟩
      have : (∃ w < j.val + 1, ¬ k.Fine (U w)) ↔ ∃ w < j.val, ¬ k.Fine (U w) := by rw [Nat.exists_lt_succ_right]; simp [c]
      refine ⟨_, rfl, len _, keep _, by simp [ea]; omega, by rwa [this, flat_succ], ?_⟩
      simp only [this]
      split
      · rename_i c; rwa [if_pos c] at h5
      · rename_i c
        rw [if_neg c] at h5
        exact ⟨h5.1, by rw [ea, List.range_succ]; exact List.rel_append h5.2 (.cons q .nil)⟩
    · rename_i c
      obtain ⟨rfl, r2⟩ := hr
      have : ∃ w < j.val + 1, ¬ k.Fine (U w) := ⟨_, Nat.lt_succ_self _, c⟩
      simp only [rests.noted, lift, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, len _, keep _, by dsimp only; omega, r2.imp fun d => (d this).elim, ?_⟩
      rw [if_pos this]
      split at h5
      · rw [h5]; rfl
      · rw [h5.1]; rfl
  · rintro it it' ⟨v, x, all, refused⟩ e ⟨-, -, -, h4, h5⟩
    simp only [rests.keep_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    have f := fine_parts F h.i.2 hp.parts.1
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, li, hU, f] at h4 h5
    subst hU
    split <;> rename_i c
    · rw [if_neg (not_not.2 c)] at h5; exact ⟨h5.1, h5.2, h4.imp fun _ => ⟨not_not.2 c, rfl⟩⟩
    · rwa [if_pos c] at h5
  · rintro ⟨v, all, refused⟩ g
    split at g <;> rename_i c
    · obtain ⟨(rfl : refused = none), g⟩ := g
      exact (spec_ok _).2 ((if_pos c).mpr ⟨_, rfl, g⟩)
    · obtain rfl : refused = some .Own := g
      exact (spec_ok _).2 ((if_neg c).mpr rfl)
end Blk

end Refine.GlazeKeygen
