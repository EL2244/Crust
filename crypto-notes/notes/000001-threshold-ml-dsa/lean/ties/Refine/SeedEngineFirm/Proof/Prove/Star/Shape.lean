import Refine.SeedEngineFirm.Proof.Prove.Star.Base
/-! # Sizes, sums and values of stars -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove.Stars
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Polys Refine.SeedEngine.Polys.Ring
open Finset hiding fold
variable {α β γ : Type} {m : ℕ}

theorem map_rel {r : α → β → Prop} {l : List α} {k : List β} (h : List.Forall₂ r l k) {f : α → γ} {g : β → γ} (e : ∀ a b, r a b → f a = g b) :
    l.map f = k.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp [e _ _ h, ih]
theorem map_eq_map (f : α → β) (l k : List α) :
    l.map f = k.map f ↔ l.length = k.length ∧ ∀ j < l.length, l[j]?.map f = k[j]?.map f := by
  refine ⟨fun e => ⟨by simpa using congrArg List.length e, fun j _ => by simpa using congrArg (·[j]?) e⟩, fun ⟨e, h⟩ => ?_⟩
  refine List.ext_getElem? fun j => ?_
  by_cases c : j < l.length
  · simpa using h j c
  · rw [List.getElem?_eq_none (by simpa using c), List.getElem?_eq_none (by simp; omega)]
theorem zip_getD {R : Type} [CommRing R] {x y : List R} (e : x.length = y.length) (i : ℕ) :
    (List.zipWith (· + ·) x y).getD i 0 = x.getD i 0 + y.getD i 0 := by
  by_cases c : i < x.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem c, List.getElem?_eq_getElem (e ▸ c)]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), add_zero]

theorem add_words_spec {x y} (a b : Slice U64) (ha : Points m a.val x) (hb : Points m b.val y) (e : x.length = y.length) :
    check.prove.add_words a b ⦃ r => Points m r.val (.zipWith (· + ·) x y) ⦄ := by
  unfold check.prove.add_words check.prove.add_words_loop
  have l1 := ha.1
  have l2 := e ▸ hb.1
  have l3 : (List.zipWith (· + ·) x y).length = x.length := by simp [e]
  refine spec_mono (put_loop (w64 (Lam 17)) (·.val) _ 0 (fun i => rd (w64 _) a.val i + rd (w64 _) b.val i) _ _ a (by simp) (by simp) ?_ ?_)
    fun r h => points_of (by rw [h.1, l1, l3]) fun i hi => ?_
  · intro i it it' t _ hi nx lt ht
    have hi : i.val < a.val.length := by simpa using hi
    simp only [check.prove.add_words_loop.body, nx, bind_tc_ok]
    refine spec_bind (slice_at t i (by omega)) fun u hu => spec_bind (slice_at b i (by omega)) fun v hv => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (slice_put t i _ (by omega)) fun r hr => (spec_ok _).2 ⟨_, _, rfl, by simpa using hr, ?_⟩
    rw [w64_add (two_pow_L (by omega)), ← ht _ (.inr (by omega)), hu.rd, hv.rd]
  · intro it it' t nx
    simp only [check.prove.add_words_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [l3] at hi ⊢
    rw [zip_getD e, ← ha.lane hi, ← hb.lane (e ▸ hi), ← e, laneAt, laneAt, laneAt, ← sm_add]
    exact sm_congr fun c hc => by rw [h.2, if_pos (by have := place_lt hc hi; simp; omega)]; rfl

theorem _root_.Refine.SeedEngineFirm.Prove.IsStar.shape {s : check.prove.Star} {y : Star} (h : IsStar s y) :
    (y.m * y.lin.length, y.lefts.map (fun a => (a.1, a.2.1, y.m * a.2.2.length)), y.rights.map (y.m * ·.length)) =
      (s.lin.val.length, s.lefts.val.map (fun a => (a.1.val, a.2.1.val, a.2.2.val.length)), s.rights.val.map (·.val.length)) := by
  rw [h.2.1.1, map_rel h.2.2.1 (g := fun a => (a.1, a.2.1, y.m * a.2.2.length)) fun a b k => by rw [k.1, k.2.1, k.2.2.1],
    map_rel h.2.2.2 (g := (y.m * ·.length)) fun a b k => k.1]

theorem like_lefts (v u : alloc.vec.Vec (Usize × Usize × alloc.vec.Vec U64)) (n : Usize) (hv : n.val ≤ v.val.length) (hu : n.val ≤ u.val.length)
    (good : Bool) : check.prove.Star.like_loop0 ⟨0#usize, n⟩ v u good ⦃ r => r = true ↔ good = true ∧ ∀ j < n.val,
      v.val[j]?.map (fun a => (a.1.val, a.2.1.val, a.2.2.val.length)) = u.val[j]?.map fun a => (a.1.val, a.2.1.val, a.2.2.val.length) ⦄ := by
  unfold check.prove.Star.like_loop0
  refine spec_mono (all_loop _ (fun j => v.val[j]?.map (fun a => (a.1.val, a.2.1.val, a.2.2.val.length)) =
    u.val[j]?.map fun a => (a.1.val, a.2.1.val, a.2.2.val.length)) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro i it it' x _ hi nx
    simp only [check.prove.Star.like_loop0.body, nx, bind_tc_ok]
    refine spec_bind (vec_at v i (by omega)) ?_
    rintro ⟨a, b, c⟩ ha
    refine spec_bind (vec_at u i (by omega)) ?_
    rintro ⟨a', b', c'⟩ ha'
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show v.val[i.val]? = _ from ha, show u.val[i.val]? = _ from ha']
    simp [nums.2.2.2.2.1, and_assoc]
  · intro it it' x nx
    simp only [check.prove.Star.like_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem like_rights (v u : alloc.vec.Vec (alloc.vec.Vec U64)) (n : Usize) (hv : n.val ≤ v.val.length) (hu : n.val ≤ u.val.length)
    (good : Bool) : check.prove.Star.like_loop1 ⟨0#usize, n⟩ v u good ⦃ r => r = true ↔ good = true ∧ ∀ j < n.val,
      v.val[j]?.map (·.val.length) = u.val[j]?.map (·.val.length) ⦄ := by
  unfold check.prove.Star.like_loop1
  refine spec_mono (all_loop _ (fun j => v.val[j]?.map (·.val.length) = u.val[j]?.map (·.val.length)) _ _ _ (by simp) ?_ ?_)
    fun r h => by simpa using h
  · intro i it it' x _ hi nx
    simp only [check.prove.Star.like_loop1.body, nx, bind_tc_ok]
    refine spec_bind (vec_at v i (by omega)) fun a ha => spec_bind (vec_at u i (by omega)) fun a' ha' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show v.val[i.val]? = _ from ha, show u.val[i.val]? = _ from ha']
    simp [nums.2.2.2.2.1]
  · intro it it' x nx
    simp only [check.prove.Star.like_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl

variable (W : Words64) {s : check.prove.Star} {y : Star} (h : IsStar s y) (fine : y.Ok)
  (hs : y.lin.length + y.rights.flatten.length + (y.lefts.map (·.2.2.length)).sum < cap)
include W h fine hs
theorem _root_.Refine.SeedEngineFirm.Prove.star_products : check.prove.Star.products s ⦃ r => r.val = y.rights.flatten.length ⦄ := by
  obtain ⟨em, m2, -⟩ := small_facts h.1
  unfold check.prove.Star.products check.prove.Star.products_loop
  refine rel_loop h.2.2.2 _ (fun pre (o : Usize) => o.val = pre.flatten.length) _ _ (by simp) _ (by simp) ?_ ?_
  · intro i it it' o a b pre rest e _ ha hr nx ho
    simp only [check.prove.Star.products_loop.body, nx, bind_tc_ok]
    refine vec_then ha (spec_bind (div_ok _ _ (by omega)) fun d ed => ?_)
    rw [vec_len_val, em, hr.div (by omega)] at ed
    rw [e, cap] at hs
    refine spec_bind (add_ok W _ _ (by simp at hs ho; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, by simp at ho ⊢; omega⟩
  · intro it it' o nx ho
    simp only [check.prove.Star.products_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem _root_.Refine.SeedEngineFirm.Prove.star_like {s' y'} (h' : IsStar s' y') : check.prove.Star.like s s' ⦃ r => (r = true ↔
    (y.m * y.lin.length, y.lefts.map (fun a => (a.1, a.2.1, y.m * a.2.2.length)), y.rights.map (y.m * ·.length)) =
    (y'.m * y'.lin.length, y'.lefts.map (fun a => (a.1, a.2.1, y'.m * a.2.2.length)), y'.rights.map (y'.m * ·.length))) ⦄ := by
  rw [h.shape, h'.shape]
  simp only [Prod.mk.injEq, map_eq_map]
  unfold check.prove.Star.like
  dsimp only
  split
  · next c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, nums.2.2.2.2.1, vec_len_val] at c
    simp only [bind_tc_ok]
    refine spec_bind (like_lefts _ _ _ (by simp) (by simp [c.1.2]) _) fun g hg => ?_
    cases g
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      exact spec_mono (like_rights _ _ _ (by simp) (by simp) _) fun r hr => by
        simp only [Bool.false_eq_true, false_and, iff_false, true_and, false_iff, vec_len_val] at hg hr
        exact iff_of_false hr fun k => hg k.2.1.2
    · simp only [if_true, bind_tc_ok]
      exact spec_mono (like_rights _ _ _ (by simp) (by simp [c.2]) _) fun r hr => by
        simp only [true_and, true_iff, vec_len_val] at hg hr
        rw [hr]; exact ⟨fun k => ⟨c.1.1, ⟨c.1.2, hg⟩, c.2, k⟩, fun k => k.2.2.2⟩
  · next c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, nums.2.2.2.2.1, vec_len_val] at c
    simp only [bind_tc_ok]
    refine spec_bind (like_lefts _ _ _ (by simp) (by simp) _) fun g hg => ?_
    obtain rfl : g = false := by simpa using hg
    simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    exact spec_mono (like_rights _ _ _ (by simp) (by simp) _) fun r hr => by
      simp only [Bool.false_eq_true, false_and, iff_false] at hr
      exact iff_of_false hr fun k => c ⟨⟨k.1, k.2.1.1⟩, k.2.2.1⟩

theorem _root_.Refine.SeedEngineFirm.Prove.star_add {s' y'} (h' : IsStar s' y') (em : y.m = y'.m) (e : (y.lin.length, y.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)), y.rights.map (·.length)) =
    (y'.lin.length, y'.lefts.map (fun a => (a.1, a.2.1, a.2.2.length)), y'.rights.map (·.length))) :
    check.prove.Star.add s s' ⦃ r => IsStar r (y.add y') ⦄ := by
  simp only [Prod.mk.injEq, map_eq_map] at e
  obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := e
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨-, b2, b3, b4⟩ := h'
  rw [← em] at b2 b3 b4
  have := a3.length_eq
  have := a4.length_eq
  unfold check.prove.Star.add check.prove.Star.add_loop0 check.prove.Star.add_loop1
  refine spec_bind (lend_vec _) ?_
  rintro ⟨t, back⟩ ⟨ht, hback⟩
  refine spec_bind (add_words_spec t _ (ht ▸ a2) (by simpa using b2) e1) fun lin hlin => ?_
  refine spec_bind (swap_loop (·.val) _ (fun j v => ∀ b, At (y.add y').lefts j b → v.1.val = b.1 ∧ v.2.1.val = b.2.1 ∧ Points y.m v.2.2.val b.2.2)
    _ _ (by simp) ?_ ?_) fun lefts hl => spec_bind (swap_loop (·.val) _ (fun j v => ∀ b, At (y.add y').rights j b → Points y.m v.val b)
    _ _ (by simp) ?_ ?_) fun rights hr => (spec_ok _).2 ⟨a1, (hback lin).symm ▸ hlin,
      rel_of_at (by simp [Star.add, hl.1]; omega) fun i a b ha hb => hl.2 i a ha b hb,
      rel_of_at (by simp [Star.add, hr.1]; omega) fun i a b ha hb => hr.2 i a ha b hb⟩
  · rintro i it it' x ⟨a, b, c⟩ nx hx h0
    obtain ⟨p, hp, k⟩ := rel_at a3 h0
    have hq := at_get (l := y'.lefts) (e2 ▸ At.lt hp)
    obtain ⟨⟨a', b', c'⟩, hc, k'⟩ := rel_at b3.flip hq
    have q := e3 _ (At.lt hp)
    rw [show y.lefts[i.val]? = _ from hp, show y'.lefts[i.val]? = _ from hq] at q
    simp only [check.prove.Star.add_loop0.body, nx, bind_tc_ok]
    refine spec_bind (vec_lend x i (At.lt hx)) ?_
    rintro ⟨u, put⟩ ⟨hu, hput⟩
    obtain rfl := At.eq hu hx
    refine spec_bind (lend_vec _) ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    simp only [vec_got hc, bind_tc_ok]
    refine spec_bind (add_words_spec t _ (ht ▸ k.2.2) (by simpa using k'.2.2) (by simp at q; exact q.2.2)) fun r hr =>
      (spec_ok _).2 ⟨_, _, rfl, hput _, fun z hz => ?_⟩
    unfold At at hz hp hq
    simp only [Star.add, List.getElem?_zipWith, hp, hq, Option.some.injEq] at hz
    subst hz
    exact ⟨k.1, k.2.1, (hback r).symm ▸ hr⟩
  · intro it it' x nx
    simp only [check.prove.Star.add_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rintro i it it' x c nx hx h0
    obtain ⟨p, hp, k⟩ := rel_at a4 h0
    have hq := at_get (l := y'.rights) (e4 ▸ At.lt hp)
    obtain ⟨c', hc, k'⟩ := rel_at b4.flip hq
    have q := e5 _ (At.lt hp)
    rw [show y.rights[i.val]? = _ from hp, show y'.rights[i.val]? = _ from hq] at q
    simp only [check.prove.Star.add_loop1.body, nx, bind_tc_ok]
    refine spec_bind (vec_lend x i (At.lt hx)) ?_
    rintro ⟨u, put⟩ ⟨hu, hput⟩
    obtain rfl := At.eq hu hx
    refine spec_bind (lend_vec _) ?_
    rintro ⟨t, back⟩ ⟨ht, hback⟩
    simp only [vec_got hc, bind_tc_ok]
    refine spec_bind (add_words_spec t _ (ht ▸ k) ((deref_val c').symm ▸ k') (by simpa using q)) fun r hr =>
      (spec_ok _).2 ⟨_, _, rfl, hput _, fun z hz => ?_⟩
    unfold At at hz hp hq
    simp only [Star.add, List.getElem?_zipWith, hp, hq, Option.some.injEq] at hz
    subst hz
    exact (hback r).symm ▸ hr
  · intro it it' x nx
    simp only [check.prove.Star.add_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem _root_.Refine.SeedEngineFirm.Prove.star_constants : check.prove.Star.constants s ⦃ r => r.val = s.lin.val ++ s.lefts.val.flatMap (·.2.2.val) ++ s.rights.val.flatMap (·.val) ⦄ := by
  obtain ⟨-, -, m8, -⟩ := small_facts h.1
  have big := big W
  have l1 := h.2.1.1
  have l2 : (s.lefts.val.flatMap (·.2.2.val)).length = y.m * (y.lefts.map (·.2.2.length)).sum := by
    rw [List.length_flatMap, map_rel h.2.2.1 (g := fun a => y.m * a.2.2.length) fun a b k => k.2.2.1, List.sum_map_mul_left]
  have l3 : (s.rights.val.flatMap (·.val)).length = y.m * y.rights.flatten.length := by
    rw [List.length_flatMap, map_rel h.2.2.2 (g := fun a => y.m * a.length) fun a b k => k.1, List.sum_map_mul_left, List.length_flatten]
  have l4 := Nat.mul_le_mul m8 hs.le
  rw [Nat.mul_add, Nat.mul_add, cap] at l4
  unfold check.prove.Star.constants check.prove.Star.constants_loop0 check.prove.Star.constants_loop1
  rw [clone_words, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => r.val = s.lin.val ++ s.lefts.val.flatMap (·.2.2.val)) (rel_loop (List.forall₂_refl (Rₐ := Eq) s.lefts.val) _
    (fun pre (r : alloc.vec.Vec U64) => r.val = s.lin.val ++ pre.flatMap (·.2.2.val)) _ _ (by simp) _ (by simp) ?_ ?_) fun all hall =>
    rel_loop (List.forall₂_refl (Rₐ := Eq) s.rights.val) _ (fun pre (r : alloc.vec.Vec U64) =>
      r.val = s.lin.val ++ s.lefts.val.flatMap (·.2.2.val) ++ pre.flatMap (·.val)) _ _ (by simp) _ (by simp [hall]) ?_ ?_
  · rintro i it it' x ⟨a, b, c⟩ _ pre rest e - hx rfl nx hp
    simp only [check.prove.Star.constants_loop0.body, nx, bind_tc_ok]
    rw [e] at l2
    exact vec_then hx (spec_bind (extend_spec' _ (fun _ => rfl) x _ (by simp [hp] at l2 ⊢; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, by simp [hr, hp]⟩)
  · intro it it' x nx hp
    simp only [check.prove.Star.constants_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩
  · rintro i it it' x c _ pre rest e - hx rfl nx hp
    simp only [check.prove.Star.constants_loop1.body, nx, bind_tc_ok]
    rw [e, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at l3
    exact vec_then hx (spec_bind (extend_spec' _ (fun _ => rfl) x _ (by rw [hp, deref_val, List.length_append, List.length_append]; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, by simp [hr, hp]⟩)
  · intro it it' x nx hp
    simp only [check.prove.Star.constants_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hp⟩

end Refine.SeedEngineFirm.Prove.Stars
