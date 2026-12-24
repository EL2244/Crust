import Refine.SeedEngineFirm.Proof.Prove.Book.Each
import Refine.SeedEngineFirm.Proof.Prove.Least
/-! # The sizes and the shape of a book -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Prove
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {B : check.Big T}
open Slots (Levels Laws Weighs)
open Refine.SeedEngineFirm.Proof
theorem default_spec : check.prove.Book.Insts.CoreDefaultDefault.default ⦃ b => IsBook b .empty ⦄ := by
  have e {R T : Type} [CommRing R] (C : Field R T) (a) (b) :
      check.prove.Rows.Insts.CoreDefaultDefault.default (T := T) a b ⦃ r => IsRows C r ⟨[], [], [], [], []⟩ ⦄ := by
    simp [check.prove.Rows.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, IsRows, Field.Are, nats]
  have v := alloc.vec.Vec.Insts.CoreDefaultDefault.default_spec
  unfold check.prove.Book.Insts.CoreDefaultDefault.default
  refine spec_bind (e fieldK _ _) fun _ h1 => spec_bind (e fieldF _ _) fun _ h2 => spec_bind (e fieldP _ _) fun _ h3 => ?_
  refine spec_bind (e (overTwo 17) _ _) fun _ h4 => spec_bind (e (overTwo 22) _ _) fun _ h5 => spec_bind (e fieldG _ _) fun _ h6 => ?_
  refine spec_bind (v _) fun _ e1 => spec_bind (v _) fun _ e2 => spec_bind (v _) fun _ e3 => (spec_ok _).2 ⟨⟨h1, h2, h3, h4, h5, h6⟩, ?_, rfl, ?_⟩
  · simp [e1, e2, Book.empty]
  · simp [e3, Book.empty]
theorem sum_left {α : Type} (f : α → ℕ) (w r : List α) (b : α) : ((w ++ [b]).map f).sum ≤ ((w ++ b :: r).map f).sum := by simp

variable (W : Words64) {b : check.prove.Book} {y : Book} (h : IsBook b y) (ok : y.Ok)
include W h ok
theorem sizes_spec : check.prove.Book.sizes b ⦃ r => r.val.map (nats ·.val) = y.sizes ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  have sum := ok.sum
  unfold check.prove.Book.sizes check.prove.Book.sizes_loop0 check.prove.Book.sizes_loop1
  refine spec_bind (size_spec W (levelsP W) h3) fun p ep => spec_bind (size_spec W (levelsA W) h4) fun a ea => ?_
  refine spec_bind (parts_loop h.parts.1 _ (fun _ w s => nats s.val = [y.a.lin.length + (w.map (·.lin.length)).sum,
    y.a.left.length + (w.map (·.rights.flatten.length)).sum, y.a.inputs.length]) (fun s => nats s.val = y.sizes[3]!) _ ea ?_ ?_) fun a1 ea1 => ?_
  · intro i it it' s u z _ w r e c hu ey _ g
    obtain ⟨o, hs⟩ := ok.star (s := z) (by simp [ey])
    have m : 0 < z.m := by rcases o.1 with k | k | k <;> omega
    have b1 := ey ▸ sum_left (fun s : Star => s.lin.length) w r z
    have b2 := ey ▸ sum_left (fun s : Star => s.rights.flatten.length) w r z
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at b1 b2 ⊢
    simp only [check.prove.Book.sizes_loop0.body, e, bind_tc_ok, uncurry_apply_pair, c]
    refine spec_bind (Usize.div_spec _ (by rw [hu.1.2.1]; omega)) fun q eq => ?_
    rw [vec_len_val, hu.2.1.1, hu.1.2.1, Nat.mul_div_cancel_left _ m] at eq
    refine spec_bind (count_at g _ (by simp)) fun i3 e3 => spec_bind (add_ok W _ _ (by simp at e3; omega)) fun i4 e4 => ?_
    refine spec_bind (count_set g _ i4 (by simp)) fun s1 e1 => spec_bind (star_products W hu o hs) fun i5 e5 => ?_
    refine spec_bind (count_at e1 _ (by simp)) fun i6 e6 => spec_bind (add_ok W _ _ (by simp [-List.length_flatten] at e6; omega)) fun i7 e7 => ?_
    refine spec_bind (count_set e1 _ i7 (by simp)) fun s2 e2 => (spec_ok _).2 ⟨_, rfl, e2.trans ?_⟩
    rw [e4, e7, e3, e6, eq, e5]; simp [Nat.add_assoc]
  · intro it it' s e g
    simp only [check.prove.Book.sizes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine spec_bind (parts_loop h.parts.2 _ (fun _ w s => nats s.val = [y.p.lin.length + (w.map (·.lin.length)).sum,
    y.p.left.length + (w.map fun g => g.outer * g.inner).sum, y.p.inputs.length]) (fun s => nats s.val = y.sizes[2]!) _ ep ?_ ?_) fun p1 ep1 => ?_
  · intro i it it' s u z _ w r e c hu ey _ g
    have b1 := ey ▸ sum_left (fun g : Grid => g.lin.length) w r z
    have b2 := ey ▸ sum_left (fun g : Grid => g.outer * g.inner) w r z
    have l := hu.lengths.2.2
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at b1 b2 ⊢
    simp only [check.prove.Book.sizes_loop1.body, e, bind_tc_ok, uncurry_apply_pair, c]
    refine spec_bind (count_at g _ (by simp)) fun i2 e2 => spec_bind (add_ok W _ _ (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
    refine spec_bind (count_set g _ i3 (by simp)) fun s1 e1 => spec_bind hu.size.1 fun i4 e4 => spec_bind hu.size.2.2.2 fun i5 e5 => ?_
    refine spec_bind (mul_ok W _ _ (by rw [e4, e5]; omega)) fun i6 e6 => spec_bind (count_at e1 _ (by simp)) fun i7 e7 => ?_
    rw [e4, e5] at e6
    refine spec_bind (add_ok W _ _ (by simp at e7; omega)) fun i8 e8 => spec_bind (count_set e1 _ i8 (by simp)) fun s2 es => ?_
    refine (spec_ok _).2 ⟨_, rfl, es.trans ?_⟩
    rw [e3, e8, e2, e7, e6, vec_len_val, l]; simp [Nat.add_assoc]
  · intro it it' s e g
    simp only [check.prove.Book.sizes_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  refine spec_bind (size_spec W (levelsK W) h1) fun _ e1 => spec_bind (size_spec W (levelsF W) h2) fun _ e2 => ?_
  refine spec_bind (size_spec W (levelsB W) h5) fun _ e5 => spec_bind (size_spec W (Slots.levelsG W) h6) fun _ e6 => (spec_ok _).2 ?_
  simp only [Array.make_val, List.map_cons, List.map_nil, e1, e2, e5, e6, ea1, ep1]
  rfl
omit W h in
/-- The products of ring number i. -/
theorem products_at {r : Array (Array Usize 3#usize) 6#usize} (e : r.val.map (nats ·.val) = y.sizes) (i : Usize) (hi : i.val < 6) :
    r.index_usize i ⦃ a => a.index_usize 1#usize ⦃ n => n.val = (y.sizes[i.val]!)[1]! ∧ n.val < 2 ^ 32 ⦄ ⦄ := by
  refine spec_mono (Array.index_usize_spec r i (by simpa using hi)) fun a ea => spec_mono (count_at rfl _ (by simp)) fun n en => ?_
  have : n.val = (y.sizes[i.val]!)[1]! := by rw [en, ← e, getElem!_pos (List.map _ _) _ (by simpa using hi), List.getElem_map, ← ea]; rfl
  refine ⟨this, this ▸ ?_⟩
  have := ok.sum
  clear ea
  generalize i.val = j at hi
  interval_cases j <;> simp only [Book.sizes, List.getElem!_cons_succ, List.getElem!_cons_zero] <;> omega
omit h ok in
theorem blocks_one (n : Usize) (hn : n.val < 2 ^ 32) :
    check.prove.blocks n ⦃ v => nats v.val = if n.val = 0 then [] else Full.least n.val 0 ⦄ := by
  unfold check.prove.blocks
  split
  · next k =>
    have k : 0 < n.val := k
    rw [if_neg (by omega)]; exact Full.Code.least_nats W n _ ⟨k, hn⟩
  · next k =>
    have k : ¬ 0 < n.val := k
    rw [if_pos (by omega)]; exact (spec_ok _).2 rfl
theorem blocks_spec : check.prove.Book.blocks b ⦃ r => r.val.map (nats ·.val) = y.blocks ⦄ := by
  unfold check.prove.Book.blocks
  refine spec_bind (sizes_spec W h ok) fun r e => ?_
  have s := products_at ok e
  refine spec_bind (s _ (by simp)) fun _ s0 => spec_bind (s _ (by simp)) fun _ s1 => spec_bind (s _ (by simp)) fun _ s2 => ?_
  refine spec_bind (s _ (by simp)) fun _ s3 => spec_bind (s _ (by simp)) fun _ s4 => spec_bind (s _ (by simp)) fun _ s5 => ?_
  refine spec_bind s0 fun _ n0 => spec_bind (blocks_one W _ n0.2) fun _ e0 => spec_bind s1 fun _ n1 => spec_bind (blocks_one W _ n1.2) fun _ e1 => ?_
  refine spec_bind s2 fun _ n2 => spec_bind (blocks_one W _ n2.2) fun _ e2 => spec_bind s3 fun _ n3 => spec_bind (blocks_one W _ n3.2) fun _ e3 => ?_
  refine spec_bind s4 fun _ n4 => spec_bind (blocks_one W _ n4.2) fun _ e4 => spec_bind s5 fun _ n5 => spec_bind (blocks_one W _ n5.2) fun _ e5 => ?_
  refine (spec_ok _).2 ?_
  simp only [Array.make_val, List.map_cons, List.map_nil, e0, e1, e2, e3, e4, e5, n0.1, n1.1, n2.1, n3.1, n4.1, n5.1]
  rfl
theorem like_spec {b' y'} (h' : IsBook b' y') (ok' : y'.Ok) : check.prove.Book.like b b' ⦃ r => (r = true ↔ y.shape = y'.shape) ⦄ := by
  have ends {R T : Type} [CommRing R] {C : Field R T} {r r' z z'} (k : IsRows C r z) (k' : IsRows C r' z') :
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize r.ends r'.ends ⦃ c => (c = true ↔ z.ends = z'.ends) ⦄ :=
    spec_mono (vec_eq _ (fun a b => by simp) _ _) fun c e => by rw [e, ← k.2.2.2.1, ← k'.2.2.2.1, nats_inj]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rows
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'.rows
  unfold check.prove.Book.like check.prove.Book.ends_like check.prove.Book.like_loop0 check.prove.Book.like_loop1
  refine spec_bind (sizes_spec W h ok) fun r er => spec_bind (sizes_spec W h' ok') fun r' er' => ?_
  refine spec_bind (array_eq' _ (fun a b => spec_bind (array_eq' _ (fun a b => by simp) a b) fun c e => (spec_ok _).2 ?_) r r') fun b1 e1 => ?_
  · rw [decide_eq_true_eq, e]; exact not_congr ⟨Aeneas.Std.Array.ext _ _, congrArg _⟩
  have e1 : b1 = true ↔ y.sizes = y'.sizes := by
    rw [e1, ← er, ← er', (List.map_injective_iff.2 fun _ _ k => Aeneas.Std.Array.ext _ _ (nats_inj.1 k)).eq_iff]
  refine spec_bind (vec_eq _ (fun a b => ?_) _ _) fun b2 e2 => ?_
  · obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    by_cases c1 : a1 = b1 <;> by_cases c2 : a2 = b2 <;> simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, c1, c2]
  have e2 : b2 = true ↔ y.spent = y'.spent := e2.trans (rel_inj (fun a a' c c' k k' => ⟨fun e => by
    subst e; exact Prod.ext (k.1.symm.trans k'.1) (Prod.ext (k.2.1.symm.trans k'.2.1) (k.2.2.2.symm.trans k'.2.2.2)), fun e => by
    subst e
    exact Prod.ext (UScalar.eq_of_val_eq (k.1.trans k'.1.symm)) (Prod.ext (UScalar.eq_of_val_eq (k.2.1.trans k'.2.1.symm))
      (UScalar.eq_of_val_eq (Rabin.cast_p_inj k.2.2.1 k'.2.2.1 (k.2.2.2.trans k'.2.2.2.symm))))⟩) h.shorts.2 h'.shorts.2)
  simp only [bind_assoc_eq, bind_tc_ok]
  refine spec_bind (ends h1 k1) fun c1 d1 => spec_bind (ends h2 k2) fun c2 d2 => spec_bind (ends h3 k3) fun c3 d3 => ?_
  refine spec_bind (ends h4 k4) fun c4 d4 => spec_bind (ends h5 k5) fun c5 d5 => spec_bind (ends h6 k6) fun c6 d6 => ?_
  have l1 := h.parts.1.length_eq; have l2 := h.parts.2.length_eq; have m1 := h'.parts.1.length_eq; have m2 := h'.parts.2.length_eq
  refine spec_bind (Pₘ := fun p => p.2.val = (if p.1 then y.stars.length else 0) ∧ (p.1 = true ↔ y.sizes = y'.sizes ∧ y.shorts = y'.shorts ∧
    y.spent = y'.spent ∧ [y.k.ends, y.f.ends, y.p.ends, y.a.ends, y.b.ends, y.g.ends] = [y'.k.ends, y'.f.ends, y'.p.ends, y'.a.ends, y'.b.ends,
      y'.g.ends] ∧ y.grids.length = y'.grids.length ∧ y.stars.length = y'.stars.length)) ?_ ?_
  · split <;> rename_i k <;> simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e2, d1, d2, d3, d4, d5, d6, UScalar.eq_equiv, vec_len_val,
      h.shorts.1, h'.shorts.1, l1, l2, m1, m2] at k <;> refine (spec_ok _).2 ⟨by simp [l1], ?_⟩
    · exact iff_of_true rfl (by simp only [List.cons.injEq, k, and_self])
    · exact iff_of_false nofun fun ⟨a, b, c, d, e⟩ => k (by simp only [List.cons.injEq] at d; simp only [a, b, c, d, e, and_self])
  rintro ⟨good, n⟩ ⟨en, eg⟩
  refine spec_bind (like_loop h.parts.1 h'.parts.1 (fun s => (s.m * s.lin.length, s.lefts.map (fun a => (a.1, a.2.1, s.m * a.2.2.length)),
    s.rights.map (s.m * ·.length))) _ good n en (fun k => (eg.1 k).2.2.2.2.2) ?_
    fun it it' x e => by simp [check.prove.Book.like_loop0.body, e]) fun good1 eg1 => ?_
  · intro i it it' x a a' c c' e i1 i2 r1 r2 m
    simp only [check.prove.Book.like_loop0.body, e, bind_tc_ok, uncurry_apply_pair, i1, i2]
    exact spec_bind (star_like W r1 (ok.star m).1 (ok.star m).2 r2) fun d ed => (spec_ok _).2 ⟨_, rfl, ed⟩
  refine spec_bind (Pₘ := fun n => n.val = if good1 then y.grids.length else 0) (by split <;> simp [l2]) fun n' en' => ?_
  refine spec_mono (like_loop h.parts.2 h'.parts.2 (fun g => ([g.outer, g.rows, g.cols, g.inner], g.ends, g.reads)) _ good1 n' en'
    (fun k => (eg.1 (eg1.1 k).1).2.2.2.2.1) ?_ fun it it' x e => by simp [check.prove.Book.like_loop1.body, e]) fun r e => ?_
  · intro i it it' x a a' c c' e i1 i2 r1 r2 m
    simp only [check.prove.Book.like_loop1.body, e, bind_tc_ok, uncurry_apply_pair, i1, i2]
    exact spec_bind (grid_like r1 r2) fun d ed => (spec_ok _).2 ⟨_, rfl, ed⟩
  rw [e, eg1, eg]
  simp only [Book.shape, Prod.mk.injEq]
  exact ⟨fun ⟨⟨⟨a, b, c, d, _⟩, e⟩, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ =>
    ⟨⟨⟨a, b, c, d, by simpa using congrArg List.length f, by simpa using congrArg List.length e⟩, e⟩, f⟩⟩

end Refine.SeedEngineFirm.Prove
