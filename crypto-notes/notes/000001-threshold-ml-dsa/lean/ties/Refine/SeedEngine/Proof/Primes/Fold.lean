import Refine.SeedEngine.Proof.Primes.Groups
/-! # The fold of groups modulo P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem add_lanes_spec (sums : Array prime.Six 6#usize) (u w : prime.Six) {S : ℕ → Six} {z} (hs : ∀ a < 6, IsSix sums.val[a]! (S a))
    (hu : RedP u.val) (hw : IsSix w z) :
    check.primes.add_lanes sums u w ⦃ r => ∀ a < 6, IsSix r.val[a]! (S a + z * inSix (resP u.val[a]!)) ⦄ := by
  unfold check.primes.add_lanes check.primes.add_lanes_loop
  refine index_loop _ (fun k (t : Array prime.Six 6#usize × prime.Six) => t.2 = u ∧
    ∀ a < 6, IsSix t.1.val[a]! (S a + if a < k then z * inSix (resP u.val[a]!) else 0)) _ _ _ _ (by simp) ⟨rfl, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨t, u'⟩ hi e ⟨eu, h⟩
    obtain rfl : u = u' := eu.symm
    have hi : i.val < 6 := hi
    simp only [check.primes.add_lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (at_spec t i hi) fun x ex => spec_bind (at_spec u i hi) fun y ey => ?_
    have := h _ hi
    rw [if_neg (lt_irrefl _), add_zero, ← ex] at this
    refine spec_bind (scaleSix w y hw (isP_self (ey ▸ redP_get hu _))) fun p hp => spec_bind (plusSix x p this hp) fun q hq => ?_
    refine spec_bind (Array.update_spec t i q (by simpa using hi)) fun t' et => (spec_ok _).2 ⟨_, rfl, rfl, fun a ha => ?_⟩
    by_cases c : i.val = a
    · subst c; rw [et, set_same _ _ _ hi, if_pos (Nat.lt_succ_self _), ← ey]; exact hq
    · rw [et, set_other _ _ _ c, if_congr (show a < i.val + 1 ↔ a < i.val by omega) rfl rfl]; exact h a ha
  · rintro it it' ⟨t, _⟩ e ⟨rfl, h⟩
    simp only [check.primes.add_lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun a ha => by have := h a ha; rwa [if_pos (show a < (6#usize).val from ha)] at this⟩

variable {s : store.Store} {g : check.Groups prime.Six}
/-- The sums over the first k blocks, lane by lane, on the left before the power of X. -/
def Gathered (s : store.Store) (g : check.Groups prime.Six) (f : List Six) (i k : ℕ) (t : Array prime.Six 6#usize × Array prime.Six 6#usize) : Prop :=
  ∃ X : ℕ → Six, ∀ a < 6, IsSix t.1.val[a]! (X a) ∧ X a * genS ^ a = ∑ m ∈ range k, f.getD m 0 * (leftP s g).getD (6 * (m * g.size.val + i) + a) 0 ∧
    IsSix t.2.val[a]! (∑ m ∈ range k, f.getD m 0 * (rightP s g).getD (6 * (m * g.size.val + i) + a) 0)
theorem gather_spec (h : GroupsP s g) (first : Slice prime.Six) (h8 : first.val.length = 8) (hf : RedSix first.val) (i here : Usize)
    (hh : here.val ≤ 8) (hi : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length) (l r)
    (h0 : Gathered s g (elsSix first.val) i.val 0 (l, r)) :
    prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0 ⟨0#usize, here⟩ s g.entries g.weights g.size first l r i ⦃
      Gathered s g (elsSix first.val) i.val 8 ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0
  refine index_loop _ (Gathered s g (elsSix first.val) i.val) _ _ _ _ (by simp) h0 ?_ ?_
  · rintro m it it' ⟨l, r⟩ hm e ⟨X, hX⟩
    simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0.body, e, bind_tc_ok]
    refine entry_at h m i ((hi _).1 hm) fun y hy => spec_bind hy.left fun u hu => spec_bind (slice_is (sixes_self hf) m (by omega)) fun f1 h1 => ?_
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (vec_is (sixes_self h.weights) y.weight hy.weight) fun f2 h2 => spec_bind (timesSix f1 f2 h1 h2) fun f3 h3 => ?_
    refine spec_bind (add_lanes_spec l u f3 (fun a ha => (hX a ha).1) hu.1 h3) fun l' hl => spec_bind hy.right fun v hv => ?_
    refine spec_bind (slice_is (sixes_self hf) m (by omega)) fun f4 h4 => ?_
    refine spec_bind (add_lanes_spec r v f4 (fun a ha => (hX a ha).2.2) hv.1 h4) fun r' hr => (spec_ok _).2 ⟨_, rfl, _, fun a ha => ⟨hl a ha, ?_, ?_⟩⟩
    · rw [sum_range_succ, ← (hX a ha).2.1, ← hu.2 a ha]; ring
    · rw [sum_range_succ, ← hv.2 a ha]; exact hr a ha
  · rintro it it' ⟨l, r⟩ e ⟨X, hX⟩
    simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, X, fun a ha => ?_⟩
    have past : ∀ m, m ∉ range here.val → g.entries.val.length ≤ m * g.size.val + i.val := fun m hm => by
      have := (hi m).not.1 (by simpa using hm); omega
    rw [← sum_subset (range_subset_range.2 hh) fun m _ hm => by rw [left_past ha (past m hm), mul_zero],
      ← sum_subset (range_subset_range.2 hh) fun m _ hm => by rw [right_past ha (past m hm), mul_zero]]
    exact hX a ha
theorem take_spec {f i l r} (h : Gathered s g f i 8 (l, r)) (x y : alloc.vec.Vec prime.Six) {ox oy xs ys} (hx : Grown ox x.val xs)
    (hy : Grown oy y.val ys) (lx : ox.length + xs.length + 6 ≤ Usize.max) (ly : oy.length + ys.length + 6 ≤ Usize.max) :
    prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1 ⟨0#usize, 6#usize⟩ x y l r ⦃ x' y' =>
      Grown ox x'.val (xs ++ (List.range 6).map fun a => ∑ m ∈ range 8, f.getD m 0 * (leftP s g).getD (6 * (m * g.size.val + i) + a) 0) ∧
      Grown oy y'.val (ys ++ (List.range 6).map fun a => ∑ m ∈ range 8, f.getD m 0 * (rightP s g).getD (6 * (m * g.size.val + i) + a) 0) ⦄ := by
  obtain ⟨X, hX⟩ := h
  unfold prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1
  refine index_loop _ (fun k (t : alloc.vec.Vec prime.Six × alloc.vec.Vec prime.Six) =>
    Grown ox t.1.val (xs ++ (List.range k).map fun a => ∑ m ∈ range 8, f.getD m 0 * (leftP s g).getD (6 * (m * g.size.val + i) + a) 0) ∧
    Grown oy t.2.val (ys ++ (List.range k).map fun a => ∑ m ∈ range 8, f.getD m 0 * (rightP s g).getD (6 * (m * g.size.val + i) + a) 0))
    _ _ _ _ (by simp) ⟨by simpa using hx, by simpa using hy⟩ ?_ ?_
  · rintro a it it' ⟨u, v⟩ ha e ⟨h1, h2⟩
    have ha : a.val < 6 := ha
    obtain ⟨g1, g2, g3⟩ := hX _ ha
    simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1.body, e, bind_tc_ok]
    refine spec_bind (at_spec l a ha) fun p ep => spec_bind (unit_spec a ha) fun o ho => spec_bind (timesSix p o (ep ▸ g1) ho) fun q hq => ?_
    refine spec_bind (push_next u q h1 (g2 ▸ hq) (by omega)) fun u' hu => spec_bind (at_spec r a ha) fun p' ep' => ?_
    exact spec_bind (push_next v p' h2 (ep' ▸ g3) (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, hu, hv⟩
  · rintro it it' ⟨u, v⟩ e h
    simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem fold_spec (W : Words64) (h : GroupsP s g) (P : Plan) (first next : Slice prime.Six) (x y : alloc.vec.Vec prime.Six)
    (h8 : first.val.length = 8) (hf : RedSix first.val) (lx : x.val.length < 2 ^ 60) (ly : y.val.length < 2 ^ 60) :
    prime.Six.Insts.Seed_engineCheckBig.fold P s g first next x y ⦃ x' y' =>
      Grown x.val x'.val (blend (elsSix first.val) (6 * g.size.val) (leftP s g)) ∧
      Grown y.val y'.val (blend (elsSix first.val) (6 * g.size.val) (rightP s g)) ⦄ := by
  have := umax W
  obtain ⟨hsz, hn⟩ := h.size
  rw [cap_eq] at hn
  have k1 := upto_le g.entries.val.length (b := 8) (by omega)
  unfold prime.Six.Insts.Seed_engineCheckBig.fold
  simp only [defaultSix_eq, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Grown x.val r.1.val (blend (elsSix first.val) (6 * g.size.val) (leftP s g)) ∧
    Grown y.val r.2.1.val (blend (elsSix first.val) (6 * g.size.val) (rightP s g))) ?_ ?_
  · unfold prime.Six.Insts.Seed_engineCheckBig.fold_loop0
    refine index_loop _ (fun k (t : alloc.vec.Vec prime.Six × alloc.vec.Vec prime.Six × Array prime.Six 6#usize × Array prime.Six 6#usize) =>
      Grown x.val t.1.val ((List.range (6 * k)).map fun j => ∑ m ∈ range 8,
        (elsSix first.val).getD m 0 * (leftP s g).getD (m * (6 * g.size.val) + j) 0) ∧
      Grown y.val t.2.1.val ((List.range (6 * k)).map fun j => ∑ m ∈ range 8,
        (elsSix first.val).getD m 0 * (rightP s g).getD (m * (6 * g.size.val) + j) 0)) _ _ _ _ (by simp) ⟨grown_self _, grown_self _⟩ ?_ ?_
    · rintro i it it' ⟨a, b, l, r⟩ hi e ⟨ha, hb⟩
      simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0.body, e, defaultSix_eq, bind_tc_ok]
      have zero : ∀ a < 6, IsSix (Array.repeat 6#usize (Array.repeat 6#usize 0#u64)).val[a]! 0 := fun a ha => by
        rw [Array.repeat_val, getElem!_pos _ _ (by simpa using ha), List.getElem_replicate]; exact isSix_zero
      refine here_spec h i hi fun here h1 h2 => spec_bind (gather_spec h first h8 hf i here h1 h2 _ _
        ⟨fun _ => 0, fun a ha => ⟨zero a ha, by simp, by simpa using zero a ha⟩⟩) ?_
      rintro ⟨l', r'⟩ hg
      refine spec_bind (take_spec hg a b ha hb (by simp; omega) (by simp; omega)) ?_
      rintro ⟨a', b'⟩ ⟨ha', hb'⟩
      have idx : ∀ m j, m * (6 * g.size.val) + (6 * i.val + j) = 6 * (m * g.size.val + i.val) + j := fun m j => by ring
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩ <;> rw [Nat.mul_succ, List.range_add, List.map_append, List.map_map]
      · simpa only [Function.comp_def, idx] using ha'
      · simpa only [Function.comp_def, idx] using hb'
    · rintro it it' ⟨a, b, l, r⟩ e h
      simp only [prime.Six.Insts.Seed_engineCheckBig.fold_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simpa only [blend, elsSix, List.length_map, h8] using h
  · rintro ⟨a, b, l, r⟩ h
    exact spec_bind (wipe_sixes l) fun _ _ => spec_bind (wipe_sixes r) fun _ _ => (spec_ok _).2 h

end Refine.SeedEngine.Batch.Words.Primes
