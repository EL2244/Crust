import Refine.SeedEngine.Proof.Link.LastsMake
/-! # The factors of the leaves of N and k -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
open Groups (get_set get_at)

/-- A write into lane j of some rows keeps the lanes before it. -/
theorem put_lane {out : List (Array k.K 64#usize)} {f : ℕ → K} {j : ℕ} (h : ∀ i < j, SeedEngine.cell out (i / 64) (i % 64) = f i)
    {p a : Usize} {row : Array k.K 64#usize} {v : k.K} (hp : p.val = j / 64) (ha : a.val = j % 64) (hl : p.val < out.length)
    (hr : row = out[p.val]) (hv : elK v = f j) :
    ∀ i < j + 1, SeedEngine.cell (out.set p.val (row.set a v)) (i / 64) (i % 64) = f i := by
  intro i hi
  have la : a.val < row.val.length := by have := row.property; scalar_tac
  rw [SeedEngine.cell, get_set hl]
  by_cases c : i / 64 = p.val
  · rw [if_pos c, Array.set_val_eq, get_set la]
    by_cases c' : i % 64 = a.val
    · rw [if_pos c', hv, show i = j by omega]
    · rw [if_neg c', ← h i (by omega), SeedEngine.cell, c, ← get_at hr rfl]
  · rw [if_neg c, ← h i (by omega), SeedEngine.cell]

theorem fixed_inner (chain : link.powers.Chain) (w : List ℕ) (hc : Reaches chain w) (bits t : Usize) (rows out : alloc.vec.Vec (Array k.K 64#usize))
    (f : ℕ → K) (hb : bits.val = 23) (hw : w.length = 23) (h0 : ∀ i < 23, w[i]! ≠ 0) (ht : t.val < 9) (hl : out.val.length = 4)
    (hr : rows.val.length = chain.exponents.val.length)
    (hf : ∀ i < 23, ∀ r < rows.val.length, (nats chain.exponents.val)[r]! = w[i]! → SeedEngine.cell rows.val r t.val = f (23 * t.val + i))
    (h : ∀ j < 23 * t.val, SeedEngine.cell out.val (j / 64) (j % 64) = f j) :
    link.fixed_loop0_loop0 ⟨0#usize, bits⟩ chain bits rows out t ⦃ c r => c = chain ∧ r.val.length = 4 ∧
      ∀ j < 23 * (t.val + 1), SeedEngine.cell r.val (j / 64) (j % 64) = f j ⦄ := by
  unfold link.fixed_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec (Array k.K 64#usize)) => r.val.length = 4 ∧
    ∀ j < 23 * t.val + i, SeedEngine.cell r.val (j / 64) (j % 64) = f j) _ _ _ _ (by simp) ⟨hl, h⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    have := hc.length
    simp only [link.fixed_loop0_loop0.body, e, bind_tc_ok, lanes_eq]
    step as ⟨o, ho⟩
    have g := hc.rows i.val (by omega)
    rw [← get_at ho rfl] at g
    cases o with
    | none => exact absurd g (h0 _ (by omega))
    | some row =>
      obtain ⟨-, g1, g2⟩ := g
      dsimp only
      step as ⟨a, ha⟩
      step as ⟨x, hx⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      rw [hb] at hi1
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨a2, ha2⟩
      rw [hb] at hi4
      subst hback ha2
      refine ⟨_, rfl, by simp [h1], ?_⟩
      rw [alloc.vec.Vec.set_val_eq]
      refine put_lane h2 (by omega) (by omega) (by omega) ha1 ?_
      rw [← hf i.val (by omega) row.val (by omega) g2, SeedEngine.cell, ← get_at ha rfl, ← get_at hx rfl]
  · rintro it it' r e ⟨h1, h2⟩
    simp only [link.fixed_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, fun j hj => h2 j (by omega)⟩

theorem laneClone (a : Array k.K 64#usize) : (core.clone.CloneArray 64#usize k.K.Insts.CoreCloneClone).clone a = ok a :=
  cloneArray _ cloneK a

theorem fixed_spec (W : Words64) (bases : Slice k.K) (weights : Slice U32) (hb : bases.val.length = 9) (hw : weights.val.length = 23)
    (h0 : ∀ i < 23, (nats weights.val)[i]! ≠ 0) :
    link.fixed bases weights ⦃ r => Rows r.val (23 * 9) fun j => elK bases.val[j / 23]! ^ (nats weights.val)[j % 23]! + 1 ⦄ := by
  unfold link.fixed
  step with Ladder.newChain_spec W as ⟨chain, hc⟩
  step with Ladder.roomChain_spec as ⟨rows, lr, _⟩
  have := hc.count
  rw [lanes_eq]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with fromElem_spec _ _ (laneClone _) as ⟨out, hout⟩
  step as ⟨a1, back, ha1, hback⟩
  step as ⟨s, back1, hs, ls, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s bases (by simpa using ls) as ⟨s1, hs1⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have ev : (back (back1 s1)).slice.val = rows.val.set 0 (back1 s1) := by
    rw [hback]; exact alloc.vec.Vec.set_val_eq _ _ _
  step with Ladder.runChain_spec hc _ (by rw [ev]; simpa using lr) as ⟨s3, l3, g3⟩
  rw [ev] at l3 g3
  have first : ∀ t < 9, SeedEngine.cell (rows.val.set 0 (back1 s1)) 0 t = elK bases.val[t]! := fun t ht => by
    have : a1.val.length = 64 := a1.property
    rw [SeedEngine.cell, get_set (by omega), if_pos rfl, hback1, hs1, put_get _ _ _ _ (by omega), if_pos (by omega), Nat.sub_zero]
  simp only [Slice.len_val, Slice.length, hb, hw] at hi1
  unfold link.fixed_loop0
  refine index_loop _ (fun t (s : link.powers.Chain × alloc.vec.Vec (Array k.K 64#usize)) => s.1 = chain ∧ s.2.val.length = 4 ∧
    ∀ j < 23 * t, SeedEngine.cell s.2.val (j / 64) (j % 64) = elK bases.val[j / 23]! ^ (nats weights.val)[j % 23]! + 1) _ _ _ _ (by simp)
    ⟨rfl, by simp [hout, hi2, hi1], by simp⟩ ?_ ?_
  · rintro t it it' ⟨c, r⟩ ht e ⟨rfl, h1, h2⟩
    have ht : t.val < 9 := by simpa [hb] using ht
    simp only [link.fixed_loop0.body, e, bind_tc_ok]
    step with fixed_inner c _ hc weights.len t ⟨s3⟩ r _ (by simp [hw]) (by simp [hw]) h0 ht h1 (by simpa [lr] using l3)
      (fun i hi p hp ep => by
        rw [show (23 * t.val + i) / 23 = t.val by omega, show (23 * t.val + i) % 23 = i by omega, ← ep, ← first _ ht]
        exact g3 p hp _ (by omega)) h2 as ⟨c', z, z0, z1, z2⟩
    exact ⟨_, rfl, z0, z1, z2⟩
  · rintro it it' ⟨c, r⟩ e ⟨-, h1, h2⟩
    simp only [link.fixed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun j hj => h2 j (by simpa [hb] using hj)⟩

theorem doubled_inner (bits t : Usize) (out : alloc.vec.Vec (Array k.K 64#usize)) (power : k.K) (f : ℕ → K) {n : ℕ} (hn : n ≤ 2000)
    (ht : bits.val * t.val + bits.val ≤ n) (hl : out.val.length = (n + 63) / 64)
    (hf : ∀ i < bits.val, f (bits.val * t.val + i) = elK power ^ 2 ^ i + 1)
    (h : ∀ j < bits.val * t.val, SeedEngine.cell out.val (j / 64) (j % 64) = f j) :
    link.doubled_loop0_loop0 ⟨0#usize, bits⟩ bits out t power ⦃ r => r.val.length = (n + 63) / 64 ∧
      ∀ j < bits.val * t.val + bits.val, SeedEngine.cell r.val (j / 64) (j % 64) = f j ⦄ := by
  have big := @usize_big
  unfold link.doubled_loop0_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec (Array k.K 64#usize) × k.K) => s.1.val.length = (n + 63) / 64 ∧ elK s.2 = elK power ^ 2 ^ i ∧
    ∀ j < bits.val * t.val + i, SeedEngine.cell s.1.val (j / 64) (j % 64) = f j) _ _ _ _ (by simp) ⟨hl, by simp, h⟩ ?_ ?_
  · rintro i it it' ⟨r, x⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [link.doubled_loop0_loop0.body, e, bind_tc_ok, lanes_eq]
    step as ⟨y, hy⟩
    step with Usize.mul_spec (x := bits) (y := t) (by omega) as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨a1, back, ha1, hback⟩
    step with Usize.mul_spec (x := bits) (y := t) (by omega) as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨a2, ha2⟩
    step as ⟨z, hz⟩
    subst hback ha2
    refine ⟨_, rfl, by simp [h1], by rw [hz, h2, ← pow_mul, ← pow_succ], ?_⟩
    dsimp only
    rw [alloc.vec.Vec.set_val_eq]
    exact put_lane h3 (by omega) (by omega) (by omega) ha1 (by rw [hy, h2, elK_one, hf _ (by omega)])
  · rintro it it' ⟨r, x⟩ e ⟨h1, -, h3⟩
    simp only [link.doubled_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩

theorem doubled_spec (bases : Slice k.K) (bits : Usize) {c b : ℕ} (hl : bases.val.length = c) (hc : c ≤ 20) (hb : bits.val = b) (h0 : 0 < b)
    (h1 : b ≤ 64) : link.doubled bases bits ⦃ r => Rows r.val (b * c) fun j => elK bases.val[j / b]! ^ 2 ^ (j % b) + 1 ⦄ := by
  subst hb hl
  have big := @usize_big
  have le : bits.val * bases.val.length ≤ 64 * 20 := Nat.mul_le_mul h1 hc
  unfold link.doubled link.doubled_loop0
  rw [lanes_eq]
  step with Usize.mul_spec (x := bits) (y := bases.len) (by simp only [Slice.len_val, Slice.length]; omega) as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with fromElem_spec _ _ (laneClone _) as ⟨out, hout⟩
  simp only [Slice.len_val, Slice.length] at hi1
  refine index_loop _ (fun t (r : alloc.vec.Vec (Array k.K 64#usize)) => r.val.length = (bits.val * bases.val.length + 63) / 64 ∧
    ∀ j < bits.val * t, SeedEngine.cell r.val (j / 64) (j % 64) = elK bases.val[j / bits.val]! ^ 2 ^ (j % bits.val) + 1) _ _ _ _ (by simp)
    ⟨by simp [hout, hi2, hi1], by simp⟩ ?_ ?_
  · rintro t it it' r ht e ⟨g1, g2⟩
    have ht : t.val < bases.val.length := by simpa using ht
    have up : bits.val * (t.val + 1) ≤ bits.val * bases.val.length := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_succ] at up
    simp only [link.doubled_loop0.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with doubled_inner bits t r x _ (n := bits.val * bases.val.length) (by omega) up g1 (fun i hi => by
      rw [Nat.mul_add_div h0, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, ← get_at hx rfl]) g2 as ⟨z, z1, z2⟩
    exact ⟨_, rfl, z1, z2⟩
  · rintro it it' r e ⟨g1, g2⟩
    simp only [link.doubled_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => g2 j (by simpa using hj)⟩

end Refine.SeedEngine.Batch.Proof.Link
