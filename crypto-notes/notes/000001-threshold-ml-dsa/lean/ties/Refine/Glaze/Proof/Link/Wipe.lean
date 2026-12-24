import Refine.Glaze.Proof.Link.Cubic
import Refine.Glaze.Proof.Link.Ring
/-! # The witness fixed before the toss, and wiping -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Mldsa (set_get read_spec)

theorem cast32 (x : I64) (h : |x.val| < 2 ^ 31) : (IScalar.cast .I32 x).val = x.val := by
  have := abs_lt.1 h
  rw [IScalar.cast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]; omega) (by simp [IScalarTy.numBits]; omega)
theorem ints_ext {ty : IScalarTy} {l : List (IScalar ty)} {x : List ℤ} (n : l.length = x.length)
    (h : ∀ j (hj : j < x.length), (l[j]!).val = x[j]) : ints l = x := by
  refine List.ext_getElem (by simp [n]) fun j j1 j2 => ?_
  rw [← h j j2, getElem!_pos l j (n ▸ j2)]; simp [ints]

@[step] theorem pre_of_spec (f : latent.Fixed) (K : session.Key) (c) (hc : CoinWords c) (hk : (keyOf K).Ok)
    (hf : (fixedOf f).a.length = 257 ∧ (∀ v ∈ (fixedOf f).a, |v| < 2 ^ 31) ∧ f.j.val < 32 ∧ f.j2.val < 32) :
    session.pre_of f K.tested c ⦃ r => BeforeOk r ∧ before r = (keyOf K).before (fixedOf f) (coinOf c) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have n : f.a.val.length = 257 := by simpa [fixedOf] using h1
  have one : session.pre_of_loop0 ⟨0#usize, 257#usize⟩ f (Array.repeat 257#usize 0#i32) ⦃ f' a => f' = f ∧ ints a.val = ints f.a.val ⦄ := by
    unfold session.pre_of_loop0
    refine index_loop _ (fun t a => ∀ j < t, (a.val[j]!).val = (f.a.val[j]!).val) _ _ _ _ (by simp) nofun ?_ ?_
    · intro i it it' a hi e h
      have hi : i.val < 257 := hi
      simp only [session.pre_of_loop0.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      step as ⟨a', ea⟩
      refine ⟨_, rfl, fun j hj => ?_⟩
      rw [ea, set_get a i _ j (by simpa using hi)]
      split_ifs with c
      · rw [cast32 u (h2 _ (List.mem_map.2 ⟨u, eu ▸ List.getElem_mem _, rfl⟩)), c, getElem!_pos f.a.val _ (by omega), eu]
      · exact h j (by omega)
    · intro it it' a e h
      simp only [session.pre_of_loop0.body, e, bind_tc_ok]
      refine ⟨_, rfl, rfl, ints_ext (by simp [n]) fun j hj => ?_⟩
      have hj' : j < f.a.val.length := by simpa using hj
      rw [h j (show j < 257 by omega), getElem!_pos f.a.val j hj']; simp [ints]
  have two : session.pre_of_loop1 ⟨0#usize, 128#usize⟩ K.tested (Array.repeat 128#usize 0#i32) ⦃ a =>
      ints a.val = (ip K.tested.kappa).toList.take 128 ⦄ := by
    unfold session.pre_of_loop1
    refine spec_mono (fill_loop _ (fun j v => v.val = (K.tested.kappa.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' a _ hi e _ _
      have hi : i.val < 128 := hi
      simp only [session.pre_of_loop1.body, e, bind_tc_ok, lift]
      step with read_spec K.tested.kappa i (by simp; omega) as ⟨u, eu⟩
      step as ⟨a', ea⟩
      exact ⟨_, by rw [cast32 u (eu ▸ Small.get hk.2 _ (by omega)), eu], by rw [ea]⟩
    · intro it it' a e
      simp [session.pre_of_loop1.body, e]
    · rintro a ⟨h, -⟩
      refine ints_ext (by simp) fun j hj => ?_
      have hj' : j < 128 := by simpa using hj
      rw [h j (by simp) hj', List.getElem_take, Vector.getElem_toList, ip_get]
  unfold session.pre_of
  step with one as ⟨f', a, ef, ea⟩
  step with two as ⟨k, ek⟩
  subst ef
  simp only [lift, bind_tc_ok, spec_ok]
  have c1 : (UScalar.cast .U8 f'.j).val = f'.j.val := by scalar_tac
  have c2 : (UScalar.cast .U8 f'.j2).val = f'.j2.val := by scalar_tac
  refine ⟨⟨hc.e, hc.mu⟩, ?_⟩
  simp only [before, Key.before, ea, ek, c1, c2, fixedOf, keyOf, coinOf, ofFn_fourOf]

/-! ## Wiping -/
theorem each_const {Z : Type} (f : Z → Result Z) (z : Z) (hf : ∀ x, f x = ok z) :
    ∀ l : List Z, zeroize.each f l = ok ⟨.replicate l.length z, by simp⟩
  | [] => rfl
  | x :: l => by simp [zeroize.each, hf, each_const f z hf l, List.replicate_succ]
theorem array_zeroize {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (z : Z) (hf : ∀ x, inst.zeroize x = ok z)
    (a : Std.Array Z N) : Array.Insts.ZeroizeZeroize.zeroize inst a = ok (Array.repeat N z) := by
  simp only [Array.Insts.ZeroizeZeroize.zeroize, each_const _ z hf, bind_tc_ok]
  congr 1
  exact (Array.eq_iff _ _).2 (by simp)
theorem vec_zeroize {Z : Type} (inst : zeroize.Zeroize Z) (z : Z) (hf : ∀ x, inst.zeroize x = ok z) (v : Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v = ok (alloc.vec.Vec.new Z) := by
  simp only [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, each_const _ z hf, bind_tc_ok]
/-- The coin, and the fixed values, after wiping. -/
def noCoin : session.Coin :=
  ⟨0#u64, Array.repeat 4#usize 0#u64, Array.repeat 3#usize 0#u64, Array.repeat 5#usize (Array.repeat 3#usize 0#u64)⟩
def noFixed : latent.Fixed := ⟨.new _, .new _, 0#usize, 0#usize⟩
theorem coin_zeroize (c : session.Coin) : session.Coin.Insts.ZeroizeZeroize.zeroize c = ok noCoin := by
  unfold session.Coin.Insts.ZeroizeZeroize.zeroize
  rw [array_zeroize _ 0#u64 (fun _ => rfl), array_zeroize _ 0#u64 (fun _ => rfl),
    array_zeroize _ (Array.repeat 3#usize 0#u64) (fun x => array_zeroize _ 0#u64 (fun _ => rfl) x)]
  simp only [zeroize.Zeroize.Blanket.zeroize, glaze_proof.field.Fp.Insts.CoreDefaultDefault.default, bind_tc_ok]
  rfl
theorem fixed_zeroize (f : latent.Fixed) : latent.Fixed.Insts.ZeroizeZeroize.zeroize f = ok noFixed := by
  unfold latent.Fixed.Insts.ZeroizeZeroize.zeroize
  rw [vec_zeroize _ 0#i128 (fun _ => rfl), vec_zeroize _ 0#i64 (fun _ => rfl)]
  simp only [zeroize.Zeroize.Blanket.zeroize, bind_tc_ok]
  rfl
theorem fp_zero : fp 0#u64 = 0 := by simp [fp]
theorem noCoin_words : CoinWords noCoin := by
  intro w hw
  have : w = 0#u64 := by simpa [noCoin] using hw
  rw [this]; simp [Canon]
theorem noCoin_of : coinOf noCoin = default := by
  show coinOf noCoin = ⟨0, 0, 0, 0⟩
  simp only [coinOf, noCoin, fp_zero, threeOf_repeat _ fp_zero, Coin.mk.injEq, true_and]
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩
  · rw [fourOf_get, repeat_get _ _ _ (by simp), fp_zero]; rfl
  · rw [repeat_get _ _ _ (by simp), threeOf_repeat _ fp_zero]; rfl
theorem noFixed_of : fixedOf noFixed = default := rfl

/-- The places from a up to b hold z. -/
def blank {α : Type} (a b : ℕ) (z : α) (l : List α) : List α := l.mapIdx fun k x => if a ≤ k ∧ k < b then z else x
theorem blank_self {α : Type} (a : ℕ) (z : α) (l : List α) : blank a a z l = l := by
  refine List.ext_getElem (by simp [blank]) fun j _ _ => ?_
  simp only [blank, List.getElem_mapIdx]; rw [if_neg (by omega)]
theorem blank_succ {α : Type} {a b : ℕ} (h : a ≤ b) (z : α) (l : List α) : (blank a b z l).set b z = blank a (b + 1) z l := by
  refine List.ext_getElem (by simp [blank]) fun j _ _ => ?_
  simp only [blank, List.getElem_set, List.getElem_mapIdx]
  split_ifs <;> first | rfl | omega
theorem blank_length {α : Type} (a b : ℕ) (z : α) (l : List α) : (blank a b z l).length = l.length := by simp [blank]
theorem blank_map {α β : Type} (f : α → β) (a b : ℕ) (z : α) (l : List α) : (blank a b z l).map f = blank a b (f z) (l.map f) := by
  refine List.ext_getElem (by simp [blank]) fun j _ _ => ?_
  simp only [blank, List.getElem_map, List.getElem_mapIdx, apply_ite f]
theorem blank_mem {α : Type} {a b : ℕ} {z x : α} {l : List α} (h : x ∈ blank a b z l) : x = z ∨ x ∈ l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  simp only [blank, List.getElem_mapIdx]
  split_ifs
  exacts [.inl rfl, .inr (List.getElem_mem _)]

theorem wipe_loop_spec (p : session.Pool) (a b : Usize) (hab : a.val ≤ b.val) (h1 : b.val ≤ p.coins.length)
    (h2 : p.fixed.length = p.coins.length) (h3 : p.salts.val.length = p.coins.length) :
    session.Pool.wipe_loop ⟨a, b⟩ p ⦃ p' => ∃ c f s, p' = { p with coins := c, fixed := f, salts := ⟨s⟩ } ∧
      c.val = blank a.val b.val noCoin p.coins.val ∧ f.val = blank a.val b.val noFixed p.fixed.val ∧
      s.val = blank a.val b.val (.new _) p.salts.val.val ⦄ := by
  unfold session.Pool.wipe_loop
  refine index_loop _ (fun t p' => a.val ≤ t ∧ ∃ c f s, p' = { p with coins := c, fixed := f, salts := ⟨s⟩ } ∧
    c.val = blank a.val t noCoin p.coins.val ∧ f.val = blank a.val t noFixed p.fixed.val ∧
    s.val = blank a.val t (.new _) p.salts.val.val) _ _ _ _ hab
    ⟨le_rfl, _, _, _, rfl, (blank_self ..).symm, (blank_self ..).symm, (blank_self ..).symm⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨h0, c, f, s, rfl, ec, ef, es⟩
    have lc : c.val.length = p.coins.length := by rw [ec, blank_length]
    have lf : f.val.length = p.coins.length := by rw [ef, blank_length]; exact h2
    have ls : s.val.length = p.coins.length := by rw [es, blank_length]; exact h3
    simp only [session.Pool.wipe_loop.body, e, bind_tc_ok, coin_zeroize, fixed_zeroize,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, vec_zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) 0#u8 (fun _ => rfl)]
    step as ⟨x, bx, _, ex⟩
    step as ⟨y, bY, _, ey⟩
    step as ⟨z, bz, _, ez⟩
    refine ⟨_, rfl, by omega, _, _, _, rfl, ?_, ?_, ?_⟩
    · rw [ey, ← blank_succ h0, ← ec]; simp
    · rw [ex, ← blank_succ h0, ← ef]; simp
    · rw [ez, ← blank_succ h0, ← es]; simp
  · rintro it it' p' e ⟨_, h⟩
    simp only [session.Pool.wipe_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

theorem wipe_spec (_hw : Words64) (g : session.Group) (p : session.Pool) (b : Usize) (hp : PoolWords p) (hb : b.val < p.block_seeds.val.length)
    (h1 : (b.val + 1) * g.per_block.val ≤ p.coins.length) (h2 : p.fixed.length = p.coins.length)
    (h3 : p.salts.val.length = p.coins.length) : session.Pool.wipe p b g.per_block ⦃ p' =>
      poolOf p' = (poolOf p).wipe (setting g) b.val ∧ PoolWords p' ∧ p'.state = p.state ⦄ := by
  unfold session.Pool.wipe
  have := p.coins.property
  have := p.block_seeds.val.property
  have : b.val * g.per_block.val ≤ (b.val + 1) * g.per_block.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  rw [e1] at e2
  step with wipe_loop_spec p i i2 (by omega) (by omega) h2 h3 as ⟨c, f, s, p', ep, ec, ef, es⟩
  subst ep
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
    array_zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) 0#u8 (fun _ => rfl)]
  step as ⟨x, bx, _, ex⟩
  refine ⟨?_, fun y hy => ?_, hp.link, hp.toss, hp.state⟩
  · simp only [poolOf, Pool.wipe, ec, ef, es, ex, owned, strs, blank_map, noCoin_of, noFixed_of, ei, e2, setting]
    simp [blank, List.map_set]
    refine ⟨?_, ?_, rfl, ?_⟩ <;> congr!
  · rw [ec] at hy
    exact (blank_mem hy).elim (· ▸ noCoin_words) (hp.coins y)

end Refine.Glaze
