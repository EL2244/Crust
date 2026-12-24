import Sylvanite.Proof.Impl.Pack
import Sylvanite.Proof.Impl.Zq
/-! `compress` and `decompress` compute their specifications. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Pack
variable {z : zq.Zq} {q : ℕ}

/-- The quotient modulo `2^d` from the remainder and the inverse of `q`. -/
theorem quot_low {q d x r qi : ℕ} (hq : q % 2 = 1) (hd : d ≤ 32) (hi : qi * q % 2 ^ 32 = 1)
    (hr : r = (2 ^ d * x + q / 2) % q) (hb : r ≤ 2 ^ 64) :
    (q / 2 + (2 ^ 64 - r)) % 2 ^ 64 * qi % 2 ^ 64 % 2 ^ d = compress q d x := by
  have e : (2 ^ (d + 1) * x + q) / (2 * q) = (2 ^ d * x + q / 2) / q := by
    rw [← Nat.div_div_eq_div_mul, pow_succ', mul_assoc]; congr 1; omega
  have h := Nat.div_add_mod (2 ^ d * x + q / 2) q
  rw [compress, e, ← ZMod.natCast_eq_natCast_iff', ← hr] at *
  generalize (2 ^ d * x + q / 2) / q = k at *
  have d32 : 2 ^ d ∣ 2 ^ 32 := pow_dvd_pow _ hd
  have d64 : 2 ^ d ∣ 2 ^ 64 := pow_dvd_pow _ (by omega)
  have m (a n : ℕ) (hn : 2 ^ d ∣ n) : ((a % n : ℕ) : ZMod (2 ^ d)) = a :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hn)
  have z64 : ((2 ^ 64 : ℕ) : ZMod (2 ^ d)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d64
  have h1 := congrArg (Nat.cast : ℕ → ZMod (2 ^ d)) hi
  have h2 := congrArg (Nat.cast : ℕ → ZMod (2 ^ d)) h
  rw [m _ _ d32, Nat.cast_mul, Nat.cast_one] at h1
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self] at h2
  rw [m _ _ d64, Nat.cast_mul, m _ _ d64, Nat.cast_add, Nat.cast_sub hb, z64]
  linear_combination (k : ZMod (2 ^ d)) * h1 - qi * h2

theorem one_shl (d : U32) (hd : d.val ≤ 32) : 1#u64 <<< d ⦃ (r : U64) => r.val = 2 ^ d.val ⦄ := by
  step as ⟨r, hr, _⟩
  have : 2 ^ d.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hd
  rw [hr, Nat.shiftLeft_eq, size64, one_mul, Nat.mod_eq_of_lt (by omega)]

theorem compress_tw_spec (h : Zq.WF z q) {w : zq.Tw} (x : U64) (d : U32)
    (hw : Tw.Rep q w (2 ^ d.val)) (hx : x.val < q) (hd : d.val ≤ 32) :
    pack.compress_tw z w x d ⦃ r => r.val = compress q d.val x.val ⦄ := by
  unfold pack.compress_tw
  have := h.lt; have := h.gt
  step as ⟨a, ha, _⟩
  rw [Nat.shiftRight_eq_div_pow, h.q_eq, pow_one] at ha
  step with mul_tw_spec h hw as ⟨i, b1, b2⟩
  step with add_spec h as ⟨r, r1, r2⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with one_shl as ⟨i3, hi3⟩
  have : 0 < 2 ^ d.val := by positivity
  step as ⟨i4, hi4⟩
  rw [UScalar.val_and, hi4, hi3, Nat.and_two_pow_sub_one_eq_mod, hi2, wmul, hi1, wsub, ha]
  refine quot_low h.ok.odd hd h.qi_eq ?_ (by omega)
  rw [← Nat.mod_eq_of_lt r1, ← ZMod.natCast_eq_natCast_iff', r2, b2, ha]
  push_cast; rfl

@[step] theorem decompress_spec (h : Zq.WF z q) (y : U64) (d : U32) (h1 : 1 ≤ d.val) (hd : d.val ≤ 32)
    (hy : y.val < 2 ^ d.val) : pack.decompress z y d ⦃ r => r.val = decompress q d.val y.val ⦄ := by
  unfold pack.decompress
  have := h.lt; have := u64_max
  have p1 : 2 ^ d.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hd
  have p2 : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by rw [← pow_succ']; congr 1; omega
  have p3 : 2 ^ 32 = 2 ^ (32 - d.val) * 2 ^ d.val := by rw [← pow_add]; congr 1; omega
  step as ⟨l, hl, _⟩
  have el : l.val = q % 2 ^ 32 := by
    rw [hl, UScalar.val_and, h.q_eq]; exact Nat.and_two_pow_sub_one_eq_mod q 32
  have ec := h.c_eq
  have b1 : l.val * y.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have b2 : z.c.val * y.val * 2 ^ (32 - d.val) ≤ 2 ^ 16 * 2 ^ 32 := by
    rw [mul_assoc]; refine Nat.mul_le_mul (by omega) ?_
    rw [p3, mul_comm]; exact Nat.mul_le_mul_left _ hy.le
  have b3 : z.c.val * y.val ≤ 2 ^ 16 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with one_shl as ⟨i3, hi3⟩
  rw [hi2] at hi3
  step as ⟨lo, hlo⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6, _⟩
  step as ⟨i7, hi7, _⟩
  rw [Nat.shiftLeft_eq, size64, hi4, hi5, Nat.mod_eq_of_lt (by omega)] at hi6
  rw [Nat.shiftRight_eq_div_pow] at hi7
  have b4 : i7.val ≤ lo.val / 2 := hi7 ▸ Nat.div_le_div_left (by omega) (by omega)
  have := u64_lt lo
  step as ⟨r, hr⟩
  have e : 2 * q * y.val + 2 ^ d.val =
      2 * (lo.val + 2 ^ d.val * (z.c.val * y.val * 2 ^ (32 - d.val))) := by
    have := Nat.div_add_mod q (2 ^ 32)
    rw [← ec, ← el, p3] at this
    rw [hlo, hi1, hi3, mul_add, mul_add, ← p2]
    conv_lhs => rw [← this]
    ring
  rw [hr, hi6, hi7, decompress, e, pow_succ', Nat.mul_div_mul_left _ _ (by omega),
    Nat.add_mul_div_left _ _ (by positivity), add_comm]

/-- A loop that writes `f a[i]` at each position. -/
theorem map_loop (a : Slice U64) (g : U64 → Result U64) (f : ℕ → ℕ) (P : ℕ → Prop)
    (hg : ∀ x : U64, P x.val → g x ⦃ r => r.val = f x.val ⦄) (ha : ∀ y ∈ nats a.val, P y)
    (r : alloc.vec.Vec U64) (hr : r.val.length = a.val.length) :
    loop (fun (p : alloc.vec.Vec U64 × Usize) =>
      if p.2 < a.len then do
        let x ← Slice.index_usize a p.2
        let y ← g x
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U64) p.1 p.2
        let j ← p.2 + 1#usize
        Result.ok (ControlFlow.cont (back y, j))
      else Result.ok (ControlFlow.done p.1)) (r, 0#usize) ⦃ o => nats o.val = (nats a.val).map f ⦄ := by
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec U64 × Usize) => a.val.length - p.2.val)
    (fun p => p.2.val ≤ a.val.length ∧ p.1.val.length = a.val.length ∧
      ∀ j < p.2.val, p.1.val[j]!.val = f a.val[j]!.val)
  · rintro ⟨v, i⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    split
    · have hi : i.val < a.val.length := by scalar_tac
      step as ⟨x, hx⟩
      have := hg x (ha _ (hx ▸ List.mem_map_of_mem (List.getElem_mem hi)))
      step with this as ⟨y, hy⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨i1, hi1⟩
      subst hback
      refine ⟨by omega, by simpa using a2, fun j hj => ?_, by omega⟩
      rw [alloc.vec.Vec.set_val_eq, get_set v.val y (by omega) j]
      split_ifs with c
      · rw [c, hy, hx, getElem!_pos a.val i.val hi]
      · exact a3 j (by omega)
    · have hi : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      apply List.ext_getElem (by simp [a2])
      intro j h1 h2
      have h3 : j < a.val.length := by simpa using h2
      have := a3 j (by omega)
      rw [getElem!_pos v.val j (by omega), getElem!_pos a.val j h3] at this
      simp only [List.getElem_map, this]
  · exact ⟨by simp, hr, by simp⟩

@[step] theorem compress_vec_spec (h : Zq.WF z q) (a : Slice U64) (d : U32) (ha : Bd q a.val)
    (hd : d.val ≤ 32) :
    pack.compress_vec z a d ⦃ r => nats r.val = (nats a.val).map (compress q d.val) ⦄ := by
  unfold pack.compress_vec
  have : 2 ^ d.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hd
  step with one_shl as ⟨i, hi⟩
  step with tw_spec h as ⟨t, ht⟩
  step as ⟨r, hr⟩
  exact map_loop a _ _ (· < q) (fun x hx => compress_tw_spec h x d (by simpa [hi] using ht) hx hd)
    (Bd_iff.1 ha) r (by simp [hr])

@[step] theorem decompress_vec_spec (h : Zq.WF z q) (a : Slice U64) (d : U32) (h1 : 1 ≤ d.val)
    (hd : d.val ≤ 32) (ha : Bd (2 ^ d.val) a.val) :
    pack.decompress_vec z a d ⦃ r => nats r.val = (nats a.val).map (decompress q d.val) ⦄ := by
  unfold pack.decompress_vec
  step as ⟨r, hr⟩
  exact map_loop a _ _ (· < 2 ^ d.val) (fun x hx => decompress_spec h x d h1 hd hx)
    (Bd_iff.1 ha) r (by simp [hr])

end Sylvanite.Impl.Pack
