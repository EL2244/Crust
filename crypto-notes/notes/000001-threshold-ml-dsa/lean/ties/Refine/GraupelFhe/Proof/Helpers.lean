import Refine.GraupelFhe.Proof.Slices
import Refine.GraupelFhe.Proof.Hom
/-! # The helpers of Ring: orders of slots, residues, scaled constants and fractions -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

@[step] theorem zeros_spec (n : Usize) : opening.zeros n ⦃ r => r.val.val = List.replicate n.val 0#u32 ⦄ := by
  unfold opening.zeros
  step as ⟨v, hv⟩
  simp [zeroize.Zeroizing.new, hv]
@[step] theorem gather_spec (out row : Slice U32) (order : Array U8 256#usize) (ho : out.val.length = 256)
    (hr : row.val.length = 256) : opening.gather out row order ⦃ r => r.val.length = 256 ∧
      ∀ j < 256, r.val[j]! = row.val[order.val[j]!.val]! ⦄ := by
  unfold opening.gather opening.gather_loop
  rw [row_eq]
  step; step
  refine spec_mono (slice_fill _ (fun j v => v = row.val[order.val[j]!.val]!) _ out (by simp [ho]) ?_ ?_) fun r h => ⟨h.1.trans ho, h.2⟩
  · intro i it it' x hi e hx _
    simp only [opening.gather_loop.body, e, bind_tc_ok]
    step with array_at as ⟨o, eo⟩
    step as ⟨c, ec⟩
    have hc : c.val = o.val := by scalar_tac
    step with slice_at as ⟨v, ev⟩
    step as ⟨s, es⟩
    simp only [es, ev, hc, eo]
  · intro it it' x e; simp [opening.gather_loop.body, e]
@[step] theorem scatter_spec (row slots : Slice U32) (order : Array U8 256#usize) (hr : row.val.length = 256)
    (hs : slots.val.length = 256) (ho : ∀ j < 256, ∀ j' < 256, order.val[j]! = order.val[j']! → j = j') :
    opening.scatter row slots order ⦃ r => r.val.length = 256 ∧ ∀ j < 256, r.val[order.val[j]!.val]! = slots.val[j]! ⦄ := by
  unfold opening.scatter opening.scatter_loop
  rw [row_eq]
  step; step
  refine Rust.index_loop _ (fun k x => x.val.length = 256 ∧ ∀ j < k, x.val[order.val[j]!.val]! = slots.val[j]!) _ _ _ row
    (by simp) ⟨hr, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1⟩
    simp only [opening.scatter_loop.body, e, bind_tc_ok]
    step with slice_at as ⟨v, ev⟩
    step with array_at as ⟨o, eo⟩
    step as ⟨c, ec⟩
    have hc : c.val = o.val := by scalar_tac
    step as ⟨s, es⟩
    have hi' : i.val < 256 := by simpa using hi
    have hl : c.val < x.val.length := by scalar_tac
    refine ⟨s, rfl, by simp [es, h0], fun j hj => ?_⟩
    by_cases d : j = i.val
    · subst d; rw [← eo, ← hc, es, ← ev]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl]
    · have : c.val ≠ order.val[j]!.val := fun h => d (ho j (by omega) i hi' (by rw [← eo]; scalar_tac))
      rw [← h1 j (by omega), es]
      simp only [Slice.set_val_eq, List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne this,
        List.getElem!_eq_getElem?_getD (l := x.val)]
  · rintro it it' x e h; simp only [opening.scatter_loop.body, e, bind_tc_ok]; exact ⟨x, rfl, h⟩
@[step] theorem reduce_slice_spec (out : Slice U32) (x : Slice I64) (q : U64) (hq : 2 < q.val) (hq' : q.val < 2 ^ 30)
    (hl : out.val.length ≤ x.val.length) (hx : ∀ k < out.val.length, |x.val[k]!.val| < 2 ^ 62) :
    opening.reduce out x q ⦃ r => Res (p := q.val) r.val out.val.length fun k => (x.val[k]!.val : ℤ) ⦄ := by
  unfold opening.reduce opening.reduce_loop
  step; step as ⟨rec, hrec⟩
  have : NeZero q.val := ⟨by omega⟩
  refine spec_mono (slice_fill _ (fun j v => v.val = ((x.val[j]!.val : ℤ) : ZMod q.val).val) _ out (by simp) ?_ ?_)
    fun r h => ⟨h.1, by simpa using h.2⟩
  · intro i it it' y hi e hy _
    have hi' : i.val < out.val.length := by simpa using hi
    simp only [opening.reduce_loop.body, e, bind_tc_ok]
    step with slice_at as ⟨v, ev⟩
    have h1 : |v.val| < 2 ^ 62 := ev ▸ hx i hi'
    have h2 : rec.val = (2 ^ 64 - 1) / q.val := by rw [hrec]; rfl
    step with residue_spec as ⟨w, ew⟩
    step as ⟨s, es⟩
    refine ⟨w, ?_, by rw [es]⟩
    have := ZMod.val_intCast (n := q.val) x.val[i.val]!.val
    rw [← ev, ← ew] at this
    rw [← ev]; exact_mod_cast this.symm
  · intro it it' x e; simp [opening.reduce_loop.body, e]
theorem product_all (den : U64) (hd : 0 < den.val) : opening.product_but 0#u64 den ⦃ r => r.val = Q % den.val ⦄ := by
  unfold opening.product_but opening.product_but_loop
  rw [limbs_eq]
  refine Rust.index_loop _ (fun k x => x.val % den.val = (∏ i ∈ range k, prime i) % den.val ∧ (0 < k → x.val < den.val)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' x hi e ⟨h0, -⟩
    have hi' : i.val < 6 := by simpa using hi
    simp only [opening.product_but_loop.body, e, bind_tc_ok]
    step with array_at as ⟨v, ev⟩
    have hv : v.val = prime i := by rw [ev, primes_val _ hi']
    have := (prime_prime i (by omega)).pos
    rw [if_pos (by simp only [bne_iff_ne]; intro h; rw [h] at hv; simp at hv; omega)]
    step with array_at as ⟨v', ev'⟩
    step as ⟨w, ew⟩
    step as ⟨y, ey⟩
    refine ⟨y, rfl, ?_, fun _ => ey ▸ Nat.mod_lt _ hd⟩
    rw [ey, ew, ev', primes_val _ hi', prod_range_succ, Nat.mod_mod, Nat.mul_mod, h0, Nat.mod_mod, ← Nat.mul_mod]
  · rintro it it' x e ⟨h0, h1⟩
    simp only [opening.product_but_loop.body, e, bind_tc_ok]
    refine ⟨x, rfl, ?_⟩
    rw [← Nat.mod_eq_of_lt (h1 (by simp)), h0]; congr 1
theorem round_half (a d : ℕ) : (2 * a + d) / (2 * d) = (a + d / 2) / d := by
  rw [← Nat.div_div_eq_div_mul]; congr 1; omega
@[step] theorem scaled_spec (num den : U64) (hd : den.val < 2 ^ 63) (hq : Nat.Coprime den.val Q) :
    opening.scaled num den ⦃ r => ∀ i < 6, r.val[i]!.val = (2 * Q * num.val + den.val) / (2 * den.val) % prime i ⦄ := by
  have h0 : 0 < den.val := Nat.pos_of_ne_zero fun h => by rw [h] at hq; revert hq; decide +kernel
  unfold opening.scaled opening.scaled_loop
  step with product_all as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  have := Nat.mod_lt (a.val * b.val) h0
  step as ⟨d, ed⟩
  step as ⟨f, ef⟩
  step as ⟨rest, er⟩
  have hrest : rest.val = (Q * num.val + den.val / 2) % den.val := by
    rw [er, ef, ec, ea, eb, ed, ← Nat.mul_mod, Nat.mod_add_mod]
  rw [limbs_eq]
  refine spec_mono (Rust.fill_loop _ (fun i v => v.val = (2 * Q * num.val + den.val) / (2 * den.val) % prime i) _ _ _
    (by simp) (by simp) ?_ ?_) fun r h i hi => h.1 i (by simp) (by simpa using hi)
  · intro i it it' x _ hi e _ _
    have hi' : i.val < 6 := by simpa using hi
    simp only [opening.scaled_loop.body, e, bind_tc_ok]
    step with array_at as ⟨p, ep⟩
    have hp : p.val = prime i := by rw [ep, primes_val _ hi']
    have hpp : p.val.Prime := hp ▸ prime_prime i (by omega)
    have hb : 2 < p.val ∧ p.val < 2 ^ 30 := by rw [hp]; revert hi'; generalize i.val = j; revert j; decide +kernel
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have := Nat.mod_lt i1.val hpp.pos
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have := Nat.mod_lt rest.val hpp.pos
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨y, ey⟩
    refine ⟨i8, ?_, by rw [ey]⟩
    have : Fact p.val.Prime := ⟨hpp⟩
    have hne : (den.val : ZMod p.val) ≠ 0 := fun h => by
      have := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 h) (hp ▸ prime_dvd_Q hi')
      rw [hq] at this; exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
    have hQ : (Q : ZMod p.val) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hp ▸ prime_dvd_Q hi')
    rw [← hp, mul_assoc, round_half, e8, ← ZMod.val_natCast, ← ZMod.val_natCast]
    congr 1
    have hdiv := congrArg (Nat.cast : ℕ → ZMod p.val) (Nat.div_add_mod (Q * num.val + den.val / 2) den.val)
    rw [← hrest] at hdiv
    push_cast [hQ] at hdiv
    have h6 : (i6.val : ZMod p.val) = (den.val / 2 : ℕ) - rest.val := by
      rw [e6, ZMod.natCast_mod, e5, Nat.cast_sub (by omega), e3, e4, e2, e1]; simp
    rw [Nat.cast_mul, h6, e7, ZMod.natCast_zmod_val]
    field_simp
    linear_combination -hdiv
  · intro it it' x e; simp [opening.scaled_loop.body, e]
theorem add_fractions_spec (out : Slice U128) (y : Slice U32) (p : U64) (hp : 0 < p.val) (hp' : p.val < 2 ^ 30)
    (hl : out.val.length ≤ y.val.length) : opening.add_fractions out y p ⦃ r => r.val.length = out.val.length ∧
      ∀ k < out.val.length, r.val[k]!.val = (out.val[k]!.val + partFraction p.val y.val[k]!.val) % 2 ^ 128 ⦄ := by
  unfold opening.add_fractions opening.add_fractions_loop
  step
  step as ⟨c1, e1⟩
  have h1 : c1.val = p.val := by scalar_tac
  step as ⟨high, eh⟩
  step as ⟨c2, e2⟩
  have h2 : c2.val = p.val := by scalar_tac
  step as ⟨m, em⟩
  have hm : m.val < p.val := by rw [em, h2]; exact Nat.mod_lt _ hp
  step as ⟨m1, em1⟩
  step as ⟨m2, em2⟩
  step as ⟨c3, e3⟩
  have h3 : c3.val = p.val := by scalar_tac
  step as ⟨low, el⟩
  have hmax : U128.rMax = 2 ^ 128 - 1 := rfl
  have hm2 : m2.val = m1.val * 2 ^ 64 := by
    rw [em2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  have hlow : low.val ≤ 2 ^ 64 := by
    rw [el, h3, hm2]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))
  refine spec_mono (slice_fill _ (fun k v => v.val = (out.val[k]!.val + partFraction p.val y.val[k]!.val) % 2 ^ 128) _ out
    (by simp) ?_ ?_) fun r h => ⟨h.1, by simpa using h.2⟩
  · intro i it it' x hi e hx hxi
    have hi' : i.val < out.val.length := by simpa using hi
    simp only [opening.add_fractions_loop.body, e, bind_tc_ok]
    step with slice_at as ⟨v, ev⟩
    step as ⟨w, ew⟩
    have hw : w.val = v.val := by scalar_tac
    step with slice_at as ⟨o, eo⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    step as ⟨d, ed⟩
    step as ⟨f, ef⟩
    step as ⟨s, es⟩
    refine ⟨f, ?_, by rw [es]⟩
    have hc : c.val = v.val * low.val := by
      have : v.val * low.val < 2 ^ 128 := lt_of_le_of_lt (Nat.mul_le_mul (show v.val ≤ 2 ^ 32 by scalar_tac) hlow) (by norm_num)
      rw [ec, core.num.U128.wrapping_mul_val_eq, hw]; exact Nat.mod_eq_of_lt (by scalar_tac)
    have hs : UScalar.size .U128 = 2 ^ 128 := by scalar_tac
    rw [ef, core.num.U128.wrapping_add_val_eq, eb, core.num.U128.wrapping_add_val_eq, ea, core.num.U128.wrapping_mul_val_eq,
      ed, hc, hw, hs, eo, hxi, ← ev, partFraction, el, hm2, em1, em, eh, h1, h2, h3, hmax, Nat.shiftRight_eq_div_pow,
      Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]
  · intro it it' x e; simp [opening.add_fractions_loop.body, e]
/-- The sum over the limbs of y_i / p_i. -/
@[step] theorem sum_fractions_spec (y : Slice U32) (count : Usize) (n : ℕ) (hy : y.val.length = 6 * n) (hn : count.val ≤ n)
    (hp : ∀ i < 6, ∀ k < count.val, y.val[n * i + k]!.val < prime i) :
    opening.sum_fractions y count ⦃ r => r.val.val.length = count.val ∧ ∀ k < count.val,
      r.val.val[k]!.val = (∑ i ∈ range 6, partFraction (prime i) y.val[n * i + k]!.val) % 2 ^ 128 ⦄ := by
  unfold opening.sum_fractions opening.sum_fractions_loop
  rw [limbs_eq]
  step as ⟨m, em⟩
  have hm : m.val = n := by scalar_tac
  step as ⟨v, ev, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine Rust.index_loop _ (fun j x => x.val.val.length = count.val ∧ ∀ k < count.val,
      x.val.val[k]!.val = (∑ i ∈ range j, partFraction (prime i) y.val[n * i + k]!.val) % 2 ^ 128) _ _ _ _ (by simp)
    ⟨by simp [ev], fun k hk => by simp [ev, hk]⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1⟩
    have hi' : i.val < 6 := by simpa using hi
    have hb : i.val * n + n ≤ 6 * n := by nlinarith
    simp only [opening.sum_fractions_loop.body, e, bind_tc_ok, zz_mut, alloc.vec.Vec.deref_mut, lift]
    step as ⟨a, ea⟩
    step with from_read as ⟨s, es⟩
    step with array_at as ⟨p, ep⟩
    have hp : p.val = prime i := by rw [ep, primes_val _ hi']
    have hb' : 0 < p.val ∧ p.val < 2 ^ 30 := by rw [hp]; revert hi'; generalize i.val = j; revert j; decide +kernel
    have h0' : x.val.slice.val.length = count.val := h0
    have hl : x.val.slice.val.length ≤ s.val.length := by rw [h0', es, List.length_drop, ea, hm, hy]; omega
    step with add_fractions_spec as ⟨u, hu, hu'⟩
    refine ⟨_, rfl, hu.trans h0', fun k hk => ?_⟩
    show u.val[k]!.val = _
    have h2 : x.val.slice.val[k]!.val = _ := h1 k hk
    rw [hu' k (by omega), sum_range_succ, h2, Nat.mod_add_mod, hp, es, ea, hm, Nat.mul_comm n i.val]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  · rintro it it' x e h; simp only [opening.sum_fractions_loop.body, e, bind_tc_ok]; exact ⟨x, rfl, h⟩

end Refine.GraupelFhe
