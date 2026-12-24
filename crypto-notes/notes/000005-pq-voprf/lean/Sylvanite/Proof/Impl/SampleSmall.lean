import Sylvanite.Gen.Sample
import Sylvanite.Spec.Sample
/-! The Rust bit, binomial and shuffle samplers compute the functions of Spec/Sample.lean. -/
open Aeneas Aeneas.Std sylvanite_core Sylvanite.Spec.Sample

namespace Sylvanite.Impl.Sample

theorem bit_eq (coins : Slice U64) (i : ℕ) (h : i / 64 < coins.val.length) :
    bit (coins.val.map (·.bv)) i = coins.val[i / 64].val / 2 ^ (i % 64) % 2 := by
  unfold bit
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, BitVec.getLsbD,
    Nat.toNat_testBit]
  rfl

theorem and_one (x : U64) : (x &&& 1#u64).val = x.val % 2 := by
  simp only [UScalar.val_and]
  exact Nat.and_one_is_mod x.val

theorem get_set {α} [Inhabited α] (b : Slice α) (j : Usize) (x : α) (hj : j.val < b.length)
    (t : ℕ) : (b.set j x).val[t]! = if t = j.val then x else b.val[t]! := by
  simp only [Slice.set_val_eq]
  split_ifs with h
  · subst h; simp [getElem!_pos, hj]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem map_eq_range {α β} [Inhabited α] (l : List α) (f : α → β) (g : ℕ → β)
    (h : ∀ t < l.length, f l[t]! = g t) : l.map f = (List.range l.length).map g := by
  refine List.ext_getElem (by simp) fun t h1 _ => ?_
  have ht : t < l.length := by simpa using h1
  simpa [getElem!_pos, ht] using h t ht

@[step] theorem bits_spec (coins : Slice U64) (out : Slice U64)
    (h : out.length ≤ 64 * coins.length) :
    sample.bits coins out ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = bits out.length (coins.val.map (·.bv)) ⦄ := by
  unfold sample.bits sample.bits_loop
  apply loop.spec_decr_nat (fun (p : Slice U64 × Usize) => out.length - p.2.val)
    (fun p => p.1.length = out.length ∧ p.2.val ≤ out.length ∧
      ∀ t < p.2.val, p.1.val[t]!.val = bit (coins.val.map (·.bv)) t)
  · rintro ⟨b, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sample.bits_loop.body
    step*
    · have hj : j.val < b.length := by scalar_tac
      subst s_post
      refine ⟨by simpa using h1, by omega, fun t ht => ?_, by omega⟩
      rw [get_set _ _ _ hj]
      split_ifs with e
      · subst e
        rw [bit_eq _ _ (by scalar_tac), i6_post, and_one, i5_post, Nat.shiftRight_eq_div_pow,
          i3_post]
        simp only [i2_post, i4_post]
      · exact h3 t (by omega)
    · have hj : j.val = b.length := by scalar_tac
      exact ⟨h1, h1 ▸ map_eq_range _ _ _ fun t ht => h3 t (hj ▸ ht)⟩
  · simp

@[step] theorem index_below_spec (w : U64) (n : U32) :
    sample.index_below w n ⦃ r => r.val = indexBelow w.bv n.val ⦄ := by
  unfold sample.index_below
  have hw : w.val < 2 ^ 64 := by scalar_tac
  have hn : n.val < 2 ^ 32 := by scalar_tac
  have hm : ∀ a, a < 2 ^ 32 → a * n.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := fun a ha =>
    Nat.mul_le_mul (by omega) (by omega)
  have h0 := hm (w.val % 2 ^ 32) (by omega)
  have h1 := hm (w.val / 2 ^ 32) (by omega)
  have hs : w.val * n.val = w.val % 2 ^ 32 * n.val + 2 ^ 32 * (w.val / 2 ^ 32 * n.val) := by
    rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
  step as ⟨n1, hn1⟩
  replace hn1 : n1.val = n.val := by rw [hn1]; simp
  step as ⟨i, hi, _⟩
  replace hi : i.val = w.val % 2 ^ 32 := by
    rw [hi, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod w.val 32
  step as ⟨i1, hi1⟩
  · rw [hi, hn1]; scalar_tac
  step as ⟨c, hc, _⟩
  step as ⟨i2, hi2, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hc hi2
  step as ⟨i3, hi3⟩
  · rw [hi2, hn1]; scalar_tac
  rw [hi, hn1] at hi1
  rw [hi2, hn1] at hi3
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  rw [Nat.shiftRight_eq_div_pow] at hi5
  have e : indexBelow w.bv n.val = w.val * n.val / 2 ^ 64 := rfl
  rw [e, hs, UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  omega

@[step] theorem eq_mask_spec (a b : U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    sample.eq_mask a b ⦃ r => r.bv = if a = b then BitVec.allOnes 32 else 0 ⦄ := by
  unfold sample.eq_mask
  step*
  have hx : i.val < 2 ^ 31 := by rw [i_post, UScalar.val_xor]; exact Nat.xor_lt_two_pow ha hb
  have h1 : i1.val = (i.val + (2 ^ 32 - 1)) % 2 ^ 32 := by
    rw [i1_post]; simp [U32.size, U32.numBits]
  have hz : i.val = 0 ↔ a = b := by
    rw [i_post, UScalar.val_xor, Nat.xor_eq_zero_iff]; exact ⟨fun h => by scalar_tac, fun h => h ▸ rfl⟩
  rw [Nat.shiftRight_eq_div_pow] at i2_post
  subst i3_post
  split_ifs with e
  · have : i3 = 1#u32 := by have := hz.2 e; scalar_tac
    rw [this]; rfl
  · have : i3 = 0#u32 := by have := mt hz.1 e; scalar_tac
    rw [this]; rfl

theorem u32_ext {a b : U32} (h : a.bv = b.bv) : a = b := U32.bv_eq_imp_eq _ _ h

@[step] theorem put_secret_spec (v : Slice U32) (i : Usize) (j top : U32) (hi : i.val ≤ v.length)
    (hi' : i.val ≤ 2 ^ 31) (hj : j.val < 2 ^ 31) :
    sample.put_secret v i j top ⦃ d r =>
      r.val = (if j.val < i.val then v.val.set j.val top else v.val) ∧
      d.bv = if j.val < i.val then v.val[j.val]!.bv ^^^ top.bv else 0 ⦄ := by
  unfold sample.put_secret sample.put_secret_loop
  apply loop.spec_decr_nat (fun (p : Slice U32 × U32 × Usize) => i.val - p.2.2.val)
    (fun p => p.2.2.val ≤ i.val ∧
      p.1.val = (if j.val < p.2.2.val then v.val.set j.val top else v.val) ∧
      p.2.1.bv = if j.val < p.2.2.val then v.val[j.val]!.bv ^^^ top.bv else 0)
  · rintro ⟨b, d0, t⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hb : b.length = v.length := by simp only [Slice.length, h2]; split <;> simp
    unfold sample.put_secret_loop.body
    step*
    · have ht : t.val < i.val := by scalar_tac
      have h2' : i2.val = t.val := by
        rw [i2_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      replace i1_post1 : i1.bv = a.bv ^^^ top.bv := i1_post1
      replace d_post1 : d.bv = i1.bv &&& i3.bv := d_post1
      replace i4_post1 : i4.bv = a.bv ^^^ d.bv := i4_post1
      replace diff1_post1 : diff1.bv = d0.bv ||| d.bv := diff1_post1
      rw [s_post, Slice.set_val_eq, diff1_post1, t1_post]
      by_cases e : i2 = j
      · have ej : j.val = t.val := by rw [← e, h2']
        rw [if_pos e] at i3_post
        rw [i3_post, BitVec.and_allOnes, i1_post1] at d_post1
        have h4 : i4 = top := by
          apply u32_ext
          rw [i4_post1, d_post1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        rw [if_neg (by omega)] at h2 h3
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [if_pos (by omega), h4, h2, ej]
        · rw [if_pos (by omega), h3, d_post1, a_post, ej, getElem!_pos v.val _ (ht.trans_le hi)]
          simp [h2]
      · have ej : j.val ≠ t.val := fun h => e (by scalar_tac)
        rw [if_neg e] at i3_post
        have hd : d.bv = 0 := by rw [d_post1, i3_post]; simp
        have h4 : i4 = a := by apply u32_ext; rw [i4_post1, hd]; simp
        have hc : (j.val < t.val + 1) = (j.val < t.val) := propext (by omega)
        refine ⟨by omega, ?_, ?_, by omega⟩
        · simp only [hc]; rw [h4, a_post, List.set_getElem_self, h2]
        · simp only [hc]; rw [hd, ← h3]; simp
    · have : t.val = i.val := by scalar_tac
      exact ⟨this ▸ h2, this ▸ h3⟩
  · simp

@[step] theorem swap_secret_spec (v : Slice U32) (i : Usize) (j : U32) (hi : i.val < v.length)
    (hi' : i.val < 2 ^ 31) (hj : j.val ≤ i.val) :
    sample.swap_secret v i j ⦃ r => r.val = swapAt v.val i.val j.val ⦄ := by
  unfold sample.swap_secret
  step as ⟨top, htop⟩
  step as ⟨diff, v1, hv, hd⟩
  have hl : v1.length = v.length := by simp only [Slice.length, hv]; split <;> simp
  step as ⟨x, _, hx⟩
  replace hx : x.bv = top.bv ^^^ diff.bv := hx
  step as ⟨s, hs⟩
  have ht : v.val[i.val]! = top := by rw [htop, getElem!_pos]
  rw [hs, Slice.set_val_eq, swapAt, ht, hv]
  split_ifs at hd ⊢ with e
  · congr 1
    apply u32_ext
    rw [hx, hd, BitVec.xor_comm _ top.bv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · have ej : j.val = i.val := by omega
    have : x = top := by apply u32_ext; rw [hx, hd]; simp
    rw [ej, ht, this, List.set_set]

theorem indexBelow_lt (w : BitVec 64) {n : ℕ} (hn : 0 < n) : indexBelow w n < n := by
  unfold indexBelow
  rw [Nat.div_lt_iff_lt_mul (by norm_num), mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right w.isLt hn

@[step] theorem shuffle_spec (coins : Slice U64) (v : Slice U32) (h : v.length ≤ coins.length)
    (hv : v.length ≤ 2 ^ 31) :
    sample.shuffle coins v ⦃ r => r.length = v.length ∧
      r.val = shuffle (coins.val.map (·.bv)) v.val ⦄ := by
  unfold sample.shuffle sample.shuffle_loop
  apply loop.spec_decr_nat (fun (p : Slice U32 × Usize) => v.length - p.2.val)
    (fun p => p.1.length = v.length ∧ p.2.val ≤ v.length ∧
      p.1.val = (List.range p.2.val).foldl (fun u i =>
        swapAt u i (indexBelow ((coins.val.map (·.bv)).getD i 0) (i + 1))) v.val)
  · rintro ⟨b, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sample.shuffle_loop.body
    dsimp only
    split
    · have hi : i.val < v.length := by scalar_tac
      step as ⟨w, hw⟩
      step as ⟨i3, hi3⟩
      replace hi3 : i3.val = i.val := by
        rw [hi3, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
      step as ⟨i4, hi4⟩
      step as ⟨j, hj⟩
      have := indexBelow_lt w.bv (n := i4.val) (by omega)
      step as ⟨v1, hv1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by simpa [Slice.length, hv1, swapAt] using h1, by omega, ?_, by omega⟩
      rw [hi5, List.range_succ, List.foldl_append, ← h3, hv1, hj, hi4, hi3, hw]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [List.getD_eq_getElem _ _ (by simpa using hi.trans_le h), List.getElem_map]
    · have : i.val = v.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h1, by rw [h3, this]; rfl⟩
  · simp

theorem hcast_small (x : U64) (h : x.val ≤ 2) : (UScalar.hcast .I64 x).val = x.val := by
  have : x = 0#u64 ∨ x = 1#u64 ∨ x = 2#u64 := by scalar_tac
  rcases this with rfl | rfl | rfl <;> rfl

@[step] theorem cbd2_spec (coins : Slice U64) (out : Slice I64)
    (h : out.length ≤ 16 * coins.length) :
    sample.cbd2 coins out ⦃ r => r.length = out.length ∧
      r.val.map (·.val) = cbd2 out.length (coins.val.map (·.bv)) ⦄ := by
  unfold sample.cbd2 sample.cbd2_loop
  apply loop.spec_decr_nat (fun (p : Slice I64 × Usize) => out.length - p.2.val)
    (fun p => p.1.length = out.length ∧ p.2.val ≤ out.length ∧
      ∀ t < p.2.val, p.1.val[t]!.val = (bit (coins.val.map (·.bv)) (4 * t) : ℤ) +
        bit (coins.val.map (·.bv)) (4 * t + 1) - bit (coins.val.map (·.bv)) (4 * t + 2) -
        bit (coins.val.map (·.bv)) (4 * t + 3))
  · rintro ⟨b, j⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold sample.cbd2_loop.body
    dsimp only
    split
    · have hj : j.val < b.length := by scalar_tac
      step as ⟨i2, hi2⟩
      step as ⟨w, hw⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨v, hv, _⟩
      step as ⟨b0, hb0, _⟩
      step as ⟨v1, hv1, _⟩
      step as ⟨b1, hb1, _⟩
      rw [and_one] at hb0 hb1
      step as ⟨p, hp⟩
      step as ⟨p', hp'⟩
      step as ⟨v2, hv2, _⟩
      step as ⟨b2, hb2, _⟩
      step as ⟨v3, hv3, _⟩
      step as ⟨b3, hb3, _⟩
      rw [and_one] at hb2 hb3
      step as ⟨m, hm⟩
      step as ⟨m', hm'⟩
      replace hp' : p'.val = p.val := hp' ▸ hcast_small p (by omega)
      replace hm' : m'.val = m.val := hm' ▸ hcast_small m (by omega)
      step as ⟨x, hx⟩
      step as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      subst hs
      refine ⟨by simpa using h1, by omega, fun t ht => ?_, by omega⟩
      rw [get_set _ _ _ hj]
      split_ifs with e
      · subst e
        have key : ∀ k < 4, bit (coins.val.map (·.bv)) (4 * j.val + k) = v.val >>> k % 2 := by
          intro k hk
          have e1 : (4 * j.val + k) / 64 = i2.val := by omega
          have e2 : (4 * j.val + k) % 64 = i5.val + k := by omega
          rw [bit_eq _ _ (by scalar_tac), hv, hw, ← Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]
          simp only [e1, e2]
        have k0 : bit (coins.val.map (·.bv)) (4 * j.val) = v.val % 2 := key 0 (by omega)
        rw [k0, key 1 (by omega), key 2 (by omega), key 3 (by omega), hx, hp', hm', hp, hm, hb0,
          hb1, hb2, hb3, hv1, hv2, hv3]
        push_cast; ring
      · exact h3 t (by omega)
    · have hj : j.val = b.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h1, h1 ▸ map_eq_range _ _ _ fun t ht => h3 t (hj ▸ ht)⟩
  · simp

end Sylvanite.Impl.Sample
