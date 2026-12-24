import Refine.OwnKeys.Statement
import Rust.Std.Spec
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Rust.Scalar Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]

theorem holds_iff (a : Array U16 21#usize) (v : Value) : Holds a v ↔ ∀ i : Fin 21, a.val[i.val]!.val = (v i).val := by
  have hl : a.val.length = 21 := a.property
  unfold Holds Below nats
  constructor
  · intro h i
    have := congrArg (·[i.val]?) h
    simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos] at this
    rw [List.getElem?_eq_getElem (by omega), Option.map_some] at this
    rw [getElem!_pos a.val i.val (by omega)]
    exact Option.some.inj this
  · intro h
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have hi : i < 21 := by simpa [hl] using h1
    have := h ⟨i, hi⟩
    rw [getElem!_pos a.val i (by omega)] at this
    rw [List.getElem_map, List.getElem_ofFn]
    exact this
theorem p_val : field.P.val = 3329 := by simp [field.P]
theorem w_val : field.W.val = 21 := by simp [field.W]

@[step] theorem fold_spec (x : U32) (h : x.val < 2 * 3329) : field.fold x ⦃ r => r.val = x.val % 3329 ⦄ := by
  unfold field.fold
  have hq := p_val
  step as ⟨d, hd⟩
  have hd' : d.val = (x.val + (2 ^ 32 - 3329)) % 2 ^ 32 := by
    rw [hd, core.num.U32.wrapping_sub_val_eq, hq, size_eq]; rfl
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  have hm' : Mask m (2 ^ 31 ≤ d.val) := by
    rw [hm]
    refine mask_of_neg rfl ?_
    have : d.val < 2 ^ 32 := d.hBounds
    rw [hi, Nat.shiftRight_eq_div_pow]
    split <;> omega
  step as ⟨j, hj⟩
  have e : j.val = if 2 ^ 31 ≤ d.val then 3329 else 0 := by rw [hj, ← hq]; exact hm'.and_right _
  step as ⟨s, hs⟩
  have hs' : s.val = (d.val + j.val) % 2 ^ 32 := by rw [hs, core.num.U32.wrapping_add_val_eq, size_eq]; rfl
  rw [UScalar.cast_val_eq]
  show s.val % 2 ^ 16 = _
  rw [hs', e]
  split <;> omega

@[step] theorem add_spec (a b : U16) (ha : a.val < 3329) (hb : b.val < 3329) :
    field.add a b ⦃ r => r.val = (a.val + b.val) % 3329 ⦄ := by
  unfold field.add
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi' : i.val = a.val := by rw [hi]; simp
  have hj' : j.val = b.val := by rw [hj]; simp
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  omega

@[step] theorem sub_spec (a b : U16) (ha : a.val < 3329) (hb : b.val < 3329) :
    field.sub a b ⦃ r => r.val = (a.val + 3329 - b.val) % 3329 ⦄ := by
  unfold field.sub
  have hq := p_val
  step as ⟨i, hi⟩
  have hi' : i.val = a.val := by rw [hi]; simp
  step as ⟨s, hs⟩
  step as ⟨j, hj⟩
  have hj' : j.val = b.val := by rw [hj]; simp
  step as ⟨u, hu⟩
  step as ⟨r, hr⟩
  omega

@[step] theorem mul_spec (a b : U16) (ha : a.val < 3329) (hb : b.val < 3329) :
    field.mul a b ⦃ r => r.val = a.val * b.val % 3329 ⦄ := by
  unfold field.mul
  have hq := p_val
  have hx : a.val * b.val ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hi' : i.val = a.val := by rw [hi]; simp
  have hj' : j.val = b.val := by rw [hj]; simp
  have hij : i.val * j.val ≤ 3328 * 3328 := by rw [hi', hj']; exact hx
  step as ⟨x, hx'⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [Nat.shiftRight_eq_div_pow] at hz
  step as ⟨p, hp⟩
  have hp' : p.val = 3329 := by rw [hp]; simp [hq]
  have h1 : z.val * p.val ≤ x.val := by rw [hp']; omega
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨w, hw⟩
  have hw' : w.val = v.val := by
    rw [hw, UScalar.cast_val_eq]
    show v.val % 2 ^ 32 = _
    omega
  rw [hp'] at hu
  step as ⟨r, hr⟩
  rw [← hi', ← hj']
  omega

/-! mul, sub and inv, on residues. -/
theorem cast_mod (n : ℕ) : ((n % 3329 : ℕ) : ZMod 3329) = n := ZMod.natCast_mod n 3329
theorem mul_res (a b : U16) (ha : a.val < 3329) (hb : b.val < 3329) :
    field.mul a b ⦃ r => r.val < 3329 ∧ (r.val : ZMod 3329) = a.val * b.val ⦄ :=
  WP.spec_mono (mul_spec a b ha hb) fun r h => ⟨by omega, by rw [h, cast_mod, Nat.cast_mul]⟩
theorem sub_res (a b : U16) (ha : a.val < 3329) (hb : b.val < 3329) :
    field.sub a b ⦃ r => r.val < 3329 ∧ (r.val : ZMod 3329) = a.val - b.val ⦄ :=
  WP.spec_mono (sub_spec a b ha hb) fun r h => ⟨by omega, by
    rw [h, cast_mod, Nat.cast_sub (by omega), Nat.cast_add, show ((3329 : ℕ) : ZMod 3329) = 0 from ZMod.natCast_self _, add_zero]⟩

theorem inv_res (a : U16) (ha : a.val < 3329) :
    field.inv a ⦃ r => r.val < 3329 ∧ (r.val : ZMod 3329) = (a.val : ZMod 3329)⁻¹ ⦄ := by
  unfold field.inv field.inv_loop
  refine span_loop steps32 _ (fun i (r : U16) => r.val < 3329 ∧ (r.val : ZMod 3329) = (a.val : ZMod 3329) ^ (3327 / 2 ^ (12 - i)))
    _ _ _ _ (by simp) ?_ ?_
  · intro i it it' s _ hi e ⟨h1, h2⟩
    have hi : i.val < 12 := hi
    have hq := p_val
    simp only [field.inv_loop.body, e, bind_tc_ok]
    step with mul_res as ⟨r, hr, hr'⟩
    step as ⟨p, hp⟩
    step as ⟨n, hn⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have hc' : c.val = 3327 / 2 ^ (11 - i.val) % 2 := by
      rw [hc, and_low (k := 1) rfl, hb, Nat.shiftRight_eq_div_pow, hp, hq, hn, pow_one]
    have key : 3327 / 2 ^ (12 - (i.val + 1)) = 2 * (3327 / 2 ^ (12 - i.val)) + c.val := by
      rw [hc']; interval_cases i.val <;> norm_num
    split
    · rename_i h
      have h : c.val = 1 := by rw [h]; rfl
      step with mul_res as ⟨r2, hr2, hr2'⟩
      exact .inl ⟨_, rfl, hr2, by rw [hr2', hr', h2, key, h]; ring⟩
    · rename_i h
      have h : c.val = 0 := by
        have : c.val ≠ 1 := fun e => h (UScalar.eq_of_val_eq e)
        omega
      exact WP.spec_ok _ |>.2 (.inl ⟨_, rfl, hr, by rw [hr', h2, key, h]; ring⟩)
  · intro it it' s e ⟨h1, h2⟩
    simp only [field.inv_loop.body, e, bind_tc_ok]
    refine WP.spec_ok _ |>.2 ⟨_, rfl, h1, ?_⟩
    rw [h2]
    show (a.val : ZMod 3329) ^ 3327 = _
    by_cases h0 : (a.val : ZMod 3329) = 0
    · rw [h0]; simp
    · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one h0)
end Refine.OwnKeys
