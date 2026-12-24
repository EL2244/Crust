import Refine.Graupel.Statement.Coordinator
import Rust.Std.Spec
/-! # Sums below a modulus -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

/-- The moduli that the sums with no branch serve. -/
def Fit (m : ℕ) : Prop := 0 < m ∧ m < 2 ^ 62 ∧ m % 4 ≤ 1

/-- The word 0 - 3 lacks bit 1 alone. -/
theorem and_neg_three {m : ℕ} (h : m < 2 ^ 62) (h4 : m % 4 ≤ 1) : m &&& (2 ^ 64 - 3) = m := by
  have e : (m &&& (2 ^ 64 - 3)) / 2 ^ 2 = m / 2 ^ 2 := by
    rw [Nat.and_div_two_pow, show (2 ^ 64 - 3) / 2 ^ 2 = 2 ^ 62 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have e' : (m &&& (2 ^ 64 - 3)) % 2 ^ 2 = m % 2 ^ 2 := by
    rw [Nat.and_mod_two_pow, show (2 ^ 64 - 3) % 2 ^ 2 = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    omega
  omega

@[step] theorem if_negative_spec (x m : U64) (hm : m.val < 2 ^ 62 ∧ m.val % 4 ≤ 1)
    (hx : x.val < 2 ^ 62 ∨ 2 ^ 64 - 2 ^ 62 ≤ x.val) :
    arith.if_negative x m ⦃ r => r.val = if x.val < 2 ^ 62 then 0 else m.val ⦄ := by
  unfold arith.if_negative
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have hb : x.val < 2 ^ 64 := by scalar_tac
  rw [UScalar.val_and, hj, core.num.U64.wrapping_sub_val_eq, hi, Nat.shiftRight_eq_div_pow]
  have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  rw [hs]
  split_ifs with c
  · rw [show x.val / 2 ^ 62 = 0 by omega]; simp
  · rw [show x.val / 2 ^ 62 = 3 by omega]; exact and_neg_three hm.1 hm.2

@[step] theorem sub_mod_spec (a b m : U64) (hm : Fit m.val) (ha : a.val < m.val) (hb : b.val ≤ m.val) :
    arith.sub_mod a b m ⦃ r => r.val = (a.val + m.val - b.val) % m.val ⦄ := by
  obtain ⟨h0, h1, h2⟩ := hm
  have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  unfold arith.sub_mod
  step as ⟨x, hx⟩
  have ex : x.val = (a.val + (2 ^ 64 - b.val)) % 2 ^ 64 := by rw [hx, core.num.U64.wrapping_sub_val_eq, hs]
  step as ⟨i, hi⟩
  rw [core.num.U64.wrapping_add_val_eq, hs, hi]
  by_cases c : b.val ≤ a.val
  · rw [if_pos (by omega), show a.val + m.val - b.val = (a.val - b.val) + m.val by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a.val - b.val < m.val by omega)]
    omega
  · rw [if_neg (by omega), Nat.mod_eq_of_lt (show a.val + m.val - b.val < m.val by omega)]
    omega

@[step] theorem add_mod_spec (a b m : U64) (hm : Fit m.val) (ha : a.val < m.val) (hb : b.val < m.val) :
    arith.add_mod a b m ⦃ r => r.val = (a.val + b.val) % m.val ⦄ := by
  have hs : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have h1 := hm.2.1
  unfold arith.add_mod
  step as ⟨x, hx⟩
  have ex : x.val = m.val - b.val := by rw [hx, core.num.U64.wrapping_sub_val_eq, hs]; omega
  step as ⟨r, hr⟩
  rw [hr, ex]; congr 1; omega

/-- A loop that sets each entry of a from itself and the entry of b. -/
theorem zip_loop (f : ℕ → ℕ → ℕ) (a b : Slice U64) (hl : a.length = b.length)
    (body : Span × Slice U64 → Result (ControlFlow (Span × Slice U64) (Slice U64)))
    (hs : ∀ (i : Usize) it it' (s : Slice U64) (h : i.val < a.length), nextOf it = ok (some i, it') → s.length = a.length →
      s.val[i.val]? = a.val[i.val]? → body (it, s) ⦃ r => ∃ v : U64, v.val = f a.val[i.val].val (b.val[i.val]'(h.trans_eq hl)).val ∧
        r = cont (it', s.set i v) ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) ⦃ r => r = done s ⦄) :
    loop body (⟨0#usize, Slice.len a⟩, a) ⦃ r => nats r.val = List.zipWith f (nats a.val) (nats b.val) ⦄ := by
  refine index_loop body (fun k s => s.length = a.length ∧ (∀ j, k ≤ j → s.val[j]? = a.val[j]?) ∧
    ∀ j < k, (nats s.val)[j]? = (List.zipWith f (nats a.val) (nats b.val))[j]?) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2, h3⟩
    have hi' : i.val < a.length := by simpa using hi
    refine spec_mono (hs i it it' s hi' e h1 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Slice.set_val_eq, List.getElem?_set_ne (by omega)]; exact h2 j (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [← h3 j hj, Slice.set_val_eq]; simp only [nats, List.getElem?_map]; rw [List.getElem?_set_ne (by omega)]
      · have : i.val < b.val.length := hi'.trans_eq hl
        have : i.val < s.val.length := hi'.trans_eq h1.symm
        have : i.val < a.val.length := hi'
        simp [nats, *]
  · rintro it it' s e ⟨h1, -, h3⟩
    refine spec_mono (hd it it' s e) ?_
    rintro _ rfl
    refine ⟨_, rfl, List.ext_getElem? fun j => ?_⟩
    by_cases hj : j < a.val.length
    · exact h3 j (by simpa using hj)
    · have h1' : s.val.length = a.val.length := h1
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

@[step] theorem add_all_spec (a b : Slice U64) (m : U64) (hm : Fit m.val) (hl : a.length = b.length)
    (ha : ∀ x ∈ a.val, x.val < m.val) (hb : ∀ x ∈ b.val, x.val < m.val) :
    arith.add_all a b m ⦃ r => nats r.val = List.zipWith (fun x y => (x + y) % m.val) (nats a.val) (nats b.val) ⦄ := by
  refine zip_loop _ a b hl _ ?_ ?_
  · intro i it it' s h e h1 h2
    have hb' : i.val < b.length := hl ▸ h
    unfold arith.add_all_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x = a.val[i.val] := by
      rw [hx]; apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h2]
    have := ha x (ex ▸ List.getElem_mem _)
    have := hb y (hy ▸ List.getElem_mem _)
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    exact ⟨v, by rw [hv, ex, hy], by rw [hs']⟩
  · intro it it' s e
    unfold arith.add_all_loop.body
    simp [e]

@[step] theorem sub_all_spec (a b : Slice U64) (m : U64) (hm : Fit m.val) (hl : a.length = b.length)
    (ha : ∀ x ∈ a.val, x.val < m.val) (hb : ∀ x ∈ b.val, x.val < m.val) :
    arith.sub_all a b m ⦃ r => nats r.val = List.zipWith (fun x y => (x + m.val - y) % m.val) (nats a.val) (nats b.val) ⦄ := by
  refine zip_loop _ a b hl _ ?_ ?_
  · intro i it it' s h e h1 h2
    have hb' : i.val < b.length := hl ▸ h
    unfold arith.sub_all_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ex : x = a.val[i.val] := by
      rw [hx]; apply Option.some.inj; rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, h2]
    have := ha x (ex ▸ List.getElem_mem _)
    have := (hb y (hy ▸ List.getElem_mem _)).le
    step as ⟨v, hv⟩
    step as ⟨s', hs'⟩
    exact ⟨v, by rw [hv, ex, hy], by rw [hs']⟩
  · intro it it' s e
    unfold arith.sub_all_loop.body
    simp [e]

theorem zipWith_add_vals {n m : ℕ} [NeZero m] (u v : Fin n → ZMod m) (k : ℕ) :
    List.zipWith (fun x y => (x + y) % m) ((vals u).take k) ((vals v).take k) = (vals (u + v)).take k := by
  rw [← List.take_zipWith]; congr 1
  exact List.ext_getElem (by simp [vals]) fun i _ _ => by simp [vals, ZMod.val_add]

theorem zipWith_sub_vals {n m : ℕ} [NeZero m] (u v : Fin n → ZMod m) (k : ℕ) :
    List.zipWith (fun x y => (x + m - y) % m) ((vals u).take k) ((vals v).take k) = (vals (u - v)).take k := by
  rw [← List.take_zipWith]; congr 1
  refine List.ext_getElem (by simp [vals]) fun i h _ => ?_
  simp only [vals, List.getElem_zipWith, List.getElem_ofFn, Pi.sub_apply]
  rw [← ZMod.val_natCast, Nat.cast_sub (by have := ZMod.val_lt (v ⟨i, by simpa [vals] using h⟩); omega)]
  simp
end Refine.Graupel
