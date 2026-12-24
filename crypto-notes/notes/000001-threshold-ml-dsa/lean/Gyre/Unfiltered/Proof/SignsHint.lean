import Gyre.Unfiltered.Proof.Base1
open Common

noncomputable section
namespace Gyre.Unfiltered.Signs
open Classical Finset

theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q

theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1

theorem size_le {x : Fq} {e : ℤ} {B : ℕ} (hx : x = (e : Fq)) (he : e.natAbs ≤ B) : x.valMinAbs.natAbs ≤ B :=
  (ZMod.natAbs_min_of_le_div_two q _ _ (by simp [hx]) (ZMod.natAbs_valMinAbs_le x)).trans he

theorem infNorm_le {n : ℕ} {v : Fin n → Fq} {B : ℕ} : infNorm v ≤ B ↔ ∀ i, (v i).valMinAbs.natAbs ≤ B := by
  simp [infNorm]

theorem short_int {n : ℕ} {v : Fin n → Fq} {B : ℕ} (h : infNorm v ≤ B) (i : Fin n) :
    ∃ m : ℤ, -(B : ℤ) ≤ m ∧ m ≤ B ∧ v i = m :=
  ⟨(v i).valMinAbs, by have := infNorm_le.1 h i; omega, by have := infNorm_le.1 h i; omega, by simp⟩

theorem floor_shift {xi psi : Fq} {s : ℤ} (h : psi = xi + 8 * (s : Fq)) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (lo : 8 * 196 ≤ psi.val) (hi : psi.val < q - 8 * 196) :
    ((psi.val / 8 : ℕ) : Fq) = ((xi.val / 8 : ℕ) : Fq) + s := by
  have hx : (xi.val : ℤ) = psi.val - 8 * s := by
    refine val_of_int ?_ (by omega) (by unfold q at hi; omega)
    push_cast; rw [ZMod.natCast_zmod_val, h]; ring
  have e : ((psi.val / 8 : ℕ) : ℤ) = ((xi.val / 8 : ℕ) : ℤ) + s := by omega
  have := congrArg (Int.cast : ℤ → Fq) e
  rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at this

theorem lift_cast (d x : Fq) : ((lift d x : ℤ) : Fq) = x := by
  unfold lift; push_cast; rw [ZMod.natCast_zmod_val]; ring

theorem lift_shift {d x psi' : Fq} {s : ℤ} (h : psi' = x - 16 * (s : Fq)) (s0 : -196 ≤ s) (s1 : s ≤ 196)
    (lo : off d + 16 * 196 ≤ lift d psi') (hi : lift d psi' < off d + q - 16 * 196) :
    lift d x = lift d psi' + 16 * s := by
  have hx : ((x - off d).val : ℤ) = lift d psi' + 16 * s - off d := by
    refine val_of_int ?_ (by omega) (by unfold q at hi; omega)
    push_cast; rw [lift_cast, h]; ring
  rw [lift, hx]; ring

theorem off_range (d : Fq) : -262144 < off d ∧ off d ≤ 0 := by
  have hd : d.val < 8380417 := ZMod.val_lt d
  unfold off th q
  omega

theorem near_high {d psi' W : Fq} {u : ZMod 16} (h : psi' = 16 * W + (u.val : Fq))
    (lo : off d + 16 * 196 ≤ lift d psi') (hi : lift d psi' < off d + q - 16 * 196) :
    ∃ m : ℤ, -16188 ≤ m ∧ m ≤ 523580 ∧ W = 523776 * ((u - (lift d psi' : ℤ)).val : Fq) + m := by
  have ho := off_range d
  have hL := lift_cast d psi'
  generalize lift d psi' = L at *
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : (((u - (L : ZMod 16)).val : ℤ)) = (u.val - L) % 16 := by
    have : u - (L : ZMod 16) = (((u.val : ℤ) - L : ℤ) : ZMod 16) := by simp
    rw [this]; exact ZMod.val_intCast _
  generalize (u - (L : ZMod 16)).val = w at *
  unfold q at hi
  refine ⟨(L - u.val + w) / 16, by omega, by omega, ?_⟩
  have e : 16 * ((L - u.val + w) / 16) = L - u.val + w := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  generalize (L - u.val + w) / 16 = m at *
  push_cast at e'
  linear_combination 523776 * h + 523776 * hL + 523776 * e' + (W - m) * q_zero

theorem digit_sum {b : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a i < b) (m : ℕ) :
    ∑ i ∈ range m, b ^ i * a i < b ^ m ∧ ∀ j < m, (∑ i ∈ range m, b ^ i * a i) / b ^ j % b = a j := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    refine ⟨?_, fun j hj => ?_⟩
    · have := Nat.mul_le_mul_left (b ^ m) (Nat.succ_le_of_lt (ha m))
      rw [Nat.mul_succ] at this
      rw [pow_succ]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
        have e : b ^ (j + c + 1) * a (j + c + 1) = b ^ j * (b * (b ^ c * a (j + c + 1))) := by ring
        rw [e, Nat.add_mul_div_left _ _ (pow_pos hb j), Nat.add_mul_mod_self_left]
        exact ih.2 j h
      · rw [Nat.add_mul_div_left _ _ (pow_pos hb j), Nat.div_eq_of_lt ih.1, zero_add, Nat.mod_eq_of_lt (ha j)]

theorem pack_digit {n len m b : ℕ} {v : Fin n → Fq} {a : Fin n → ℕ} (hv : ∀ i, v i = (a i : Fq)) (ha : ∀ i, a i < b)
    (hm : 0 < m) (hq : b ^ m ≤ q) (hn : n ≤ m * len) (i : Fin n) :
    (nth (pack len m b v) (i / m)).val / b ^ (i % m : ℕ) % b = a i := by
  have hi : i / m < len := (Nat.div_lt_iff_lt_mul hm).2 (by have := i.2; rw [mul_comm]; omega)
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (ha i)
  have hna : ∀ j, nth a j < b := fun j => by unfold nth; split_ifs; exacts [ha _, hb]
  have hnv : ∀ j, nth v j = (nth a j : ℕ) := fun j => by unfold nth; split_ifs; exacts [hv _, by simp]
  have key := digit_sum (a := fun j => nth a (m * (i / m) + j)) (fun j => hna _) m
  have e : nth (pack len m b v) (i / m) = ((∑ j ∈ range m, b ^ j * nth a (m * (i / m) + j) : ℕ) : Fq) := by
    rw [nth, dif_pos hi, pack]; simp [hnv]
  rw [e, ZMod.val_natCast_of_lt (key.1.trans_le hq), key.2 _ (Nat.mod_lt _ hm), Nat.div_add_mod, nth, dif_pos i.2]

theorem useHint_back {r : Fq} {w : ZMod 16} {e : ℤ} {h : Bool} (hr : r = 523776 * (w.val : Fq) + e)
    (e0 : -523776 < e) (e1 : e < 523776) (hh : h = true ↔ useHint false r ≠ w) : useHint h r = w := by
  cases h with
  | false => by_contra c; simpa using hh.2 c
  | true =>
    have ne := hh.1 rfl
    have hw : w.val < 16 := ZMod.val_lt w
    have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
      by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
      · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
      · refine .inr (val_of_int ?_ (by omega) (by omega))
        push_cast; rw [q_zero, add_zero]; exact hr
    have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
    have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
      rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
    have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    (rewrite [useHint_fun] at ne ⊢; beta_reduce at ne ⊢; unfold modpm at ne ⊢)
    simp only [plus, minus, q, if_true, Bool.false_eq_true, if_false, ne_eq, cast, Nat.cast_ofNat] at ne ⊢
    split_ifs at ne ⊢ <;> rw [cast] <;> simp only at * <;> omega

end Gyre.Unfiltered.Signs
