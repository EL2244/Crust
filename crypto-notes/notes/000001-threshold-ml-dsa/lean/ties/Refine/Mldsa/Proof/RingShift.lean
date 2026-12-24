import Refine.Mldsa.Proof.Basic
import Refine.Mldsa.Proof.Scalar
/-! # Adding a shifted polynomial

The product with a challenge adds or subtracts X^i times s, in Z[X]/(X^256 + 1), for each place i where the challenge is
not zero. -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Rust

/-- Place k of X^i times s in Z[X]/(X^256 + 1), for i and k below 256. -/
def shifted (s : R) (i k : ℕ) : ℤ := if i ≤ k then s[k - i]! else -s[k + 256 - i]!

theorem shifted_si (s : SignedPoly) (i k : ℕ) (hi : i < 256) (hk : k < 256) :
    shifted (si s) i k = if i ≤ k then (s.val[k - i]!).val else -(s.val[k + 256 - i]!).val := by
  unfold shifted
  split_ifs
  · rw [getElem!_pos (si s) _ (by omega), si_getElem _ _ (by omega)]
  · rw [getElem!_pos (si s) _ (by omega), si_getElem _ _ (by omega)]
/-- A wrapping sum or difference of signed words is exact when the result fits. -/
theorem wrap_add (x y : I32) (h1 : -2 ^ 31 ≤ x.val + y.val) (h2 : x.val + y.val < 2 ^ 31) :
    (core.num.I32.wrapping_add x y).val = x.val + y.val := by
  simp only [core.num.I32.wrapping_add, IScalar.wrapping_add_val_eq, IScalarTy.numBits]
  rw [Int.bmod]; norm_num; split_ifs <;> omega
theorem wrap_sub (x y : I32) (h1 : -2 ^ 31 ≤ x.val - y.val) (h2 : x.val - y.val < 2 ^ 31) :
    (core.num.I32.wrapping_sub x y).val = x.val - y.val := by
  simp only [core.num.I32.wrapping_sub, IScalar.wrapping_sub_val_eq, IScalarTy.numBits]
  rw [Int.bmod]; norm_num; split_ifs <;> omega

/-- A loop on a..b whose turn j writes F at place i + j - d, and reads that place first. -/
theorem moved_loop (body : Span × SignedPoly → Result (ControlFlow (Span × SignedPoly) SignedPoly)) (F : ℕ → ℤ) (i d : ℕ)
    (a b : Usize) (s : SignedPoly) (hab : a.val ≤ b.val) (ha : d ≤ i + a.val) (hb : i + b.val ≤ 256 + d)
    (hs : ∀ (j : Usize) it it' (x : SignedPoly), a.val ≤ j.val → j.val < b.val → nextOf it = ok (some j, it') →
      (x.val[i + j.val - d]!).val = (s.val[i + j.val - d]!).val →
      body (it, x) ⦃ r => ∃ (p : Usize) (v : I32), p.val = i + j.val - d ∧ v.val = F p.val ∧ r = .cont (it', x.set p v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => ∀ k < 256, (r.val[k]!).val =
      if i + a.val ≤ k + d ∧ k + d < i + b.val then F k else (s.val[k]!).val ⦄ := by
  refine index_loop body (fun j x => a.val ≤ j ∧ ∀ k < 256, (x.val[k]!).val =
    if i + a.val ≤ k + d ∧ k + d < i + j then F k else (s.val[k]!).val) _ a b s hab
    ⟨le_rfl, fun k _ => by rw [if_neg (by omega)]⟩ ?_ ?_
  · rintro j it it' x hj e ⟨h0, hx⟩
    refine spec_mono (hs j it it' x h0 hj e (by rw [hx _ (by omega), if_neg (by omega)])) ?_
    rintro _ ⟨p, v, hp, hv, rfl⟩
    refine ⟨_, rfl, by omega, fun k hk => ?_⟩
    rw [set_get x p v k (by simp; omega)]
    by_cases c : k = p.val
    · rw [if_pos c, if_pos (by omega), hv, c]
    · rw [if_neg c, hx k hk]
      split_ifs <;> first | rfl | omega
  · rintro it it' x e ⟨-, hx⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hx⟩

/-- The call adds X^i times s, where each place of the result fits a signed word. -/
theorem add_shifted_spec (sum s : SignedPoly) (i : Usize) (hi : i.val < 256)
    (h : ∀ k < 256, -2 ^ 31 ≤ (sum.val[k]!).val + shifted (si s) i.val k ∧
      (sum.val[k]!).val + shifted (si s) i.val k < 2 ^ 31) :
    ring.add_shifted sum s i ⦃ r => ∀ k < 256, (r.val[k]!).val = (sum.val[k]!).val + shifted (si s) i.val k ⦄ := by
  unfold ring.add_shifted ring.add_shifted_loop0 ring.add_shifted_loop1
  step as ⟨n, en⟩
  refine spec_bind (moved_loop _ (fun k => (sum.val[k]!).val + shifted (si s) i.val k) i.val 0 _ _ _ (by simp) (by simp)
    (by omega) ?_ fun _ _ _ e => by simp [ring.add_shifted_loop0.body, e]) fun a ha => ?_
  · intro j it it' x _ hj e hx
    simp only [ring.add_shifted_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, ep⟩
    step with read_spec x p (by simp; omega) as ⟨u, eu⟩
    step with read_spec s j (by simp; omega) as ⟨w, ew⟩
    step as ⟨p', ep'⟩
    step as ⟨y, ey⟩
    have hb := h p'.val (by omega)
    have val : shifted (si s) i.val p'.val = w.val := by
      rw [shifted_si s _ _ hi (by omega), if_pos (by omega), show p'.val - i.val = j.val by omega, ew]
    rw [Nat.sub_zero, ← ep, ← eu, ep, ← ep'] at hx
    exact ⟨p', _, by omega, by rw [wrap_add u w (by omega) (by omega)]; omega, by rw [ey]⟩
  step as ⟨m, em⟩
  have h256 : (256#usize).val = 256 := by simp
  refine spec_mono (moved_loop _ (fun k => (sum.val[k]!).val + shifted (si s) i.val k) i.val 256 _ _ _ (by omega) (by omega)
    (by omega) ?_ fun _ _ _ e => by simp [ring.add_shifted_loop1.body, e]) fun r hr k hk => ?_
  · intro j it it' x hj0 hj e hx
    simp only [ring.add_shifted_loop1.body, e, bind_tc_ok, lift]
    step as ⟨p, ep⟩
    step as ⟨t, et⟩
    step with read_spec x t (by simp; omega) as ⟨u, eu⟩
    step with read_spec s j (by simp; omega) as ⟨w, ew⟩
    step as ⟨p', ep'⟩
    step as ⟨t', et'⟩
    step as ⟨y, ey⟩
    have ht : i.val + j.val - 256 = t'.val := by omega
    have low : t'.val < i.val := by omega
    have hb := h t'.val (by omega)
    have val : shifted (si s) i.val t'.val = -w.val := by
      rw [shifted_si s _ _ hi (by omega), if_neg (Nat.not_le.2 low), show t'.val + 256 - i.val = j.val by omega, ew]
    rw [ht, ha _ (by omega), if_neg (by omega), ← show t.val = t'.val by omega, ← eu, show t.val = t'.val by omega] at hx
    exact ⟨t', _, ht.symm, by rw [wrap_sub u w (by omega) (by omega)]; omega, by rw [ey]⟩
  · rw [hr k hk, ha k hk]
    have h0 : (0#usize).val = 0 := by simp
    split_ifs <;> first | rfl | omega
/-- The call subtracts X^i times s, under the same condition. -/
theorem sub_shifted_spec (sum s : SignedPoly) (i : Usize) (hi : i.val < 256)
    (h : ∀ k < 256, -2 ^ 31 ≤ (sum.val[k]!).val - shifted (si s) i.val k ∧
      (sum.val[k]!).val - shifted (si s) i.val k < 2 ^ 31) :
    ring.sub_shifted sum s i ⦃ r => ∀ k < 256, (r.val[k]!).val = (sum.val[k]!).val - shifted (si s) i.val k ⦄ := by
  unfold ring.sub_shifted ring.sub_shifted_loop0 ring.sub_shifted_loop1
  step as ⟨n, en⟩
  refine spec_bind (moved_loop _ (fun k => (sum.val[k]!).val - shifted (si s) i.val k) i.val 0 _ _ _ (by simp) (by simp)
    (by omega) ?_ fun _ _ _ e => by simp [ring.sub_shifted_loop0.body, e]) fun a ha => ?_
  · intro j it it' x _ hj e hx
    simp only [ring.sub_shifted_loop0.body, e, bind_tc_ok, lift]
    step as ⟨p, ep⟩
    step with read_spec x p (by simp; omega) as ⟨u, eu⟩
    step with read_spec s j (by simp; omega) as ⟨w, ew⟩
    step as ⟨p', ep'⟩
    step as ⟨y, ey⟩
    have hb := h p'.val (by omega)
    have val : shifted (si s) i.val p'.val = w.val := by
      rw [shifted_si s _ _ hi (by omega), if_pos (by omega), show p'.val - i.val = j.val by omega, ew]
    rw [Nat.sub_zero, ← ep, ← eu, ep, ← ep'] at hx
    exact ⟨p', _, by omega, by rw [wrap_sub u w (by omega) (by omega)]; omega, by rw [ey]⟩
  step as ⟨m, em⟩
  have h256 : (256#usize).val = 256 := by simp
  refine spec_mono (moved_loop _ (fun k => (sum.val[k]!).val - shifted (si s) i.val k) i.val 256 _ _ _ (by omega) (by omega)
    (by omega) ?_ fun _ _ _ e => by simp [ring.sub_shifted_loop1.body, e]) fun r hr k hk => ?_
  · intro j it it' x hj0 hj e hx
    simp only [ring.sub_shifted_loop1.body, e, bind_tc_ok, lift]
    step as ⟨p, ep⟩
    step as ⟨t, et⟩
    step with read_spec x t (by simp; omega) as ⟨u, eu⟩
    step with read_spec s j (by simp; omega) as ⟨w, ew⟩
    step as ⟨p', ep'⟩
    step as ⟨t', et'⟩
    step as ⟨y, ey⟩
    have ht : i.val + j.val - 256 = t'.val := by omega
    have low : t'.val < i.val := by omega
    have hb := h t'.val (by omega)
    have val : shifted (si s) i.val t'.val = -w.val := by
      rw [shifted_si s _ _ hi (by omega), if_neg (Nat.not_le.2 low), show t'.val + 256 - i.val = j.val by omega, ew]
    rw [ht, ha _ (by omega), if_neg (by omega), ← show t.val = t'.val by omega, ← eu, show t.val = t'.val by omega] at hx
    exact ⟨t', _, ht.symm, by rw [wrap_add u w (by omega) (by omega)]; omega, by rw [ey]⟩
  · rw [hr k hk, ha k hk]
    have h0 : (0#usize).val = 0 := by simp
    split_ifs <;> first | rfl | omega

/-- The product in Z[X]/(X^256 + 1) as a sum of shifted copies of b. -/
theorem intProduct_shifted (a b : R) (k : ℕ) (hk : k < 256) :
    (intProduct a b)[k] = ∑ i ∈ Finset.range 256, a[i]! * shifted b i k := by
  rw [intProduct, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range (fun i => a[i]! * shifted b i k)]
  symm
  refine Fintype.sum_equiv (Equiv.subLeft ⟨k, hk⟩) _ _ fun i => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  have hi := i.isLt
  unfold shifted
  by_cases c : i.val ≤ k
  · have hd : (⟨k, hk⟩ - i : Fin 256) = ⟨k - i.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    simp only [hd, if_pos c, Fin.mk_le_mk, Fin.getElem_fin]
    rw [if_pos (by omega), getElem!_pos a i.val hi, getElem!_pos b (k - i.val) (by omega)]
  · have hd : (⟨k, hk⟩ - i : Fin 256) = ⟨k + 256 - i.val, by omega⟩ := Fin.ext (by rw [Fin.val_sub]; simp only; omega)
    simp only [hd, if_neg c, Fin.mk_le_mk, Fin.getElem_fin]
    rw [if_neg (by omega), getElem!_pos a i.val hi, getElem!_pos b (k + 256 - i.val) (by omega)]
    ring
theorem shifted_small (b : R) (i k : ℕ) (hi : i < 256) (hk : k < 256) : |shifted b i k| ≤ norm1 b := by
  unfold shifted
  split_ifs
  · have := le_norm1 b ⟨k - i, by omega⟩
    rw [getElem!_pos b (k - i) (by omega), Int.abs_eq_natAbs]; exact_mod_cast this
  · have := le_norm1 b ⟨k + 256 - i, by omega⟩
    rw [abs_neg, getElem!_pos b _ (by omega), Int.abs_eq_natAbs]; exact_mod_cast this
/-- A bound on each partial sum of the product. -/
theorem partial_small (a b : R) (t k : ℕ) (ht : t ≤ 256) (hk : k < 256) :
    |∑ i ∈ Finset.range t, a[i]! * shifted b i k| ≤ (((∑ j : Fin 256, a[j].natAbs) * norm1 b : ℕ) : ℤ) := by
  have e : (((∑ j : Fin 256, a[j].natAbs) * norm1 b : ℕ) : ℤ) = ∑ i ∈ Finset.range 256, |a[i]!| * (norm1 b : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => |a[i]!| * (norm1 b : ℤ)), ← Finset.sum_mul]
    push_cast
    refine congrArg (· * (norm1 b : ℤ)) (Finset.sum_congr rfl fun j _ => ?_)
    rw [getElem!_pos a j.val j.isLt]; rfl
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun _ _ _ => by positivity))
  have := Finset.mem_range.1 hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (shifted_small b i k (by omega) hk) (abs_nonneg _)

end Refine.Mldsa
