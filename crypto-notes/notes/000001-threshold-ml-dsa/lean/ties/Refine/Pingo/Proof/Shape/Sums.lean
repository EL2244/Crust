import Refine.Pingo.Proof.Shape.Cos
import Refine.Pingo.Proof.Draws
/-! # Values at the roots, and back -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (spin adjoint)
open Finset Sq Dr Wd
set_option linter.unusedSimpArgs false
namespace Sh

abbrev Half := Std.Array I128 128#usize
/-- The array holds the values of f. -/
def Has {ty N n} (a : Std.Array (IScalar ty) N) (f : Fin n → ℤ) : Prop := ∀ k : Fin n, (a.val[k.val]!).val = f k
theorem has_of {ty N n} {a : Std.Array (IScalar ty) N} {f : Fin n → ℤ} (h : IntsAre a.val f) : Has a f := fun k => by
  have l : a.val.length = n := by have := congrArg List.length h; rwa [ints, List.length_map, List.length_ofFn] at this
  have := congrArg (·[k.val]!) h
  simp only [ints] at this
  rwa [getElem!_pos _ _ (by simp [l]), List.getElem_map, getElem!_pos _ _ (by simp), List.getElem_ofFn, ← getElem!_pos a.val _ (by simp [l])] at this
theorem kappa_val : params.KAPPA = 128#usize := by simp [params.KAPPA]
theorem sum_fin (f : Fin 128 → ℤ) : ∑ i ∈ range 128, f (.ofNat 128 i) = ∑ i, f i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (.ofNat 128 i))]
  exact sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.2))
theorem of_nat (i : ℕ) (h : i < 128) : Fin.ofNat 128 i = ⟨i, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)

@[step] theorem over_spec (a : wide.Wide) (d : U128) (h0 : 0 ≤ wv a) (hd : 0 < d.val) (h : wv a / d.val < 2 ^ 127) :
    wide.Wide.over a d ⦃ r => r.val = wv a / d.val ⦄ := by
  have w := wv_in a
  have l : wv a < 2 ^ 127 * d.val := (Int.ediv_lt_iff_lt_mul (by omega)).1 h
  unfold wide.Wide.over
  step as ⟨hi, lo, e⟩
  step with Glaze.wide_div_spec hi lo d (by omega) as ⟨r, hr⟩
  have v : (r.val : ℤ) = wv a / d.val := by
    rw [hr, show hi.val * 2 ^ 128 + lo.val = (wv a).toNat by omega, Int.natCast_div, Int.toNat_of_nonneg h0]
  have p : 0 ≤ wv a / d.val := Int.ediv_nonneg h0 (by omega)
  rw [s128, bmod_of (k := 127) rfl (by omega) (by omega), v]
@[step] theorem larger_spec (a b : I128) (h : |a.val - b.val| < 2 ^ 127) : wide.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  rw [abs_lt] at h
  unfold wide.larger
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  refine spec_mono (pick_spec m b a (i.val < 0) hm) fun r e => ?_
  rw [e]; split_ifs <;> omega
@[step] theorem cos_spec (k t : Usize) (hk : k.val < 128) (ht : t.val < 128) : shape.cos k t ⦃ r => r.val = cosine ((2 * k.val + 1) * t.val) ⦄ := by
  have m : (2 * k.val + 1) * t.val ≤ 255 * 127 := Nat.mul_le_mul (by omega) (by omega)
  have c := cosine_eq ((2 * k.val + 1) * t.val)
  unfold shape.cos
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with Usize.mul_spec (x := i1) (y := t) (by rw [h1, hi]; scalar_tac) as ⟨i2, h2⟩
  step as ⟨j, hj⟩
  rw [h2, h1, hi] at hj
  have a : (if j > 256#usize then 512#usize - j else ok j) ⦃ x => x.val = if j.val > 256 then 512 - j.val else j.val ⦄ := by
    split_ifs with c1 c2 c2
    · step as ⟨x, h, _⟩; exact h
    · scalar_tac
    · scalar_tac
    · simp
  step with a as ⟨j1, e⟩
  dsimp only at c
  rw [← hj, ← e] at c
  have b : j1.val ≤ 256 := by rw [e]; split_ifs <;> omega
  split_ifs at c ⊢ with c1 c2 c2
  · step as ⟨i3, h3⟩
    step with get_spec shape.COS i3 (by simp; omega) as ⟨x, hx⟩
    have := abs_le.1 (table_near i3.val (by omega)).2.2
    step as ⟨y, hy⟩
    rw [hy, c, hx, h3]
  · scalar_tac
  · scalar_tac
  · refine spec_mono (get_spec shape.COS j1 (by simp; omega)) fun x hx => by rw [c, hx]

theorem part_le {f : ℕ → ℤ} {c : ℕ → ℕ} {B : ℤ} (h : ∀ i, |f i| ≤ B) (n : ℕ) : |∑ i ∈ range n, f i * cosine (c i)| ≤ n * (B * 2 ^ 120) :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ 120) fun i _ => by
    rw [abs_mul]; exact mul_le_mul (h i) (cosine_le _) (abs_nonneg _) ((abs_nonneg _).trans (h i))).trans_eq (by simp))
theorem atRoots_le {f : Fin 128 → ℤ} {B : ℤ} (h : ∀ i, |f i| ≤ B) (k : Fin 128) :
    |∑ t, f t * cosine ((2 * k + 1) * t)| ≤ B * 2 ^ 127 ∧ |atRoots f k| ≤ 257 * B * 2 ^ 120 := by
  have a : |∑ t, f t * cosine ((2 * k + 1) * t)| ≤ B * 2 ^ 127 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ 120) fun i _ => by
      rw [abs_mul]; exact mul_le_mul (h i) (cosine_le _) (abs_nonneg _) ((abs_nonneg _).trans (h i))).trans_eq (by simp; ring))
  have := abs_le.1 (h 0)
  refine ⟨a, ?_⟩
  rw [atRoots, abs_le] at *; constructor <;> linarith
theorem fromRoots_le {f : Fin 128 → ℤ} {B : ℤ} (h : ∀ i, |f i| ≤ B) (t : Fin 128) : |fromRoots f t| ≤ B * 2 ^ 127 :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * 2 ^ 120) fun i _ => by
    rw [abs_mul]; exact mul_le_mul (h i) (cosine_le _) (abs_nonneg _) ((abs_nonneg _).trans (h i))).trans_eq (by simp; ring))

variable {a : Half} {f : Fin 128 → ℤ} (ha : Has a f) {B : ℤ} (hB : ∀ t, |f t| ≤ B) (B1 : B ≤ 2 ^ 118)
include ha hB B1
theorem roots_spec (drop : U32) (d1 : 1 ≤ drop.val) (d2 : drop.val ≤ 191) (h : ∀ k, |atRoots f k / 2 ^ drop.val| < 2 ^ 127) :
    shape.roots a drop ⦃ z => Has z.val fun k => atRoots f k / 2 ^ drop.val ⦄ := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold shape.roots shape.roots_loop0
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, kappa_val]
  refine index_loop _ (fun n (z : Zero' Half) => ∀ k : Fin 128, k.val < n → (z.val.val[k.val]!).val = atRoots f k / 2 ^ drop.val) _ _ _ _ (by simp)
    (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · rintro k it it' ⟨z⟩ hk e q
    have hk : k.val < 128 := by simpa using hk
    simp only [shape.roots_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, kappa_val]
    have s : shape.roots_loop0_loop0 ⟨0#usize, 128#usize⟩ a k wide.Wide.ZERO ⦃ w => wv w = ∑ t, f t * cosine ((2 * k.val + 1) * t) ⦄ := by
      unfold shape.roots_loop0_loop0
      refine index_loop _ (fun n w => wv w = ∑ t ∈ range n, f (.ofNat 128 t) * cosine ((2 * k.val + 1) * (Fin.ofNat 128 t).val)) _ _ _ _ (by simp)
        (by simpa using zero_wv) ?_ ?_
      · intro t it it' w ht e q
        have ht : t.val < 128 := by simpa using ht
        simp only [shape.roots_loop0_loop0.body, e, bind_tc_ok]
        step with get_spec a t (by simpa using ht) as ⟨x, hx⟩
        step with cos_spec k t hk ht as ⟨c, hc⟩
        step as ⟨p, hp⟩
        have b := part_le (f := fun t => f (.ofNat 128 t)) (c := fun t => (2 * k.val + 1) * (Fin.ofNat 128 t).val) (fun _ => hB _) (t.val + 1)
        have v : wv w + wv p = ∑ t ∈ range (t.val + 1), f (.ofNat 128 t) * cosine ((2 * k.val + 1) * (Fin.ofNat 128 t).val) := by
          rw [sum_range_succ, q, hp, hx, hc, of_nat _ ht, ← ha ⟨_, ht⟩]
        step with plus_spec w p (v ▸ b.trans_lt (by push_cast; nlinarith)) as ⟨u, hu⟩
        exact ⟨_, rfl, hu.trans v⟩
      · intro it it' w e q
        simp only [shape.roots_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q.trans (sum_fin fun t => f t * cosine ((2 * k.val + 1) * t))⟩
    step with s as ⟨w, hw⟩
    have b := atRoots_le hB ⟨k.val, hk⟩
    have b1 := abs_le.1 (hw ▸ b.1)
    have b0 := abs_le.1 (hB 0)
    step with up_spec w 1#u32 (by simp) (by rw [abs_lt]; norm_num at b1 ⊢; constructor <;> linarith) as ⟨w1, h1⟩
    step with get_spec a 0#usize (by simp) as ⟨x, hx⟩
    have vx : x.val = f 0 := by rw [hx]; exact ha 0
    step as ⟨w2, h2⟩
    step with up_spec w2 120#u32 (by simp) (by rw [abs_lt, h2, vx]; norm_num; constructor <;> linarith) as ⟨w3, h3⟩
    have v : wv w1 - wv w3 = atRoots f ⟨k.val, hk⟩ := by rw [h1, h3, h2, vx, hw, atRoots]; norm_num; ring
    step with minus_spec w1 w3 (v ▸ b.2.trans_lt (by linarith)) as ⟨w4, h4⟩
    step with down_spec w4 drop d1 d2 (by rw [h4, v]; exact h _) as ⟨y, hy⟩
    step with upd_spec z k y (by simpa using hk) as ⟨z', hz⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hz, set_get _ _ _ _ (by simpa using hk)]
    split_ifs with c
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c
      rw [hy, h4, v]
    · exact q j (by omega)
  · intro it it' z e q
    simp only [shape.roots_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k => q k (by simp)⟩

theorem back_spec (add : wide.Wide) (hw : |wv add| ≤ 2 ^ 200) (drop : U32) (d1 : 1 ≤ drop.val) (d2 : drop.val ≤ 191)
    (h : ∀ t, |(fromRoots f t + wv add) / 2 ^ drop.val| < 2 ^ 127) :
    shape.back a add drop ⦃ z => Has z.val fun t => (fromRoots f t + wv add) / 2 ^ drop.val ⦄ := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  unfold shape.back shape.back_loop0
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, kappa_val]
  refine index_loop _ (fun n (z : Zero' Half) => ∀ k : Fin 128, k.val < n → (z.val.val[k.val]!).val = (fromRoots f k + wv add) / 2 ^ drop.val) _ _ _ _
    (by simp) (fun _ c => absurd c (Nat.not_lt_zero _)) ?_ ?_
  · rintro k it it' ⟨z⟩ hk e q
    have hk : k.val < 128 := by simpa using hk
    simp only [shape.back_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, kappa_val]
    have s : shape.back_loop0_loop0 ⟨0#usize, 128#usize⟩ a k add ⦃ w => wv w = fromRoots f ⟨k.val, hk⟩ + wv add ⦄ := by
      unfold shape.back_loop0_loop0
      refine index_loop _ (fun n w => wv w = ∑ t ∈ range n, f (.ofNat 128 t) * cosine ((2 * (Fin.ofNat 128 t).val + 1) * k.val) + wv add) _ _ _ _
        (by simp) (by simp) ?_ ?_
      · intro t it it' w ht e q
        have ht : t.val < 128 := by simpa using ht
        simp only [shape.back_loop0_loop0.body, e, bind_tc_ok]
        step with get_spec a t (by simpa using ht) as ⟨x, hx⟩
        step with cos_spec t k ht hk as ⟨c, hc⟩
        step as ⟨p, hp⟩
        have b := abs_le.1 (part_le (f := fun t => f (.ofNat 128 t)) (c := fun t => (2 * (Fin.ofNat 128 t).val + 1) * k.val) (fun _ => hB _) (t.val + 1))
        have v : wv w + wv p = ∑ t ∈ range (t.val + 1), f (.ofNat 128 t) * cosine ((2 * (Fin.ofNat 128 t).val + 1) * k.val) + wv add := by
          rw [sum_range_succ, q, hp, hx, hc, of_nat _ ht, ← ha ⟨_, ht⟩]; ring
        have m : ((t.val + 1 : ℕ) : ℤ) * (B * 2 ^ 120) ≤ 128 * (2 ^ 118 * 2 ^ 120) := by push_cast; nlinarith
        step with plus_spec w p (by rw [v, abs_lt]; rw [abs_le] at hw; constructor <;> linarith) as ⟨u, hu⟩
        exact ⟨_, rfl, hu.trans v⟩
      · intro it it' w e q
        simp only [shape.back_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q.trans (congrArg (· + wv add) (sum_fin fun t => f t * cosine ((2 * t + 1) * k.val)))⟩
    step with s as ⟨w, hw⟩
    step with down_spec w drop d1 d2 (by rw [hw]; exact h _) as ⟨y, hy⟩
    step with upd_spec z k y (by simpa using hk) as ⟨z', hz⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [hz, set_get _ _ _ _ (by simpa using hk)]
    split_ifs with c
    · obtain rfl : j = ⟨k.val, hk⟩ := Fin.ext c
      rw [hy, hw]
    · exact q j (by omega)
  · intro it it' z e q
    simp only [shape.back_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun k => q k (by simp)⟩

theorem whole_spec : shape.whole a ⦃ r => IntsAre r.val (Relation.whole f) ⦄ := by
  unfold shape.whole shape.whole_loop
  step with get_spec a 0#usize (by simp) as ⟨x, hx⟩
  step with upd_spec (Array.repeat 256#usize 0#i128) 0#usize x (by simp) as ⟨o, ho⟩
  rw [kappa_val]
  refine index_loop _ (fun n (o : Longs) => 1 ≤ n ∧ ∀ m : Fin 256, (o.val[m.val]!).val = if m.val < n ∨ 256 - n < m.val then Relation.whole f m else 0)
    _ _ _ _ (by simp) ⟨by simp, fun m => ?_⟩ ?_ ?_
  · rw [ho, set_get _ _ _ _ (by simp)]
    have := m.2
    split_ifs with c1 c2 c2
    · obtain rfl : m = 0 := Fin.ext c1
      rw [hx]; exact ha 0
    · simp at c1 c2; omega
    · simp at c1 c2; omega
    · rw [rep_get _ _ (by simp)]; rfl
  · rintro t it it' o ht e ⟨t1, q⟩
    have ht : t.val < 128 := by simpa using ht
    simp only [shape.whole_loop.body, e, bind_tc_ok]
    step with get_spec a t (by simpa using ht) as ⟨u, hu⟩
    step with upd_spec o t u (by simp; omega) as ⟨o1, h1⟩
    step with get_spec a t (by simpa using ht) as ⟨u', hu'⟩
    rw [← hu] at hu'; subst hu'
    step as ⟨i, hi⟩
    have vu : u'.val = f ⟨_, ht⟩ := by rw [hu]; exact ha ⟨_, ht⟩
    have := abs_le.1 (vu ▸ hB ⟨_, ht⟩)
    step as ⟨y, hy⟩
    step with upd_spec o1 i y (by simp; omega) as ⟨o2, h2⟩
    refine ⟨_, rfl, by omega, fun m => ?_⟩
    have := m.2
    rw [h2, set_get _ _ _ _ (by simp; omega), h1, set_get _ _ _ _ (by simp; omega)]
    split_ifs with c1 c2 c3 c4 c5
    · rw [hy, vu, Relation.whole, dif_neg (by omega), dif_pos (by omega)]; congr 2; exact Fin.ext (by simp; omega)
    · omega
    · rw [vu, Relation.whole, dif_pos (by omega)]; congr 1; exact Fin.ext c3.symm
    · omega
    · rw [q, if_pos (by omega)]
    · rw [q, if_neg (by omega)]
  · rintro it it' o e ⟨-, q⟩
    simp only [shape.whole_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ints_of (by simp) fun m => ?_⟩
    rw [q]; split_ifs with c
    · rfl
    · simp at c; rw [Relation.whole, dif_neg (by omega), dif_neg (by omega)]
end Sh

end Refine.Pingo
