import Nunatak.Band.Proof.Rate.Walk
import Nunatak.Proof.Rate.LowMoment
import Common.Tools.Challenge
/-! # The mean size of `c t₀` for a uniform `t` and a challenge that reads `t₁`

All but 8,193 values of a coefficient of `t` lie in a full cell of Power2Round, where the low part is uniform given the high part.
A fresh draw of these low parts keeps `t` uniform and keeps `t₁`. Each coefficient of `c t₀` is then a sum of at most 49 uniform
values with signs, beside the few terms from the two cells at the ends. -/
noncomputable section
namespace Nunatak.Band.RateProof
open Classical Function Common
open Finset hiding image
open Nunatak.Protocol.RateProof (highOne expect_one)
open scoped BigOperators

/-- The value lies in a full cell of Power2Round. -/
def Full (x : Fq) : Prop := 4097 ≤ x.val ∧ x.val ≤ 8376320
/-- In a full cell, the value takes the place `u` of its cell, and the old place is returned. -/
def swap (z : Fq × Fin 8192) : Fq × Fin 8192 :=
  if Full z.1 then ((((z.1.val + 4095) / 8192 * 8192 + z.2.val - 4095 : ℕ) : Fq), ⟨(z.1.val + 4095) % 8192, Nat.mod_lt _ (by norm_num)⟩)
  else z

theorem swap_val {x : Fq} (h : Full x) (u : Fin 8192) :
    (swap (x, u)).1.val = (x.val + 4095) / 8192 * 8192 + u.val - 4095 := by
  obtain ⟨h0, h1⟩ := id h
  have := u.2
  rw [swap, if_pos h]
  exact ZMod.val_cast_of_lt (by unfold q; dsimp only; omega)

theorem swap_swap : Involutive swap := fun ⟨x, u⟩ => by
  by_cases h : Full x
  · have e := swap_val h u
    have e2 : (swap (x, u)).2.val = (x.val + 4095) % 8192 := by rw [swap, if_pos h]
    obtain ⟨h0, h1⟩ := id h
    have := u.2
    generalize swap (x, u) = z at e e2
    obtain ⟨y, v⟩ := z
    dsimp only at e e2
    have f : Full y := ⟨by omega, by omega⟩
    have e3 := swap_val f v
    have e4 : (swap (y, v)).2.val = (y.val + 4095) % 8192 := by rw [swap, if_pos f]
    exact Prod.ext (ZMod.val_injective q (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · have e : swap (x, u) = (x, u) := if_neg h
    rw [e, e]

theorem swap_high (x : Fq) (u : Fin 8192) : highOne (swap (x, u)).1 = highOne x := by
  by_cases h : Full x
  · have e := swap_val h u
    obtain ⟨h0, h1⟩ := h
    have := u.2
    unfold highOne
    congr 2
    generalize (swap (x, u)).1.val = y at e
    generalize x.val = n at e h0 h1
    unfold modpm
    split_ifs <;> omega
  · rw [show swap (x, u) = (x, u) from if_neg h]

theorem swap_low {x : Fq} (h : Full x) (u : Fin 8192) : 2 * modpm (swap (x, u)).1.val 8192 = step u + 1 := by
  have e := swap_val h u
  obtain ⟨h0, h1⟩ := h
  have := u.2
  generalize (swap (x, u)).1.val = y at e
  generalize x.val = n at e h0 h1
  unfold modpm step
  split_ifs <;> omega

/-- A fresh draw of the places keeps the mean. -/
theorem expect_swap {ι : Type} [Fintype ι] [DecidableEq ι] (F : (ι → Fq) → ℝ) :
    𝔼 t, F t = 𝔼 t : ι → Fq, 𝔼 u : ι → Fin 8192, F fun i => (swap (t i, u i)).1 := by
  have inv : Involutive fun z : (ι → Fq) × (ι → Fin 8192) =>
      ((fun i => (swap (z.1 i, z.2 i)).1, fun i => (swap (z.1 i, z.2 i)).2) : (ι → Fq) × (ι → Fin 8192)) := fun z => by
    simp only [Prod.mk.eta, swap_swap _]
  have e : 𝔼 z : (ι → Fq) × (ι → Fin 8192), (F fun i => (swap (z.1 i, z.2 i)).1) = 𝔼 z : (ι → Fq) × (ι → Fin 8192), F z.1 :=
    Finset.expect_equiv inv.toPerm (by simp) fun _ _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at e
  rw [e]
  exact expect_congr rfl fun u _ => (expect_const univ_nonempty _).symm

/-- What a coefficient adds beside its step: one half in a full cell and at most 4096 at the ends, both doubled. -/
def extra (x : Fq) : ℤ := if Full x then 1 else 8192

theorem mean_extra : 𝔼 x, (extra x : ℝ) ≤ 9.01 := by
  have card : #{x : Fq | ¬ Full x} ≤ 8193 := by
    have sub : ({x : Fq | ¬ Full x} : Finset Fq) ⊆ (range 4097 ∪ Ico 8376321 8380417).image fun n : ℕ => (n : Fq) := fun x hx => by
      have h := (mem_filter.1 hx).2
      have hv : x.val < 8380417 := ZMod.val_lt x
      refine mem_image.2 ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      unfold Full at h
      rw [mem_union, mem_range, mem_Ico]
      omega
    refine (card_le_card sub).trans (card_image_le.trans ((card_union_le _ _).trans ?_))
    rw [card_range, Nat.card_Ico]
  have pt (x : Fq) : (extra x : ℝ) = 1 + 8191 * if ¬ Full x then 1 else 0 := by
    unfold extra
    by_cases h : Full x
    · simp [h]
    · simp [h]; norm_num
  simp only [pt]
  rw [expect_add_distrib, expect_const univ_nonempty, ← Finset.mul_expect, expect_eq_sum_div_card, sum_boole, card_univ, ZMod.card]
  have c : (#{x : Fq | ¬ Full x} : ℝ) ≤ 8193 := by exact_mod_cast card
  generalize (#{x : Fq | ¬ Full x} : ℝ) = N at c
  have : N / (q : ℕ) ≤ 8193 / 8380417 := by
    rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
    gcongr
  linarith

/-- The entry of the matrix of the product with `c`. -/
def sg (c : Fin 256 → ℤ) (k e : Fin 256) : ℤ := if e ≤ k then c (k - e) else -c (k - e)

theorem abs_sg (c : Fin 256 → ℤ) (k e : Fin 256) : |sg c k e| = |c (k - e)| := by
  unfold sg
  split_ifs
  · rfl
  · exact abs_neg _

/-- One coefficient of the product, after a fresh draw of the places. -/
theorem coeff_le (c : Fin 256 → ℤ) (t : Vec 6 Fq) (u : Fin (6 * 256) → Fin 8192) (r : Fin 6) (k : Fin 256) :
    2 * |scale c (low fun i => (swap (t i, u i)).1) (finProdFinEquiv (r, k))| ≤
      |∑ e ∈ {e | Full (t (finProdFinEquiv (r, e))) ∧ sg c k e ≠ 0}, sg c k e * step (u (finProdFinEquiv (r, e)))| +
        ∑ e, |c (k - e)| * extra (t (finProdFinEquiv (r, e))) := by
  have e1 : 2 * scale c (low fun i => (swap (t i, u i)).1) (finProdFinEquiv (r, k)) =
      ∑ e ∈ {e | Full (t (finProdFinEquiv (r, e))) ∧ sg c k e ≠ 0}, sg c k e * step (u (finProdFinEquiv (r, e))) +
        ∑ e, sg c k e * if Full (t (finProdFinEquiv (r, e))) then 1 else 2 * modpm (t (finProdFinEquiv (r, e))).val 8192 := by
    simp only [scale, ringMul, Negacyclic.divNat_pair, Negacyclic.modNat_pair, Int.cast_id]
    rw [sum_filter, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rewrite [low_form]
    change 2 * (sg c k e * modpm (swap (t (finProdFinEquiv (r, e)), u (finProdFinEquiv (r, e)))).1.val 8192) = _
    by_cases h : Full (t (finProdFinEquiv (r, e)))
    · rw [mul_left_comm, swap_low h, if_pos h]
      by_cases z : sg c k e = 0
      · simp [z]
      · rw [if_pos ⟨h, z⟩]; ring
    · rw [show swap (t (finProdFinEquiv (r, e)), u (finProdFinEquiv (r, e))) = _ from if_neg h, if_neg h, if_neg fun a => h a.1]
      ring
  rw [← abs_two, ← abs_mul, e1]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)))
  rw [abs_mul, abs_sg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold extra
  split_ifs
  · exact le_rfl
  · rw [abs_le]; unfold modpm; split_ifs <;> omega

/-- The sum over all coefficients, for one `t`, in the mean over the fresh places. -/
theorem fresh_le (c : Fin 256 → ℤ) (h1 : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) (h2 : ∑ k, |c k| ≤ 49) (h3 : #{k | c k ≠ 0} ≤ 49)
    (t : Vec 6 Fq) : 2 * (𝔼 u : Fin (6 * 256) → Fin 8192, ((∑ k, |scale c (low fun i => (swap (t i, u i)).1) k| : ℤ) : ℝ)) ≤
      1536 * 26445 + 49 * ∑ i, (extra (t i) : ℝ) := by
  have one (r : Fin 6) (k : Fin 256) : (𝔼 u : Fin (6 * 256) → Fin 8192,
      (2 : ℝ) * ((|scale c (low fun i => (swap (t i, u i)).1) (finProdFinEquiv (r, k))| : ℤ) : ℝ)) ≤
      26445 + ((∑ e, |c (k - e)| * extra (t (finProdFinEquiv (r, e))) : ℤ) : ℝ) := by
    have w := walk (fun e : Fin 256 => finProdFinEquiv (r, e)) (fun a b h => congrArg Prod.snd (finProdFinEquiv.injective h))
      (sg c k) {e | Full (t (finProdFinEquiv (r, e))) ∧ sg c k e ≠ 0} (fun e he => by
        have z := (mem_filter.1 he).2.2
        unfold sg at z ⊢
        split_ifs at z ⊢ <;> rcases h1 (k - e) with h | h | h <;> simp_all) fun x => |(x : ℝ)|
    have n : #{e | Full (t (finProdFinEquiv (r, e))) ∧ sg c k e ≠ 0} ≤ 49 := by
      refine le_trans (card_le_card_of_injOn (fun e => k - e) (fun e he => ?_) fun a _ b _ h => sub_right_injective h) h3
      have z := (mem_filter.1 he).2.2
      rw [← abs_ne_zero, abs_sg, abs_ne_zero] at z
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, z⟩)
    refine le_trans (expect_le_expect fun u _ => ?_) (le_of_eq_of_le ((expect_add_distrib _ _ _).trans
      (congrArg₂ (· + ·) w (expect_const univ_nonempty _))) (add_le_add (walk_abs n) le_rfl))
    exact_mod_cast coeff_le c t u r k
  have col (r : Fin 6) : ∑ k, ∑ e, |c (k - e)| * extra (t (finProdFinEquiv (r, e))) ≤
      49 * ∑ e, extra (t (finProdFinEquiv (r, e))) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (((Equiv.subRight e).sum_comp fun k => |c k|).trans_le h2) ?_
    unfold extra
    split_ifs <;> norm_num
  rw [mul_expect]
  simp only [Int.cast_sum (R := ℝ) (s := univ) (f := fun k => |scale c (low fun i => (swap (t i, _)).1) k|), mul_sum]
  rw [expect_sum_comm, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine (sum_le_sum fun r _ => sum_le_sum fun k _ => one r k).trans ?_
  have all : ∑ r : Fin 6, ∑ k : Fin 256, ((∑ e, |c (k - e)| * extra (t (finProdFinEquiv (r, e))) : ℤ) : ℝ) ≤
      ∑ r : Fin 6, ∑ e : Fin 256, 49 * (extra (t (finProdFinEquiv (r, e))) : ℝ) := sum_le_sum fun r _ => by
    rw [← mul_sum]
    exact_mod_cast col r
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at all ⊢
  linarith

/-- **The mean size of `c t₀`**, for a uniform `t` and a challenge that reads `t₁` alone. -/
theorem size_mean (o : Vec 6 (Fin 1024) → Out) :
    (𝔼 t : Vec 6 Fq, ((∑ k, |scale (sampleInBall (o (high t))) (low t) k| : ℤ) : ℝ)) ≤ 20650000 := by
  rw [expect_swap]
  have one (t : Vec 6 Fq) := fresh_le (sampleInBall (o (high t))) (sampleInBall_trit _) (sampleInBall_sum _)
    (sampleInBall_count _) t
  have hi (t : Vec 6 Fq) (u : Fin (6 * 256) → Fin 8192) : high (fun i => (swap (t i, u i)).1) = high t :=
    funext fun i => by rewrite [high_form, high_form]; exact swap_high (t i) (u i)
  simp only [hi]
  have h := expect_le_expect (s := univ) fun t _ => one t
  rw [← mul_expect, expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm] at h
  have x : ∑ i : Fin (6 * 256), (𝔼 t : Vec 6 Fq, (extra (t i) : ℝ)) ≤ 1536 * 9.01 := by
    refine (sum_le_sum fun i _ => (expect_one (fun x => (extra x : ℝ)) i).trans_le mean_extra).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  linarith
end Nunatak.Band.RateProof
