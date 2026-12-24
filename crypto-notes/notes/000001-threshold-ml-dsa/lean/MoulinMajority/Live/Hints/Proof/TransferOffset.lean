import MoulinMajority.Live.Hints.Proof.TransferBase
import MoulinMajority.Live.Rest
import MoulinMajority.Live.Proof.Attempt
import Moulin.Proof.Chain.DitherTry
import Moulin.Witness.Rejection
/-! # The centre of the normal vector is small -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Real Moulin.Proof Classical Shared.Games Common.Subgaussian MoulinMajority.IdealSigner
open Moulin (Fp)
open Moulin.Live (P_real proxy_tail)
open scoped ENNReal

theorem proxy_wide_enough {s V : ℝ} (hs : 0 ≤ s) (hV : s ^ 2 ≤ V) : Proxy1 (gauss s) (fun z => (z : ℝ)) V := by
  rcases hs.lt_or_eq with h | h
  · exact proxy_mono (proxy_gauss h) hV
  · subst h
    intro l
    have : gauss 0 = PMF.pure 0 := by
      unfold gauss
      simp
      rfl
    rw [this, mean_pure]
    have : 0 ≤ V * l ^ 2 / 2 := by have := sq_nonneg l; have : 0 ≤ V := by nlinarith
                                   positivity
    simpa using this
theorem normal_first {a b V : ℝ} (ha : 0 ≤ a) (hV : a ^ 2 ≤ V) : Proxy (IdealSigner.normal a b) (fun x i => (x.1 i : ℝ)) V := fun u => by
  have := proxy_each (m := 5 * 256) (proxy_wide_enough ha hV) u
  simpa only [IdealSigner.normal, mean_bind', mean_pure', mean_const] using this
theorem normal_second {a b V : ℝ} (hb : 0 ≤ b) (hV : b ^ 2 ≤ V) : Proxy (IdealSigner.normal a b) (fun x i => (x.2 i : ℝ)) V := fun u => by
  have := proxy_each (m := 6 * 256) (proxy_wide_enough hb hV) u
  simpa only [IdealSigner.normal, mean_bind', mean_pure', mean_const] using this
theorem tameOften : TameOften := fun a b ha hb h1 h2 => by
  have hP : (0 : ℝ) < Moulin.P := by rw [P_real]; norm_num
  rw [dev_sq, chain_one] at h1
  rw [dev_sq, chain_two] at h2
  have p1 := normal_first (b := b) (V := (4030 * Moulin.P) ^ 2 / 31) ha (h1.trans (by rw [P_real]; norm_num))
  have p2 := normal_second (a := a) (V := (700 * Moulin.P) ^ 2 / 36) hb (h2.trans (by rw [P_real]; norm_num))
  have p3 := normal_second (a := a) (V := (115 * Moulin.P) ^ 2) hb (h2.trans (by rw [P_real]; norm_num))
  set D := IdealSigner.normal a b
  have t1 (k) : mean D (fun u => ind (4030 * Moulin.P ≤ |(u.1 k : ℝ)|)) ≤ .ofReal (2 / 2 ^ 22) := by
    refine (proxy_tail (proxy_coord p1 k) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(4030 * Moulin.P : ℝ) ^ 2 / (2 * ((4030 * Moulin.P) ^ 2 / 31)) = -15.5 by field_simp; norm_num]
    have := exp_neg_le_half (t := 15.5) (m := 22) (by norm_num)
    linarith
  have t2 (k) : mean D (fun u => ind (700 * Moulin.P ≤ |(u.2 k : ℝ)|)) ≤ .ofReal (2 / 2 ^ 25) := by
    refine (proxy_tail (proxy_coord p2 k) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(700 * Moulin.P : ℝ) ^ 2 / (2 * ((700 * Moulin.P) ^ 2 / 36)) = -18 by field_simp; norm_num]
    have := exp_neg_le_half (t := 18) (m := 25) (by norm_num)
    linarith
  have t3 : mean D (fun u => ind (¬ ∑ k, (u.2 k : ℝ) ^ 2 ≤ 1536 * (135 * Moulin.P) ^ 2)) ≤ .ofReal (1 / 2 ^ 50) := by
    have := p3.len (y := 0.37) (T := 1536 * (135 * Moulin.P) ^ 2) (by positivity) (by norm_num) (by
      rw [Fintype.card_fin]; push_cast; nlinarith [sq_nonneg (Moulin.P : ℝ)])
    refine (le_of_eq (mean_congr _ fun u _ => by unfold ind; split_ifs <;> simp_all)).trans (this.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [Fintype.card_fin]
    exact exp_neg_le_half (by norm_num)
  have bad : mean D (fun u => ind ¬ Tame u) ≤ .ofReal 0.001 := calc
    _ ≤ mean D (fun u => ind (((∃ k ∈ univ, 4030 * Moulin.P ≤ |(u.1 k : ℝ)|) ∨ ∃ k ∈ univ, 700 * Moulin.P ≤ |(u.2 k : ℝ)|) ∨
          ¬ ∑ k, (u.2 k : ℝ) ^ 2 ≤ 1536 * (135 * Moulin.P) ^ 2)) := by
        refine mean_ind_mono _ fun u _ h => ?_
        by_contra c
        simp only [not_or, not_exists, not_and, not_le, mem_univ, true_imp_iff] at c
        exact h ⟨fun k => (c.1.1 k).le, fun k => (c.1.2 k).le, not_lt.1 c.2⟩
    _ ≤ (∑ _k : Fin (5 * 256), ENNReal.ofReal (2 / 2 ^ 22) + ∑ _k : Fin (6 * 256), ENNReal.ofReal (2 / 2 ^ 25)) + .ofReal (1 / 2 ^ 50) := by
        refine (mean_ind_or_le ..).trans (add_le_add ((mean_ind_or_le ..).trans (add_le_add ?_ ?_)) t3)
        · exact (mean_ind_exists_le ..).trans (sum_le_sum fun k _ => t1 k)
        · exact (mean_ind_exists_le ..).trans (sum_le_sum fun k _ => t2 k)
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (6 * 256), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have : ENNReal.ofReal 0.999 + .ofReal 0.001 ≤ mean D (fun u => ind (Tame u)) + .ofReal 0.001 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (0.999 + 0.001 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, ← mean_ind_add_not D Tame]
    exact add_le_add le_rfl bad
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this

theorem half_le (e : Fp) : |(e.valMinAbs : ℝ)| ≤ Moulin.P / 2 := by
  have h : 2 * e.valMinAbs.natAbs ≤ Moulin.P := by have := ZMod.natAbs_valMinAbs_le e; omega
  have h' : (2 * e.valMinAbs.natAbs : ℝ) ≤ Moulin.P := by exact_mod_cast h
  rw [Nat.cast_natAbs, Int.cast_abs] at h'
  rw [le_div_iff₀ two_pos, mul_comm]; exact h'
theorem one_place (lift g n : ℕ) (hl : (2 * g * (q * lift) + 1 : ℝ) = Moulin.P) (hg : 1 ≤ g) (hn : n ≤ 128) (x d y : ℤ) (a : Fp) (C : Fq)
    (hx : |x| ≤ 11264 * 200000) (h : ((d + (-(q * lift) * ((x : Fp) - a) - d : Fp).valMinAbs : ℤ) : Fq) + C = y)
    (near : |(y : ℝ) - x / (2 * g)| ≤ n / 2 + |((0 : ℤ) : ℝ)| / Moulin.P + |(x : ℝ)| / (2 * g * Moulin.P)) :
    C = ((y - Chain.Dither.top lift x d a / Moulin.P : ℤ) : Fq) ∧ ∀ e : Fp,
      |((y - Chain.Dither.top lift x d a / Moulin.P : ℤ) : ℝ) + (q * (-(lift * a)).val + e.valMinAbs : ℤ) / Moulin.P + d / Moulin.P| ≤ 66 := by
  have hP : (0 : ℝ) < Moulin.P := by rw [P_real]; norm_num
  refine ⟨?_, fun e => ?_⟩
  · rw [← Chain.Dither.top_back, Chain.Dither.cast_back] at h
    rw [Int.cast_sub, ← h]; ring
  have c := Chain.Dither.top_centre lift x d a
  have r := half_le (-(q * lift) * ((x : Fp) - a) - d : Fp)
  have s := half_le e
  have g1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have n1 : (n : ℝ) ≤ 128 := by exact_mod_cast hn
  have x1 : |(x : ℝ)| ≤ 11264 * 200000 := by exact_mod_cast hx
  have small : |(x : ℝ)| / (2 * g * Moulin.P) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (16476570255361 : ℝ) ≤ g * Moulin.P := by rw [← P_real]; nlinarith
    linarith
  generalize (-(q * lift) * ((x : Fp) - a) - d : Fp).valMinAbs = R at c r
  generalize Chain.Dither.top lift x d a / Moulin.P = Y at c ⊢
  generalize (-(lift * a : Fp)).val = v at c ⊢
  generalize e.valMinAbs = E at s ⊢
  have form : ((y - Y : ℤ) : ℝ) + (q * v + E : ℤ) / Moulin.P + d / Moulin.P =
      (y - x / (2 * g)) + x / (2 * g * Moulin.P) + (E / Moulin.P - R / Moulin.P) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub] at c ⊢
    generalize (Moulin.P : ℝ) = p at c hl hP ⊢
    generalize (q : ℝ) = Q at c hl ⊢
    have l : Q * lift = (p - 1) / (2 * g) := by rw [← hl]; field_simp; ring
    have : (Y : ℝ) = (Q * lift * x + Q * v + R) / p + d / p := by rw [← c]; ring
    rw [this, l]; field_simp; ring
  have b1 : |(x : ℝ) / (2 * g * Moulin.P)| ≤ 1 / 4 := by rwa [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * g * Moulin.P)]
  have b2 : |(E : ℝ) / Moulin.P| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]; linarith
  have b3 : |(R : ℝ) / Moulin.P| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]; linarith
  rw [Int.cast_zero, abs_zero, zero_div] at near
  rw [form, abs_le] at *
  constructor <;> linarith [near.1, near.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
theorem three_sq (a b c : ℝ) : (a + b + c) ^ 2 ≤ 2418 * (a ^ 2 / 2217 + b ^ 2 / 135 + c ^ 2 / 66) := by
  nlinarith [sq_nonneg (a / 2217 - b / 135), sq_nonneg (a / 2217 - c / 66), sq_nonneg (b / 135 - c / 66)]
theorem offset : Offset := fun a C ρ e n β i y ⟨r1, r2, r3⟩ ⟨e1, e2, e3⟩ hn h n1 n2 => by
  have hP : (0 : ℝ) < Moulin.P := by rw [P_real]; norm_num
  have A (k) := one_place row.lift1 row.sc1 n (by rw [P_real]; norm_num [row, Class.row, q]) (by decide) hn _ ((-ρ - e).1 k) (y.1 k) (a.1 k) (C.1 k)
    (Moulin.Witness.mixed_le β _) (congrFun (congrArg Prod.fst h) k) (n1 k)
  have B (k) := one_place row.lift2 row.sc2 n (by rw [P_real]; norm_num [row, Class.row, q]) (by decide) hn _ ((-ρ - e).2 k) (y.2 k) (a.2 k) (C.2 k)
    (Moulin.Witness.mixed_le β _) (congrFun (congrArg Prod.snd h) k) (n2 k)
  refine ⟨(fun k => y.1 k - Chain.Dither.top row.lift1 ((β.nonce i).1 k) ((-ρ - e).1 k) (a.1 k) / Moulin.P,
    fun k => y.2 k - Chain.Dither.top row.lift2 ((β.nonce i).2 k) ((-ρ - e).2 k) (a.2 k) / Moulin.P),
    Prod.ext (funext fun k => (A k).1) (funext fun k => (B k).1), fun e' => ?_⟩
  set κ := middle a _ e'
  have split {u r s : ℝ} (h : |u + ((-r - s) / Moulin.P)| ≤ 66) : ∃ η, |η| ≤ 66 ∧ u = r / Moulin.P + s / Moulin.P + η :=
    ⟨_, h, by ring⟩
  have A' (k) : ∃ η, |η| ≤ 66 ∧ κ.1 k = ρ.1 k / Moulin.P + e.1 k / Moulin.P + η := split (by
    have := (A k).2 (e'.1 k); rwa [show (((-ρ - e).1 k : ℤ) : ℝ) = -ρ.1 k - e.1 k by simp] at this)
  have B' (k) : ∃ η, |η| ≤ 66 ∧ κ.2 k = ρ.2 k / Moulin.P + e.2 k / Moulin.P + η := split (by
    have := (B k).2 (e'.2 k); rwa [show (((-ρ - e).2 k : ℤ) : ℝ) = -ρ.2 k - e.2 k by simp] at this)
  have scaled {u c : ℝ} (h : |u| ≤ c * Moulin.P) : |u / Moulin.P| ≤ c := by rwa [abs_div, abs_of_pos hP, div_le_iff₀ hP]
  have hd : 12 * dev Class.c32.row.d2 ≤ 21720 * Moulin.P := by
    refine (pow_le_pow_iff_left₀ (by unfold dev Moulin.Sampler.spread; positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, dev_sq, chain_two, P_real]; norm_num
  clear_value κ
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · obtain ⟨η, hη, eq⟩ := A' k
    have u := abs_le.1 (scaled (r1 k)); have v := abs_le.1 (scaled (e1 k)); have w := abs_le.1 hη
    rw [eq, abs_le]; constructor <;> linarith [u.1, u.2, v.1, v.2, w.1, w.2]
  · obtain ⟨η, hη, eq⟩ := B' k
    have u := abs_le.1 (scaled ((r2 k).trans hd)); have v := abs_le.1 (scaled (e2 k)); have w := abs_le.1 hη
    rw [eq, abs_le]; constructor <;> linarith [u.1, u.2, v.1, v.2, w.1, w.2]
  have each (k) : κ.2 k ^ 2 ≤ 2418 / 2217 / Moulin.P ^ 2 * (ρ.2 k : ℝ) ^ 2 + 2418 / 135 / Moulin.P ^ 2 * (e.2 k : ℝ) ^ 2 + 2418 * 66 := by
    obtain ⟨η, hη, eq⟩ := B' k
    have : η ^ 2 ≤ 66 ^ 2 := sq_le_sq' (abs_le.1 hη).1 (abs_le.1 hη).2
    rw [eq]
    refine (three_sq ..).trans ?_
    have e : 2418 * (((ρ.2 k : ℝ) / Moulin.P) ^ 2 / 2217 + ((e.2 k : ℝ) / Moulin.P) ^ 2 / 135 + η ^ 2 / 66) =
      2418 / 2217 / Moulin.P ^ 2 * (ρ.2 k : ℝ) ^ 2 + 2418 / 135 / Moulin.P ^ 2 * (e.2 k : ℝ) ^ 2 + 2418 / 66 * η ^ 2 := by ring
    rw [e]; linarith
  refine (sum_le_sum fun k _ => each k).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [dev_sq, chain_two] at r3
  rw [P_real] at e3 ⊢
  push_cast at r3 ⊢
  linarith
end MoulinMajority.Live.Hints
