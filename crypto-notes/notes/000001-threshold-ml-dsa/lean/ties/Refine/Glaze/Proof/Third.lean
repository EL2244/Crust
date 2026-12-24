import Refine.Glaze.Proof.Third.Two
import Refine.Glaze.Proof.Third.UnderA
import Refine.Glaze.Proof.Third.UnderB
import Refine.Glaze.Proof.Third.UnderC
import Refine.Glaze.Proof.Third.UnderD
import Refine.Glaze.Proof.Wide
import Glaze.Game.Proof.Fixed.Base
/-! # The price of the integer draw at the numbered rows -/
noncomputable section
namespace Refine.Glaze.Third
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Finset Real Rime.Lemmas.Sampler _root_.Glaze.Game.Fixed
open Common (q)
open Refine.Mldsa (par)
set_option exponentiation.threshold 900

def bounds : List ((ℕ × ℕ) × ℕ) := (groupsA ++ groupsB ++ groupsC ++ groupsD).flatMap (·.2)
theorem moment_le {v : ℕ × ℕ} {n : ℕ} (h : (v, n) ∈ bounds) (ok : Gauss.Allowed v) (lo : 496 * v.2 < v.1) :
    moment v ≤ .ofReal (exp (16383 * (n / 2 ^ 131))) := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 h
  have u : under g = true := by
    simp only [List.mem_append] at hg
    rcases hg with ((h | h) | h) | h
    exacts [underA g h, underB g h, underC g h, underD g h]
  have := (close_under ok.1 lo ok.2.2 (under_of u _ hp)).1
  rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
  rw [Rime.Constants.gauss_DV (Rime.Constants.InRange.pos ok), div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]

/-- The three variances of a printed row have bounds with a small sum. -/
def Small (l k : ℕ) (t bits d₁ d₂ d₀ : ℤ) : Prop :=
  let less (d : ℤ) : ℕ × ℕ := ((12 * d ^ 2 - t * ((q - 1) / 2 ^ bits.toNat) ^ 2 - 16 ^ 2 * (12 * t)).toNat, (12 * t).toNat)
  ∃ a ∈ bounds, a.1 = ((d₁ ^ 2 - 16 ^ 2 * t).toNat, t.toNat) ∧ ∃ b ∈ bounds, b.1 = less d₂ ∧ ∃ c ∈ bounds, c.1 = less (if d₀ = 0 then d₂ else d₀) ∧
    (∀ p ∈ [a, b, c], 496 * p.1.2 < p.1.1) ∧ 256 * (l * a.2 + c.2 + (k - 1) * b.2) + 2 ^ 14 ≤ 852000000000000
instance (l k t bits d₁ d₂ d₀) : Decidable (Small l k t bits d₁ d₂ d₀) := by unfold Small; infer_instance
theorem small {r} (h : IsListed r) : Small (par (setOf r.format)).l (par (setOf r.format)).k r.signers.val r.cell_bits.val r.dev1.val
    r.dev2.val r.dev0.val := by
  obtain ⟨a, e, m⟩ := h
  have t := Wide.tabled
  rw [Wide.Tabled, e, spec_ok] at t
  have : ∀ c ∈ a.val.map Wide.shown, Small (par (setOf c.1.1)).l (par (setOf c.1.1)).k c.2[3]! c.2[4]! c.2[5]! c.2[6]! c.2[7]! := by
    rw [t]; decide +kernel
  exact this _ (List.mem_map_of_mem m)

theorem sum_polys (m : ℕ) (f : ℕ → ℝ) : ∑ i : Fin (m * 256), f (i.val / 256) = 256 * ∑ j ∈ range m, f j := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun (c : Fin 256) _ => congrArg f (show _ = j.val by have := c.isLt; simp only [finProdFinEquiv_apply_val]; omega)]
  simp

theorem figure {l k a b c : ℕ} (lk : (l, k) = (5, 6) ∨ (l, k) = (7, 8)) (sum : 256 * (l * a + c + (k - 1) * b) + 2 ^ 14 ≤ 852000000000000) :
    ∑ i : Fin ((l + k) * 256), ((if i.val / 256 < l then a else if i.val / 256 = l then c else b : ℕ) : ℝ) / 2 ^ 131 +
      ((2 : ℕ) : ℝ) * (2 : ℝ) ^ (-118.1 : ℝ) ≤ (2 : ℝ) ^ (-81.4 : ℝ) := by
  have fig : (852000000000000 : ℝ) / 2 ^ 131 ≤ 2 ^ (-81.4 : ℝ) := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-81.4 : ℝ)), ← rpow_mul zero_le_two, show (-81.4 * (10 : ℕ) : ℝ) = -(814 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  have u : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2⁻¹ ^ 118 := Glaze.Proof.two_rpow_le 118 (by norm_num)
  have s := (Nat.cast_le (α := ℝ)).2 sum
  rw [sum_polys (l + k) fun j => ((if j < l then a else if j = l then c else b : ℕ) : ℝ) / 2 ^ 131]
  refine le_trans ?_ fig
  generalize (2 : ℝ) ^ (-118.1 : ℝ) = x at u
  rcases lk with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp only [sum_range_succ, range_zero, sum_empty] <;> norm_num at s u ⊢ <;> linarith
theorem priced {l k : ℕ} {t : Nonce.Rest} {a b c : ℕ} (lk : (l, k) = (5, 6) ∨ (l, k) = (7, 8)) (fit : Gauss.Fits t.v₁ t.v₂ l k)
    (wide : Gauss.Allowed t.v₀) (ha : (t.v₁, a) ∈ bounds) (hb : (t.v₂, b) ∈ bounds) (hc : (t.v₀, c) ∈ bounds)
    (lo : ∀ p ∈ [(t.v₁, a), (t.v₂, b), (t.v₀, c)], 496 * p.1.2 < p.1.1) (sum : 256 * (l * a + c + (k - 1) * b) + 2 ^ 14 ≤ 852000000000000) :
    ∃ p, Play.HasLaw (Nonce.draw l k t) (flat (l + k)) p ∧ Common.renyi 16384 p
      (Common.gaussVec fun i => √((t.var l (i.val / 256)).1 / (t.var l (i.val / 256)).2)) ≤ .ofReal (exp (16383 * 2 ^ (-81.4 : ℝ))) := by
  obtain ⟨p, L, h⟩ := draw_law lk fit
  have m (j : ℕ) : moment (t.var l j) ≤ .ofReal (exp (16383 * (((if j < l then a else if j = l then c else b : ℕ) : ℝ) / 2 ^ 131))) := by
    unfold Nonce.Rest.var
    split_ifs
    exacts [moment_le ha fit.1 (lo _ (.head _)), moment_le hc wide (lo _ (.tail _ (.tail _ (.head _)))), moment_le hb fit.2.1 (lo _ (.tail _ (.head _)))]
  have r := renyi_le 2 (fun i : Fin ((l + k) * 256) => t.var l (i.val / 256))
    (fun i => ((if i.val / 256 < l then a else if i.val / 256 = l then c else b : ℕ) : ℝ) / 2 ^ 131) h fun i => m _
  exact ⟨p, L, r.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (figure lk sum) (by norm_num))))⟩

theorem near : Near := by
  intro r d hr D t ht l k
  obtain ⟨d', -, D', S⟩ := spec_imp_exists (Wide.rowsHold.1 r hr)
  obtain ⟨⟨_, a⟩, ha, ea, ⟨_, b⟩, hb, eb, ⟨_, c⟩, hc, ec, lo, sum⟩ := small hr
  have vs := D.variances; have v0 := D.wide; have vs' := D'.variances; have v0' := D'.wide
  have fit := S.draw.1; have wide := S.wide.1.1
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, D.format.2.2, D'.format.2.2] at vs v0 vs' v0' ht
  rw [vs.1.1, vs.1.2, vs.2.1, vs.2.2, v0.1, v0.2] at ht
  dsimp only at fit ea eb ec
  rw [vs'.1.1, vs'.1.2, vs'.2.1, vs'.2.2, ← ht.1, ← ht.2.1] at fit
  rw [v0'.1, v0'.2, ← ht.2.2] at wide
  rw [Int.toNat_natCast r.cell_bits.val] at eb ec
  obtain rfl := ea.trans ht.1.symm
  obtain rfl := eb.trans ht.2.1.symm
  obtain rfl := ec.trans ht.2.2.symm
  exact priced (by simp only [l, k]; cases r.format <;> decide) fit wide ha hb hc lo sum

theorem claim : Claim := ⟨lanes, oneLaw, apart, near⟩

end Refine.Glaze.Third
