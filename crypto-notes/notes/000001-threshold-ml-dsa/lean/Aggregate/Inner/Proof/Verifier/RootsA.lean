import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Inner.Statement.Link

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete

variable {E : Type} [Field E]

theorem cat_lt {m k : ℕ} (h : k < m) (a b : ℕ → E) : cat m a b k = a k := if_pos h

theorem cat_add (m k : ℕ) (a b : ℕ → E) : cat m a b (m + k) = b k := by
  rw [cat, if_neg (by omega), Nat.add_sub_cancel_left]

theorem sum_four (P : ℕ → E) (g : ℕ → E) : ∑ s ∈ range (2 ^ 2), eqv 2 P s * g s =
    (1 + P 0) * (1 + P 1) * g 0 + P 0 * (1 + P 1) * g 1 + (1 + P 0) * P 1 * g 2 + P 0 * P 1 * g 3 := by
  have h : ∀ s, eqv 2 P s = (if s.testBit 0 then P 0 else 1 + P 0) *
      (if s.testBit 1 then P 1 else 1 + P 1) := fun s => by simp [eqv, prod_range_succ]
  have e : (2 : ℕ) ^ 2 = 4 := rfl
  simp only [e, sum_range_succ, sum_range_zero, h, show (0 : ℕ).testBit 0 = false by decide,
    show (0 : ℕ).testBit 1 = false by decide, show (1 : ℕ).testBit 0 = true by decide,
    show (1 : ℕ).testBit 1 = false by decide, show (2 : ℕ).testBit 0 = false by decide,
    show (2 : ℕ).testBit 1 = true by decide, show (3 : ℕ).testBit 0 = true by decide,
    show (3 : ℕ).testBit 1 = true by decide, if_true, Bool.false_eq_true, if_false]
  ring

theorem fin_four (P : ℕ → E) (x : Fin 4 → E) (g : ℕ → E) (h : ∀ b : Fin 4, x b = g b) :
    ∑ b : Fin 4, eqv 2 P b * x b = ∑ s ∈ range (2 ^ 2), eqv 2 P s * g s := by
  simp only [h]
  exact Fin.sum_univ_eq_sum_range (fun s => eqv 2 P s * g s) 4

noncomputable def leafS (m : ℕ) (G Gk : Fin 2 → ℕ → E) (s low l : ℕ) : E :=
  if s % 2 = 0 then G ⟨s / 2 % 2, Nat.mod_lt _ two_pos⟩ (64 * low + l)
  else if low < 2 ^ m then Gk ⟨s / 2 % 2, Nat.mod_lt _ two_pos⟩ (64 * low + l) else 0

noncomputable def leafJ (m : ℕ) (G Gk : Fin 2 → ℕ → E) (j l : ℕ) : E :=
  leafS m G Gk (j / 2 ^ (m + 2) / 16) (j % 2 ^ (m + 2)) l

noncomputable def leafB (m : ℕ) (G Gk : Fin 2 → ℕ → E) (b : ℕ) : ℕ → ℕ → E :=
  fun r s => leafS m G Gk s (r / 16) (4 * (r % 16) + b)

noncomputable def tabVal (m : ℕ) (G Gk : Fin 2 → ℕ → E) (rb tp rt : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ (m + 6 + 6)), eqv (m + 6 + 6) tp x * eqv (m + 6 + 6) rt x *
    ∏ b ∈ range 4, (1 + rb b * leafJ m G Gk (x / 16) (4 * (x % 16) + b))

noncomputable def q8 (m : ℕ) (G Gk : Fin 2 → ℕ → E) (rb p : ℕ → E) : E :=
  ∏ b ∈ range 4, (1 + rb b * ext2 (m + 6) 2 (leafB m G Gk b) p)

theorem q8_mdeg (m : ℕ) (G Gk : Fin 2 → ℕ → E) (rb : ℕ → E) : MDeg 4 (q8 m G Gk rb) :=
  MDeg.prod (range 4) fun b _ =>
    (MDeg.const 1 1).add ((mdeg_of_aff (aff_ext2 (m + 6) 2 (leafB m G Gk b))).const_mul _)

theorem q8_reads (m : ℕ) (G Gk : Fin 2 → ℕ → E) (rb : ℕ → E) : Reads (m + 6 + 2) (q8 m G Gk rb) :=
  fun p p' h => prod_congr rfl fun b _ => by rw [(aff_ext2 (m + 6) 2 (leafB m G Gk b)).reads p p' h]

theorem div16 (m q r : ℕ) (hr : r < 2 ^ (m + 6)) :
    (2 ^ (m + 6) * q + r) / 16 / 2 ^ (m + 2) = q ∧ (2 ^ (m + 6) * q + r) / 16 % 2 ^ (m + 2) = r / 16 ∧
      (2 ^ (m + 6) * q + r) % 16 = r % 16 := by
  have e : 2 ^ (m + 6) = 16 * 2 ^ (m + 2) := by ring
  have h1 : (2 ^ (m + 6) * q + r) / 16 = 2 ^ (m + 2) * q + r / 16 := by
    rw [e, mul_assoc, Nat.mul_add_div (by norm_num)]
  have h2 : r / 16 < 2 ^ (m + 2) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, add_zero]
  · rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · rw [e, mul_assoc, Nat.mul_add_mod]

variable [CharP E 2]

theorem eqv_merge {n : ℕ} {tp rt : ℕ → E} (h : ∀ k < n, 1 + tp k + rt k ≠ 0) (x : ℕ) :
    eqv n tp x * eqv n rt x = (∏ k ∈ range n, (1 + tp k + rt k)) *
      eqv n (fun k => tp k * rt k * (1 + tp k + rt k)⁻¹) x := by
  unfold eqv
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun k hk => ?_
  have := h k (mem_range.1 hk)
  split_ifs
  · field_simp
  · field_simp; ring

theorem sum_div16 (P : ℕ → E) (g : ℕ → E) : ∑ q ∈ range (2 ^ (4 + 2)), eqv (4 + 2) P q * g (q / 16) =
    ∑ s ∈ range (2 ^ 2), eqv 2 (fun k => P (4 + k)) s * g s := by
  rw [sum_eqv_add]
  refine sum_congr rfl fun s _ => ?_
  rw [← one_mul (eqv 2 _ s * g s), ← sum_eqv_one 4 P, sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.1 hl
  rw [show (2 ^ 4 * s + l) / 16 = s by omega, mul_assoc]

theorem tabVal_eq [Fintype E] (m : ℕ) (G Gk : Fin 2 → ℕ → E) {rb tp rt : ℕ → E}
    (h : ∀ k < m + 6 + 6, 1 + tp k + rt k ≠ 0) :
    tabVal m G Gk rb tp rt = (∏ k ∈ range (m + 6 + 6), (1 + tp k + rt k)) *
      wSum wtEq (q8 m G Gk rb) (List.range (m + 6 + 2))
        (cat (m + 6) (fun k => tp k * rt k * (1 + tp k + rt k)⁻¹)
          (frm (m + 6 + 4) fun k => tp k * rt k * (1 + tp k + rt k)⁻¹)) := by
  generalize ht : (fun k => tp k * rt k * (1 + tp k + rt k)⁻¹) = t
  have hm : ∀ x, eqv (m + 6 + 6) tp x * eqv (m + 6 + 6) rt x =
      (∏ k ∈ range (m + 6 + 6), (1 + tp k + rt k)) * eqv (m + 6 + 6) t x := fun x => by
    rw [eqv_merge h, ht]
  have h1 : wSum wtEq (q8 m G Gk rb) (List.range (m + 6 + 2)) (cat (m + 6) t (frm (m + 6 + 4) t)) =
      ext2 (m + 6) 2 (fun r s => ∏ b ∈ range 4, (1 + rb b * leafB m G Gk b r s))
        (cat (m + 6) t (frm (m + 6 + 4) t)) := by
    rw [wSum_eq (List.Perm.refl _) (q8_reads m G Gk rb), (aff_ext2 (m + 6) 2 _).extends]
    refine sum_congr rfl fun y _ => ?_
    have := fun T => ext2_pick (E := E) (m + 6) 2 id y (P := bitsOf y) (fun _ _ => rfl) T
    simp only [q8, this]
  rw [h1, tabVal, sum_congr rfl fun x _ => by rw [hm, mul_assoc], ← mul_sum]
  refine congrArg _ ?_
  rw [sum_eqv_add, sum_comm, ext2]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  have h2 := sum_div16 (fun k => t (m + 6 + k))
    (fun s => ∏ b ∈ range 4, (1 + rb b * leafB m G Gk b r s))
  have h3 : eqv (m + 6) (cat (m + 6) t (frm (m + 6 + 4) t)) r = eqv (m + 6) t r :=
    eqv_congr (fun b hb => cat_lt hb _ _) r
  have h4 : (fun k => cat (m + 6) t (frm (m + 6 + 4) t) (m + 6 + k)) = fun k => t (m + 6 + (4 + k)) := by
    funext k; rw [cat_add, frm, add_assoc (m + 6)]
  rw [h3, h4, sum_congr rfl fun x _ => mul_assoc _ _ _, ← mul_sum,
    sum_congr rfl fun x _ => mul_assoc _ _ _, ← mul_sum, ← h2]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  obtain ⟨e1, e2, e3⟩ := div16 m q r hr'
  simp only [leafJ, e1, e2, e3, leafB]

theorem sides_eq (m : ℕ) (G Gk : Fin 2 → ℕ → E) (ν p : ℕ → E) :
    ∑ b ∈ range (2 ^ 2), eqv 2 ν b * ext2 (m + 6) 2 (leafB m G Gk b) p =
      (1 + p (m + 6)) * extHalves (m + 6 + 2) (cat 2 ν p) (p (m + 6 + 1)) G +
        p (m + 6) * (1 + p (4 + m)) * (1 + p (4 + (m + 1))) *
          extHalves (m + 6) (cat 2 ν p) (p (m + 6 + 1)) Gk := by
  have hν : ∀ l, eqv 2 (cat 2 ν p) l = eqv 2 ν l := eqv_congr fun b hb => cat_lt hb _ _
  have hp : (fun k => cat 2 ν p (2 + k)) = p := funext fun k => cat_add 2 k _ _
  set y := p (m + 6 + 1) with hy
  have hG : extHalves (m + 6 + 2) (cat 2 ν p) y G = ∑ b ∈ range (2 ^ 2), eqv 2 ν b *
      ∑ r ∈ range (2 ^ (m + 6)), eqv (m + 6) p r * ((1 + y) * G 0 (4 * r + b) + y * G 1 (4 * r + b)) := by
    rw [extHalves, show m + 6 + 2 = 2 + (m + 6) by omega, sum_eqv_add, sum_comm]
    simp only [hν, hp, mul_sum, mul_assoc]
    rfl
  have hK : (1 + p (4 + m)) * (1 + p (4 + (m + 1))) * extHalves (m + 6) (cat 2 ν p) y Gk =
      ∑ b ∈ range (2 ^ 2), eqv 2 ν b * ∑ r ∈ range (2 ^ (m + 6)), eqv (m + 6) p r *
        (if r / 16 < 2 ^ m then (1 + y) * Gk 0 (4 * r + b) + y * Gk 1 (4 * r + b) else 0) := by
    rw [extHalves, show m + 6 = 2 + (m + 4) by omega, sum_eqv_add, sum_comm, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show 2 + (m + 4) = m + 4 + 2 by omega, sum_eqv_add, sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    have e : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
    simp only [mul_assoc (eqv (m + 4) p r)]
    rw [← mul_sum, sum_four, if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), hν, hp, show 4 + (m + 1) = m + 4 + 1 by omega, show 4 + m = m + 4 by omega]
    simp only [mul_zero, zero_add, add_zero, show (2 : ℕ) ^ 2 = 4 from rfl]
    ring
  rw [mul_assoc (p (m + 6)), mul_assoc (p (m + 6)), hG, hK, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [ext2, mul_left_comm (1 + p (m + 6)), mul_left_comm (p (m + 6)), ← mul_add, mul_sum (a := 1 + p (m + 6)),
    mul_sum (a := p (m + 6)), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_assoc (eqv (m + 6) p r)]
  rw [← mul_sum, sum_four]
  have e : 64 * (r / 16) + (4 * (r % 16) + b) = 4 * r + b := by omega
  simp only [leafB, leafS, e, add_zero, ← hy]
  norm_num
  split_ifs <;> ring

variable [Fintype E]

def BasesTrue (m : ℕ) (G Gk : Fin 2 → ℕ → E) (t : (ℕ → E) × E × E × E) : Prop :=
  extHalves (m + 6 + 2) t.1 t.2.1 G = t.2.2.1 ∧ extHalves (m + 6) t.1 t.2.1 Gk = t.2.2.2

theorem le_four {κ : ℚ} {d : ℕ} (hd : d ≤ 4) (hκ : 4 / (Fintype.card E : ℚ) ≤ κ) :
    (d : ℚ) / Fintype.card E ≤ κ :=
  le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hd) (by positivity)) hκ

theorem chance_nu {x z : ℕ → E} (h : ¬ ∀ b < 4, x b = z b) :
    Compressed.chance {ν : Fin 2 → E | ∑ b ∈ range (2 ^ 2), eqv 2 (point ν) b * x b =
      ∑ b ∈ range (2 ^ 2), eqv 2 (point ν) b * z b} ≤ ((2 : ℕ) : ℚ) / Fintype.card E := by
  push Not at h
  obtain ⟨b, hb, hne⟩ := h
  refine le_trans (chance_mono fun ν hν => ?_) (chance_zero (aff_ext1 2 fun b => x b - z b)
    ⟨bitsOf b, by rw [sum_eqv_bits (n := 2) hb]; exact sub_ne_zero.2 hne⟩)
  simp only [Set.mem_ofPred_eq, mul_sub, sum_sub_distrib] at hν ⊢
  exact sub_eq_zero.2 hν

theorem bases_sound (m : ℕ) (G Gk : Fin 2 → ℕ → E) {κ : ℚ} (hκ : 4 / (Fintype.card E : ℚ) ≤ κ)
    (rb tp rt : ℕ → E) (dv : E) (h : tabVal m G Gk rb tp rt ≠ dv) :
    Doomed (ENNReal.ofReal κ) (BasesTrue m G Gk) (bases (m + 6) rb tp rt dv) := by
  refine doomed_check.2 fun hp => ?_
  have hd : ∀ k < m + 6 + 6, 1 + tp k + rt k ≠ 0 := fun k hk =>
    prod_ne_zero_iff.1 hp k (mem_range.2 hk)
  refine Doomed.bind (fun s hs => ?_)
    (over_sound (eq_sound 4) (q8_mdeg m G Gk rb) (le_four le_rfl hκ) List.nodup_range _ fun e => h ?_)
  · refine doomed_send.2 fun x => doomed_check.2 fun hx => ?_
    have hne : ¬ ∀ b < 4, point x b = ext2 (m + 6) 2 (leafB m G Gk b) s.2 := fun e => hs (by
      rw [← hx, q8, ← Fin.prod_univ_eq_prod_range
        (fun b => 1 + rb b * ext2 (m + 6) 2 (leafB m G Gk b) s.2) 4]
      exact prod_congr rfl fun b _ => by rw [← e b b.2]; simp [point])
    refine doomed_draw_of _ ((chance_nu hne).trans (le_four (by norm_num) hκ)) fun ν hν =>
      doomed_send.2 fun gk => doomed_check.2 fun hc => doomed_ret.2 fun ht => hν ?_
    rw [fin_four _ x (point x) fun b => by simp [point]] at hc
    simp only [Set.mem_ofPred_eq]
    rw [hc, sides_eq, ← ht.1, ← ht.2]
    rfl
  · rw [tabVal_eq m G Gk hd, ← e]
    show _ * (dv * _) = dv
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hp, mul_one]

theorem bases_live (m : ℕ) (G Gk : Fin 2 → ℕ → E) {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (rb tp rt : ℕ → E) (dv : E) (hd : ∀ k < m + 6 + 6, 1 + tp k + rt k ≠ 0)
    (h : tabVal m G Gk rb tp rt = dv) :
    ¬ Doomed (ENNReal.ofReal δ) (BasesTrue m G Gk) (bases (m + 6) rb tp rt dv) := by
  have hp : ∏ k ∈ range (m + 6 + 6), (1 + tp k + rt k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => hd k (mem_range.1 hk)
  refine nd_check hp (nd_bind (fun s hs => ?_)
    (over_live' (eq_live 4) (q8_mdeg m G Gk rb) h0 h1 List.nodup_range _ ?_))
  · refine nd_send (fun b : Fin 4 => ext2 (m + 6) 2 (leafB m G Gk b) s.2) (nd_check ?_
      (nd_draw Set.univ h0 (by rwa [chance_univ]) fun ν _ =>
        nd_send (extHalves (m + 6 + 2) (cat 2 (point ν) s.2) (s.2 (m + 6 + 1)) G,
          extHalves (m + 6) (cat 2 (point ν) s.2) (s.2 (m + 6 + 1)) Gk)
          (nd_check ?_ fun hn => hn ⟨rfl, rfl⟩)))
    · rw [hs, q8]
      exact Fin.prod_univ_eq_prod_range (fun b => 1 + rb b * ext2 (m + 6) 2 (leafB m G Gk b) s.2) 4
    · rw [fin_four _ _ (fun b => ext2 (m + 6) 2 (leafB m G Gk b) s.2) fun b => rfl, sides_eq]
      rfl
  · show dv * _ = _
    rw [← h, tabVal_eq m G Gk hd, mul_comm, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

end Aggregate.Iop.Inner.XLink
