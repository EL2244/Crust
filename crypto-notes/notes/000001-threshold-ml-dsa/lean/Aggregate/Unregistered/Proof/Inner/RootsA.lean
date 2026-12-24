import Aggregate.Inner.Proof.Verifier.RootsA
import Aggregate.Unregistered.Statement.Inner.Link

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Any.XLink

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum
open Aggregate.Iop.Inner.XLink (cat frm cat_lt cat_add fin_four div16 eqv_merge le_four chance_nu)

variable {E : Type} [Field E]

theorem sum_eight (P : ℕ → E) (g : ℕ → E) : ∑ s ∈ range (2 ^ 3), eqv 3 P s * g s =
    (1 + P 2) * ((1 + P 1) * ((1 + P 0) * g 0 + P 0 * g 1) + P 1 * ((1 + P 0) * g 2 + P 0 * g 3)) +
      P 2 * ((1 + P 1) * ((1 + P 0) * g 4 + P 0 * g 5) + P 1 * ((1 + P 0) * g 6 + P 0 * g 7)) := by
  simp +decide only [show (2 : ℕ) ^ 3 = 8 from rfl, sum_range_succ, sum_range_zero, eqv, prod_range_succ,
    prod_range_zero, if_true, if_false]
  ring

theorem sum_eqv_low (a d : ℕ) (p T : ℕ → E) :
    ∑ r ∈ range (2 ^ (a + d)), eqv (a + d) p r * (if r < 2 ^ a then T r else 0) =
      (∏ k ∈ range d, (1 + p (a + k))) * ∑ r ∈ range (2 ^ a), eqv a p r * T r := by
  rw [sum_eqv_add, sum_eq_single 0 (fun h _ h0 => sum_eq_zero fun l _ => by
      have := Nat.mul_le_mul_left (2 ^ a) (Nat.one_le_iff_ne_zero.2 h0)
      rw [if_neg (by omega), mul_zero]) (fun h => absurd (mem_range.2 (by positivity)) h), mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_zero, zero_add, if_pos (mem_range.1 hl), show eqv d (fun k => p (a + k)) 0 =
    ∏ k ∈ range d, (1 + p (a + k)) by simp [eqv]]
  ring

theorem sum_eqv_nu (a : ℕ) (ν p T : ℕ → E) :
    ∑ x ∈ range (2 ^ (a + 2)), eqv (a + 2) (cat 2 ν p) x * T x =
      ∑ b ∈ range (2 ^ 2), eqv 2 ν b * ∑ r ∈ range (2 ^ a), eqv a p r * T (4 * r + b) := by
  have hν : ∀ l, eqv 2 (cat 2 ν p) l = eqv 2 ν l := eqv_congr fun b hb => cat_lt hb _ _
  have hp : (fun k => cat 2 ν p (2 + k)) = p := funext fun k => cat_add 2 k _ _
  rw [add_comm a, sum_eqv_add, sum_comm]
  simp only [hν, hp, mul_sum, mul_assoc]
  rfl

theorem mix_eq (m : ℕ) (low : ℕ → E) (s0 s1 hf x y z : E) : mix (m + 6) low s0 s1 hf x y z =
    (1 + s1) * ((1 + s0) * ((1 + low (m + 2)) * x)) +
      (1 + s1) * (s0 * ((1 + low m) * ((1 + low (m + 1)) * ((1 + low (m + 2)) * y)))) +
      s1 * ((1 + hf) * z) := by
  unfold mix
  rw [show m + 6 - 4 = m + 2 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 6 = m by omega,
    prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, show m + 3 - (m + 2) = 1 by omega,
    show m + 3 - m = 3 by omega]
  simp only [prod_range_succ, prod_range_zero, add_zero]
  ring

noncomputable def leafS (m : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (s low l : ℕ) : E :=
  if s % 4 = 0 then (if low < 2 ^ (m + 2) then G ⟨s / 4 % 2, Nat.mod_lt _ two_pos⟩ (64 * low + l) else 0)
  else if s % 4 = 1 then (if low < 2 ^ m then Gk ⟨s / 4 % 2, Nat.mod_lt _ two_pos⟩ (64 * low + l) else 0)
  else if s / 4 % 2 = 0 then Ga (64 * low + l) else 0

noncomputable def leafJ (m : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (j l : ℕ) : E :=
  leafS m G Gk Ga (j / 2 ^ (m + 3) / 16) (j % 2 ^ (m + 3)) l

noncomputable def leafB (m : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E) (b : ℕ) : ℕ → ℕ → E :=
  fun r s => leafS m G Gk Ga s (r / 16) (4 * (r % 16) + b)

variable (m : ℕ) (G Gk : Fin 2 → ℕ → E) (Ga : ℕ → E)

noncomputable def tabVal (rb tp rt : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ (m + 7 + 7)), eqv (m + 7 + 7) tp x * eqv (m + 7 + 7) rt x *
    ∏ b ∈ range 4, (1 + rb b * leafJ m G Gk Ga (x / 16) (4 * (x % 16) + b))

noncomputable def q8 (rb p : ℕ → E) : E :=
  ∏ b ∈ range 4, (1 + rb b * ext2 (m + 7) 3 (leafB m G Gk Ga b) p)

theorem q8_mdeg (rb : ℕ → E) : MDeg 4 (q8 m G Gk Ga rb) :=
  MDeg.prod (range 4) fun b _ =>
    (MDeg.const 1 1).add ((mdeg_of_aff (aff_ext2 (m + 7) 3 (leafB m G Gk Ga b))).const_mul _)

theorem q8_reads (rb : ℕ → E) : Reads (m + 7 + 3) (q8 m G Gk Ga rb) :=
  fun p p' h => prod_congr rfl fun b _ => by rw [(aff_ext2 (m + 7) 3 (leafB m G Gk Ga b)).reads p p' h]

theorem div16' (q r : ℕ) (hr : r < 2 ^ (m + 7)) :
    (2 ^ (m + 7) * q + r) / 16 / 2 ^ (m + 3) = q ∧ (2 ^ (m + 7) * q + r) / 16 % 2 ^ (m + 3) = r / 16 ∧
      (2 ^ (m + 7) * q + r) % 16 = r % 16 := div16 (m + 1) q r hr

theorem sides_eq [CharP E 2] [Fintype E] (ν p : ℕ → E) :
    ∑ b ∈ range (2 ^ 2), eqv 2 ν b * ext2 (m + 7) 3 (leafB m G Gk Ga b) p =
      mix (m + 6) (frm 4 p) (p (m + 6 + 1)) (p (m + 6 + 2)) (p (m + 6 + 3))
        (extHalves (m + 6 + 2) (cat 2 ν p) (p (m + 6 + 3)) G) (extHalves (m + 6) (cat 2 ν p) (p (m + 6 + 3)) Gk)
        (∑ x ∈ range (2 ^ (m + 6 + 3)), eqv (m + 6 + 3) (cat 2 ν p) x * Ga x) := by
  set y := p (m + 6 + 3) with hy
  have hG : (1 + p (4 + (m + 2))) * extHalves (m + 6 + 2) (cat 2 ν p) y G = ∑ b ∈ range (2 ^ 2), eqv 2 ν b *
      ∑ r ∈ range (2 ^ (m + 7)), eqv (m + 7) p r *
        (if r < 2 ^ (m + 6) then (1 + y) * G 0 (4 * r + b) + y * G 1 (4 * r + b) else 0) := by
    rw [extHalves, sum_eqv_nu, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show m + 7 = m + 6 + 1 from rfl, sum_eqv_low, prod_range_one, show 4 + (m + 2) = m + 6 + 0 by omega]
    ring
  have hK : (1 + p (4 + m)) * ((1 + p (4 + (m + 1))) * ((1 + p (4 + (m + 2))) *
      extHalves (m + 6) (cat 2 ν p) y Gk)) = ∑ b ∈ range (2 ^ 2), eqv 2 ν b *
      ∑ r ∈ range (2 ^ (m + 7)), eqv (m + 7) p r *
        (if r < 2 ^ (m + 4) then (1 + y) * Gk 0 (4 * r + b) + y * Gk 1 (4 * r + b) else 0) := by
    rw [extHalves, show m + 6 = m + 4 + 2 from rfl, sum_eqv_nu, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show m + 7 = m + 4 + 3 from rfl, sum_eqv_low, show 4 + (m + 2) = m + 4 + 2 by omega,
      show 4 + (m + 1) = m + 4 + 1 by omega, show 4 + m = m + 4 + 0 by omega]
    simp only [prod_range_succ, prod_range_zero]
    ring
  rw [mix_eq, show m + 6 + 3 = m + 7 + 2 from rfl, sum_eqv_nu]
  simp only [frm]
  rw [hG, hK]
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [ext2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_assoc (eqv (m + 7) p r)]
  rw [← mul_sum, sum_eight]
  have e : 64 * (r / 16) + (4 * (r % 16) + b) = 4 * r + b := by omega
  have e1 : r / 16 < 2 ^ (m + 2) ↔ r < 2 ^ (m + 6) := by
    have : 2 ^ (m + 6) = 16 * 2 ^ (m + 2) := by ring
    omega
  have e2 : r / 16 < 2 ^ m ↔ r < 2 ^ (m + 4) := by
    have : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
    omega
  simp only [leafB, leafS, e, e1, e2, add_zero, show m + 7 + 2 = m + 6 + 3 from rfl,
    show m + 7 + 1 = m + 6 + 2 from rfl, ← hy, show m + 6 + 1 = m + 7 from rfl]
  norm_num
  split_ifs <;> linear_combination
    (eqv 2 ν b * eqv (m + 7) p r * (1 + y) * p (m + 6 + 2) * p (m + 7) * Ga (4 * r + b)) * two0 (E := E)

variable [CharP E 2]

theorem sum_div16 (P : ℕ → E) (g : ℕ → E) : ∑ q ∈ range (2 ^ (4 + 3)), eqv (4 + 3) P q * g (q / 16) =
    ∑ s ∈ range (2 ^ 3), eqv 3 (fun k => P (4 + k)) s * g s := by
  rw [sum_eqv_add]
  refine sum_congr rfl fun s _ => ?_
  rw [← one_mul (eqv 3 _ s * g s), ← sum_eqv_one 4 P, sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.1 hl
  rw [show (2 ^ 4 * s + l) / 16 = s by omega, mul_assoc]

variable [Fintype E]

theorem tabVal_eq {rb tp rt : ℕ → E} (h : ∀ k < m + 7 + 7, 1 + tp k + rt k ≠ 0) :
    tabVal m G Gk Ga rb tp rt = (∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k)) *
      wSum wtEq (q8 m G Gk Ga rb) (List.range (m + 7 + 3))
        (cat (m + 7) (fun k => tp k * rt k * (1 + tp k + rt k)⁻¹)
          (frm (m + 7 + 4) fun k => tp k * rt k * (1 + tp k + rt k)⁻¹)) := by
  generalize ht : (fun k => tp k * rt k * (1 + tp k + rt k)⁻¹) = t
  have hm : ∀ x, eqv (m + 7 + 7) tp x * eqv (m + 7 + 7) rt x =
      (∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k)) * eqv (m + 7 + 7) t x := fun x => by
    rw [eqv_merge h, ht]
  have h1 : wSum wtEq (q8 m G Gk Ga rb) (List.range (m + 7 + 3)) (cat (m + 7) t (frm (m + 7 + 4) t)) =
      ext2 (m + 7) 3 (fun r s => ∏ b ∈ range 4, (1 + rb b * leafB m G Gk Ga b r s))
        (cat (m + 7) t (frm (m + 7 + 4) t)) := by
    rw [wSum_eq (List.Perm.refl _) (q8_reads m G Gk Ga rb), (aff_ext2 (m + 7) 3 _).extends]
    refine sum_congr rfl fun y _ => ?_
    have := fun T => ext2_pick (E := E) (m + 7) 3 id y (P := bitsOf y) (fun _ _ => rfl) T
    simp only [q8, this]
  rw [h1, tabVal, sum_congr rfl fun x _ => by rw [hm, mul_assoc], ← mul_sum]
  refine congrArg _ ?_
  rw [sum_eqv_add, sum_comm, ext2]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  have h2 := sum_div16 (fun k => t (m + 7 + k))
    (fun s => ∏ b ∈ range 4, (1 + rb b * leafB m G Gk Ga b r s))
  have h3 : eqv (m + 7) (cat (m + 7) t (frm (m + 7 + 4) t)) r = eqv (m + 7) t r :=
    eqv_congr (fun b hb => cat_lt hb _ _) r
  have h4 : (fun k => cat (m + 7) t (frm (m + 7 + 4) t) (m + 7 + k)) = fun k => t (m + 7 + (4 + k)) := by
    funext k; rw [cat_add, frm, add_assoc (m + 7)]
  rw [h3, h4, sum_congr rfl fun x _ => mul_assoc _ _ _, ← mul_sum,
    sum_congr rfl fun x _ => mul_assoc _ _ _, ← mul_sum, ← h2]
  refine congrArg _ (sum_congr rfl fun q _ => ?_)
  obtain ⟨e1, e2, e3⟩ := div16' m q r hr'
  simp only [leafJ, e1, e2, e3, leafB]

def BasesTrue (t : (ℕ → E) × E × E × E × E) : Prop :=
  extHalves (m + 6 + 2) t.1 t.2.1 G = t.2.2.1 ∧ extHalves (m + 6) t.1 t.2.1 Gk = t.2.2.2.1 ∧
    ∑ x ∈ range (2 ^ (m + 6 + 3)), eqv (m + 6 + 3) t.1 x * Ga x = t.2.2.2.2

theorem bases_exist (p : ℕ → E) (y : E) : ∃ v : E × E × E, BasesTrue m G Gk Ga (p, y, v) :=
  ⟨(extHalves (m + 6 + 2) p y G, extHalves (m + 6) p y Gk,
    ∑ x ∈ range (2 ^ (m + 6 + 3)), eqv (m + 6 + 3) p x * Ga x), by simp only [BasesTrue, and_self]⟩

theorem bases_sound {κ : ℚ} (hκ : 4 / (Fintype.card E : ℚ) ≤ κ)
    (rb tp rt : ℕ → E) (dv : E) (h : tabVal m G Gk Ga rb tp rt ≠ dv) :
    Doomed (ENNReal.ofReal κ) (BasesTrue m G Gk Ga) (bases (m + 6) rb tp rt dv) := by
  refine doomed_check.2 fun hp => ?_
  have hp' : ∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k) ≠ 0 := hp
  have hd : ∀ k < m + 7 + 7, 1 + tp k + rt k ≠ 0 := fun k hk =>
    prod_ne_zero_iff.1 hp' k (mem_range.2 hk)
  refine Doomed.bind (fun s hs => ?_)
    (over_sound (eq_sound 4) (q8_mdeg m G Gk Ga rb) (le_four le_rfl hκ) List.nodup_range _ fun e => h ?_)
  · refine doomed_send.2 fun x => doomed_check.2 fun hx => ?_
    have hne : ¬ ∀ b < 4, point x b = ext2 (m + 7) 3 (leafB m G Gk Ga b) s.2 := fun e => hs (by
      rw [← hx, q8, ← Fin.prod_univ_eq_prod_range
        (fun b => 1 + rb b * ext2 (m + 7) 3 (leafB m G Gk Ga b) s.2) 4]
      exact prod_congr rfl fun b _ => by rw [← e b b.2]; simp [point])
    refine doomed_draw_of _ ((chance_nu hne).trans (le_four (by norm_num) hκ)) fun ν hν =>
      doomed_send.2 fun gk => doomed_check.2 fun hc => doomed_ret.2 fun ht => hν ?_
    rw [fin_four _ x (point x) fun b => by simp [point]] at hc
    simp only [Set.mem_ofPred_eq]
    obtain ⟨t1, t2, t3⟩ := ht
    rw [hc, sides_eq]
    exact congr (congr (congrArg _ t1.symm) t2.symm) t3.symm
  · have e' : dv * (∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k))⁻¹ = _ := e
    rw [tabVal_eq m G Gk Ga hd]
    refine (congrArg _ e'.symm).trans ?_
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hp', mul_one]

theorem bases_live {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (rb tp rt : ℕ → E) (dv : E) (hd : ∀ k < m + 7 + 7, 1 + tp k + rt k ≠ 0)
    (h : tabVal m G Gk Ga rb tp rt = dv) :
    ¬ Doomed (ENNReal.ofReal δ) (BasesTrue m G Gk Ga) (bases (m + 6) rb tp rt dv) := by
  have hp : ∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk => hd k (mem_range.1 hk)
  refine nd_check hp (nd_bind (fun s hs => ?_)
    (over_live' (eq_live 4) (q8_mdeg m G Gk Ga rb) h0 h1 List.nodup_range _ ?_))
  · refine nd_send (fun b : Fin 4 => ext2 (m + 7) 3 (leafB m G Gk Ga b) s.2) (nd_check ?_ ?_)
    · rw [hs, q8]
      exact Fin.prod_univ_eq_prod_range (fun b => 1 + rb b * ext2 (m + 7) 3 (leafB m G Gk Ga b) s.2) 4
    refine nd_draw Set.univ h0 (by rwa [chance_univ]) fun ν _ => ?_
    obtain ⟨v, hv⟩ : ∃ v : E × E × E, BasesTrue m G Gk Ga (cat 2 (point ν) s.2, s.2 (m + 6 + 3), v) :=
      bases_exist m G Gk Ga _ _
    refine nd_send v ?_
    refine nd_check ?_ fun hn => doomed_ret.1 hn hv
    obtain ⟨t1, t2, t3⟩ := hv
    rw [fin_four _ _ (fun b => ext2 (m + 7) 3 (leafB m G Gk Ga b) s.2) fun b => rfl, sides_eq]
    exact congr (congr (congrArg _ t1) t2) t3
  · show dv * (∏ k ∈ range (m + 7 + 7), (1 + tp k + rt k))⁻¹ = _
    rw [← h, tabVal_eq m G Gk Ga hd, mul_comm, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

end Aggregate.Iop.Inner.Any.XLink
