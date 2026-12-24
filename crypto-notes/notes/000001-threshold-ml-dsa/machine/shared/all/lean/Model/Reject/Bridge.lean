import Model.Reject.Bridge4
import Model.Reject.Assemble
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub
set_option exponentiation.threshold 600
namespace Br
attribute [local instance low] Classical.propDecidable

theorem F2_le : 1 ≤ k2 ^ 𝐧 ∧ k2 ^ 𝐧 ≤ 1 + 1 / 2 ^ 496 := by
  refine ⟨Noise.one_le_pow' one_le_k2 _, ?_⟩
  have := one_add_pow_le (x := 1 / 2 ^ 511) (by grind) 𝐧 (by rw [Noise.cast_lit 11264]; grind)
  rw [Noise.cast_lit 11264] at this
  unfold k2
  generalize (1 + 1 / 2 ^ 511 : ℝ) ^ 𝐧 = X at *
  grind
theorem F3_le : 1 ≤ k3 ^ 𝐧 ∧ k3 ^ 𝐧 ≤ 1 + 1 / 2 ^ 185 := by
  refine ⟨Noise.one_le_pow' one_le_k3 _, ?_⟩
  have := one_add_pow_le (x := 1 / 2 ^ 200) (by grind) 𝐧 (by rw [Noise.cast_lit 11264]; grind)
  rw [Noise.cast_lit 11264] at this
  unfold k3
  generalize (1 + 1 / 2 ^ 200 : ℝ) ^ 𝐧 = X at *
  grind
theorem F1_le : 1 ≤ ofRat FE ^ 4 ∧ ofRat FE ^ 4 ≤ 1 + 3 / 2 ^ 81 := by
  refine ⟨Noise.one_le_pow' one_le_FE _, ?_⟩
  rw [← Real.ofRat_pow, show (1 + 3 / 2 ^ 81 : ℝ) = ofRat (1 + 3 / 2 ^ 81) by
    rw [Real.ofRat_add, Real.ofRat_div, Real.ofRat_pow]; rfl]
  exact Real.ofRat_le.2 (by decide +kernel)

theorem div_facts {G F : ℝ} (hF : 1 ≤ F) (hG : 0 ≤ G) : 0 ≤ G / F ∧ G / F ≤ G ∧ F * (G / F) = G := by
  have e : F * (G / F) = G := by have : F ≠ 0 := by grind
                                 grind
  have a : 0 ≤ G / F := by rw [Field.div_eq_mul_inv]; exact mul_nonneg' hG (Noise.inv_nonneg' (by grind))
  have := mul_le_right a hF
  grind

theorem div_le_of {a b c : ℝ} (hb : 0 < b) (h : a ≤ b * c) : a / b ≤ c := by
  have := kn_div_le (a := a) (c := c) (d := 1) hb (by grind) (by grind)
  grind

theorem ratio_le {G Q H F1 F2 F3 C : ℝ} {b : Nat} (hG : 0 ≤ G) (hQ : 0 < Q) (hH : 0 ≤ H) (h : G ^ (b + 1) ≤ H * Q ^ b)
    (f1 : 1 ≤ F1) (f2 : 1 ≤ F2) (f3 : 1 ≤ F3) (hC : F1 * (F2 * F3) ≤ C) :
    (F1 * (G / F2)) ^ (b + 1) / (Q / (F2 * F3)) ^ b ≤ C ^ (b + 1) * H := by
  have f23 : 1 ≤ F2 * F3 := by have := Noise.mul_le_mul4 (a := 1) (c := 1) (by grind) f2 (by grind) f3; grind
  have d := div_facts f2 hG
  have e := div_facts f23 (Std.le_of_lt hQ)
  have q0 : 0 < Q / (F2 * F3) := kn_div_pos hQ (by grind)
  generalize Q / (F2 * F3) = q at *
  generalize F2 * F3 = F at *
  refine div_le_of (Noise.pow_pos' q0 b) ?_
  have a1 := pow_le_pow_left' (mul_nonneg' (show 0 ≤ F1 by grind) d.1) (mul_le_left (show 0 ≤ F1 by grind) d.2.1) (b + 1)
  refine Std.le_trans a1 ?_
  have p1 := pow_nonneg' (show 0 ≤ F1 by grind) (b + 1)
  have a2 := mul_le_left p1 h
  have a3 := pow_le_pow_left' (mul_nonneg' (show 0 ≤ F1 by grind) (show 0 ≤ F by grind)) hC (b + 1)
  have pq := pow_nonneg' (Std.le_of_lt q0) b
  have pF := pow_nonneg' (show 0 ≤ F by grind) b
  have a4 := mul_le_right (mul_nonneg' pq hH) a3
  have a5 := mul_le_left (mul_nonneg' (mul_nonneg' p1 pF) (mul_nonneg' pq hH)) f23
  rw [← e.2.2, CommSemiring.mul_pow F q] at a2
  rw [CommSemiring.mul_pow F1 F, Semiring.pow_succ F b] at a4
  rw [CommSemiring.mul_pow F1 G]
  generalize F1 ^ (b + 1) = A at *
  generalize C ^ (b + 1) = B at *
  generalize G ^ (b + 1) = X at *
  generalize F ^ b = Y at *
  generalize q ^ b = Z at *
  grind

theorem diff_sum {α : Type} {S : α → Prop} {D g : α → ℝ} {m : ℝ} (hD : SumLe S D 1) (hg : HasSum S g m)
    (hle : ∀ z, S z → g z ≤ D z) : m ≤ 1 ∧ SumLe S (fun z => D z - g z) (1 - m) := by
  have d := hD.hasSum (fun z hz => Std.le_trans (hg.nn z hz) (hle z hz))
  have e := d.sub (f := fun z => D z - g z) (fun _ h => h) (fun z hz => by have := hle z hz; grind)
    (fun z hz => by have := hg.nn z hz; grind)
  have u := ((e.add hg).congr (g := D) (fun _ => Iff.rfl) (fun z _ => by grind)).unique d
  have t := hD.tsum_le
  have n := e.nonneg
  exact ⟨by grind, e.ub.trans (by grind)⟩

end Br
open Br

attribute [local instance low] Classical.propDecidable in
theorem block_of_grid {δ : ℝ} {R : Nat → ℝ} (h : Ev (GridBound δ R)) (e : Nat) (he : e ≤ 1024) {δ' R' : Rat}
    (hδ0 : 0 ≤ δ) (hδ : (1 + 1 / 2 ^ 79) * δ + 1 / 2 ^ 400 ≤ ofRat δ') (hR : (1 + ((e : ℝ) + 2) / 2 ^ 78) * R e ≤ ofRat R') :
    E2E.BlockLemma (e + 1) δ' R' sim := by
  obtain ⟨N, hG, hM⟩ := (h.and (masses (ε := 1 / 2 ^ 402) (by grind))).exists
  intro s _ hk f h1 h2 c hc
  have hν := adm_nuV hk hc
  obtain ⟨Cw, hT⟩ := testSide hk hc
  have hp : PRange := hT.p_range
  obtain ⟨Lg, g0, g1, g2, g3⟩ := hG _ _ _ _ _ hν hT
  have f1 := F1_le
  have f2 := F2_le
  have f3 := F3_le
  have L := (mean_EA (gr.h N) (gr.K N) 𝐧).toLinExp
  have mass := real_mass (s := s) (c := c) hp N (ε := 1 / 2 ^ 402) (fun b x hx => by
    refine Std.le_trans (hM _ b x 1 hν hx (Or.inr rfl)).1 ((mean_EA _ _ _).mono _ _ (fun k => ?_))
    rw [show (fun i => xh x i + 1 * (r2 * dh (nuV s c) i)) = ctr (nuV s c) x from funext (fun i => by unfold ctr; grind)]
    have a := KK_nonneg N b (ctr (nuV s c) x) k
    have i1 : inI N (nuV s c) b k ≤ 1 := by unfold inI iv; split <;> grind
    have := mul_le_right a i1
    rw [Semiring.one_mul] at this; exact this)
  have split : Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧
        (fun k => Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k)))
      = Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧
        (fun k => Lre (gr.h N) (gr.K N) (nuV s c) pv (accA s c) v b (pt (gr.h N) k) - Lg v b k))
        + Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧 (Lg v b)) := by
    rw [← Asm.Epat_add]; congr 1; funext v b
    rw [← L.add]; congr 1; funext k; grind
  have sG := (push_sum h1 h2 N (Φ := Lg) (fun v b k _ => g0 v b k)).mul_right
    (c := (k2 ^ 𝐧)⁻¹) (Noise.inv_nonneg' (by grind))
  have G0 : ∀ z, 0 ≤ push f N Lg z := fun z => push_nonneg h1 h2 N (fun k => g0 _ _ k)
  have GD : ∀ z, Valid 𝐏ₙ 2816 4 z → push f N Lg z * (k2 ^ 𝐧)⁻¹ ≤ D0 s c f z := fun z hz => by
    rw [← Field.div_eq_mul_inv]
    exact div_le_of (by grind) (Std.le_trans (push_mono h1 h2 N (fun k => g1 _ _ k (range_vOf hz))) (real_le h1 h2 hp N hz))
  obtain ⟨m1, sB⟩ := diff_sum (D0_sum s c f) sG GD
  have sH := push_sum h1 h2 N (Φ := fun v b k => Lg v b k ^ (e + 2) / L0 (gr.h N) (gr.K N) b (pt (gr.h N) k) ^ (e + 1))
    (fun v b k _ => by
      rw [Field.div_eq_mul_inv]
      exact mul_nonneg' (pow_nonneg' (g0 v b k) _) (Noise.inv_nonneg' (pow_nonneg' (Std.le_of_lt (L0_pos N b _)) _)))
  have hC : ofRat FE ^ 4 * (k2 ^ 𝐧 * k3 ^ 𝐧) ≤ 1 + 1 / 2 ^ 79 := by
    have a := Noise.mul_le_mul4 (show 0 ≤ k2 ^ 𝐧 by grind) f2.2 (show 0 ≤ k3 ^ 𝐧 by grind) f3.2
    have b := Noise.mul_le_mul4 (show 0 ≤ ofRat FE ^ 4 by grind) f1.2
      (mul_nonneg' (show 0 ≤ k2 ^ 𝐧 by grind) (show 0 ≤ k3 ^ 𝐧 by grind)) a
    refine Std.le_trans b ?_
    grind
  have Q0 : ∀ z, Valid 𝐏ₙ 2816 4 z → 0 < push f N (fun _ b k => L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) z :=
    fun z hz => push_pos h1 h2 hp N hz (fun k => L0_pos N _ _)
  have f23 : 0 < k2 ^ 𝐧 * k3 ^ 𝐧 := mul_pos' (by grind) (by grind)
  refine bridge (good := fun z => if Valid 𝐏ₙ 2816 4 z then ofRat FE ^ 4 * (push f N Lg z / k2 ^ 𝐧) else 0)
    (bad := fun z => if Valid 𝐏ₙ 2816 4 z then ofRat FE ^ 4 * (D0 s c f z - push f N Lg z * (k2 ^ 𝐧)⁻¹) else 0)
    (q := fun z => push f N (fun _ b k => L0 (gr.h N) (gr.K N) b (pt (gr.h N) k)) z / (k2 ^ 𝐧 * k3 ^ 𝐧))
    (δ₀ := ofRat FE ^ 4 * (1 - Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧 (Lg v b)) * (k2 ^ 𝐧)⁻¹))
    (fun z => ?_) (fun z => ?_) (fun z => ?_) ?_ ?_ (fun z hz => ?_) ?_
  · split
    · exact mul_nonneg' (by grind) (div_facts f2.1 (G0 z)).1
    · exact Std.le_refl _
  · split
    · next hz => have := GD z hz; exact mul_nonneg' (by grind) (by grind)
    · exact Std.le_refl _
  · by_cases hz : Valid 𝐏ₙ 2816 4 z
    · rw [if_pos hz, if_pos hz, Field.div_eq_mul_inv]
      have := core_le (s := s) (c := c) h1 h2 hz
      grind
    · rw [if_neg hz, if_neg hz, pm_eq_zero (fun hs => hz (core_supp h1 h2 hν hs).1)]; grind
  · refine (sB.mul_left (c := ofRat FE ^ 4) (by grind)).mono (fun z hz => (core_supp h1 h2 hν hz).1) (fun z hz => ?_)
    rw [if_pos (core_supp h1 h2 hν hz).1]; exact Std.le_refl _
  · refine Std.lt_of_lt_of_le ?_ hδ
    rw [split] at mass
    have n0 := sG.nonneg
    have inv := Field.mul_inv_cancel (a := k2 ^ 𝐧) (by grind)
    generalize Epat pv (fun v b => EA (gr.h N) (gr.K N) 𝐧 (Lg v b)) = g at *
    generalize Epat pv _ = d at *
    generalize (k2 ^ 𝐧)⁻¹ = j at *
    generalize k2 ^ 𝐧 = F at *
    have a : g ≤ g * j + 1 / 2 ^ 496 := by
      have := mul_le_right n0 f2.2
      have e : F * (g * j) = g * (F * j) := by grind
      rw [e, inv] at this
      grind
    have b : 1 - g * j ≤ δ + 1 / 2 ^ 402 + 1 / 2 ^ 496 := by grind
    have := Noise.mul_le_mul4 (show 0 ≤ ofRat FE ^ 4 by grind) f1.2 (show 0 ≤ 1 - g * j by grind) b
    refine Std.lt_of_le_of_lt this ?_
    grind
  · obtain ⟨hv, hb⟩ := core_supp h1 h2 hν hz
    refine ⟨kn_div_pos (Q0 z hv) f23, div_le_of f23 (Std.le_trans (sim_le h1 h2 N z) ?_)⟩
    rw [Semiring.mul_assoc]
    exact mul_le_left (by grind) (sim_ge h1 h2 c hv hb)
  · have c0 := pow_nonneg' (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 79 by grind) (e + 2)
    have e0 := Noise.cast_nonneg (K := ℝ) e
    have e1 : (e : ℝ) ≤ 1024 := by have := Noise.cast_le (K := ℝ) he; rwa [Noise.cast_lit 1024] at this
    have ec : ((e + 2 : Nat) : ℝ) = (e : ℝ) + 2 := by rw [Noise.cast_add, Noise.cast_lit 2]
    have c1 := one_add_pow_le (x := 1 / 2 ^ 79) (by grind) (e + 2) (by rw [ec]; grind)
    rw [ec] at c1
    have r0 := Std.le_trans sH.nonneg (g3 e)
    refine ((sH.ub.mul_left c0).trans ?_).mono (fun z hz => (core_supp h1 h2 hν hz).1) (fun z hz => ?_)
    · refine Std.le_trans (Noise.mul_le_mul4 c0 c1 sH.nonneg (g3 e)) (Std.le_trans ?_ hR)
      refine mul_le_right r0 ?_
      grind
    · have hv := (core_supp h1 h2 hν hz).1
      rw [if_pos hv]
      exact ratio_le (G0 z) (Q0 z hv) (sH.nn z hv)
        (push_holder h1 h2 N (e + 1) z g0 (fun _ b k => L0_pos N b _)) f1.1 f2.1 f3.1 hC

end Rej
