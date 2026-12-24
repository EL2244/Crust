import Aggregate.Unregistered.Proof.Inner.BoolSplitA
import Aggregate.Unregistered.Proof.Inner.BoolSplitB
open Aggregate.Circuit.Unregistered Aggregate.Iop.Inner.BoolProof

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (fullCirc blockCirc sigCirc blockWord sigWord)
open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK.SplitC

open Aggregate.Iop.Inner.Any.BoolK.SplitA Aggregate.Iop.Inner.Any.BoolK.SplitB

variable {K E : Type} [Field K] [Field E] [Algebra K E] (B : Bool8 K E) (D : Drawn E)

def blk (r : ℕ → E) (b : ℕ) : E := eqv 5 (drop 7 r) b

theorem step_block (r : ℕ → E) (b : ℕ) {t : ℕ} (ht : t < 128) : eqv 12 r (128 * b + t) = blk r b * eqv 7 r t := by
  have h := eqv_add (E := E) (a := 7) (l := t) ht 5 b r
  rw [mul_comm (blk r b)]
  exact h

theorem top_eq (r : ℕ → E) : top r = r 8 * r 9 * r 10 * r 11 := by
  simp [top, prod_Ico_eq_prod_range, prod_range_succ]

theorem top15 (r : ℕ → E) : eqv 4 (fun k => r (8 + k)) 15 = top r := by
  rw [top_eq]
  simp [eqv, prod_range_succ, show (15 : ℕ).testBit 0 = true from rfl, show (15 : ℕ).testBit 1 = true from rfl,
    show (15 : ℕ).testBit 2 = true from rfl, show (15 : ℕ).testBit 3 = true from rfl]

theorem step_sig (r : ℕ → E) {t : ℕ} (ht : t < 256) : eqv 12 r (3840 + t) = top r * eqv 8 r t := by
  have h := eqv_add (E := E) (a := 8) (l := t) ht 4 15 r
  rw [top15] at h
  rw [mul_comm (top r)]
  exact h

theorem gen_lin (c : CCirc) (z : ℕ → W) (k₀ k₁ a₀ a₁ : E) (t : ℕ) :
    genAt B D c z (k₀ * a₀) (k₁ * a₁) t = k₀ * genAt B D c z a₀ 0 t + k₁ * genAt B D c z 0 a₁ t := by
  simp only [genAt, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem unit_lin (c : CCirc) (z : ℕ → W) (k₀ k₁ a₀ a₁ : E) (u : ℕ) :
    unitAt B D c z (k₀ * a₀) (k₁ * a₁) u = k₀ * unitAt B D c z a₀ 0 u + k₁ * unitAt B D c z 0 a₁ u := by
  simp only [unitAt]; ring

theorem both (tl U : ℕ) (t0 : ℕ → ℕ) (c : CCirc) (z : ℕ → W) (k₀ k₁ : E) :
    k₀ * part B D tl U t0 0 c z + k₁ * part B D tl U t0 1 c z =
      ∑ t ∈ range 64, genAt B D c z (k₀ * eqv tl D.rt t) (k₁ * eqv tl D.zt t) t +
        ∑ u ∈ range U, unitAt B D c z (k₀ * eqv tl D.rt (t0 u)) (k₁ * eqv tl D.zt (t0 u)) u := by
  simp only [part, on, if_true, if_neg (show ¬ (0 : Fin 2) = 1 by decide), if_neg (show ¬ (1 : Fin 2) = 0 by decide),
    gen_lin, unit_lin, sum_add_distrib, ← mul_sum]
  ring

variable (P : Prop) [Decidable P] (z : ℕ → W)

theorem gen_high (c : CCirc) (hc : c.genRows.length ≤ 1024) (q₀ q₁ : E) {t : ℕ} (ht : 64 ≤ t) :
    genAt B D (cS P c) z q₀ q₁ t = 0 := by
  have h : ∀ g e, e < 8 → ∀ b, rowB (cS P c) z 0 (8 * (16 * t + g) + e) b = false :=
    fun g e he b => rowB_high P c hc z (by omega) he b
  simp only [genAt, h _ 0 (by norm_num), h _ 1 (by norm_num), h _ 2 (by norm_num), h _ 3 (by norm_num),
    h _ 4 (by norm_num), h _ 5 (by norm_num), Chi.bit]
  simp

theorem gen_cut (c : CCirc) (hc : c.genRows.length ≤ 1024) (q₀ q₁ : ℕ → E) {m : ℕ} (hm : 64 ≤ m) :
    ∑ t ∈ range m, genAt B D (cS P c) z (q₀ t) (q₁ t) t = ∑ t ∈ range 64, genAt B D (cS P c) z (q₀ t) (q₁ t) t :=
  (sum_subset (range_subset_range.2 hm) fun t _ ht => gen_high B D P z c hc _ _ (by simpa using ht)).symm

theorem gen_block {b t : ℕ} (hb : b < 30) (ht : t < 128) (q₀ q₁ : E) :
    genAt B D (cS P fullCirc) z q₀ q₁ (128 * b + t) = genAt B D (cS P blockCirc) (z ∘ blockWord b) q₀ q₁ t := by
  have h : ∀ (g : Fin 16) e, e < 8 → ∀ s, rowB (cS P fullCirc) z 0 (8 * (16 * (128 * b + t) + g) + e) s =
      rowB (cS P blockCirc) (z ∘ blockWord b) 0 (8 * (16 * t + g) + e) s := fun g e he s => by
    have := g.2
    rw [show 16 * (128 * b + t) + g = 2048 * b + (16 * t + g) by omega]
    exact rowB_ren P _ (full_gen_block hb (by omega) he) z s
  simp only [genAt, h _ 0 (by norm_num), h _ 1 (by norm_num), h _ 2 (by norm_num), h _ 3 (by norm_num),
    h _ 4 (by norm_num), h _ 5 (by norm_num)]

theorem gen_sig {t : ℕ} (ht : t < 256) (q₀ q₁ : E) :
    genAt B D (cS P fullCirc) z q₀ q₁ (3840 + t) = genAt B D (cS P sigCirc) (z ∘ sigWord) q₀ q₁ t := by
  have h : ∀ (g : Fin 16) e, e < 8 → ∀ s, rowB (cS P fullCirc) z 0 (8 * (16 * (3840 + t) + g) + e) s =
      rowB (cS P sigCirc) (z ∘ sigWord) 0 (8 * (16 * t + g) + e) s := fun g e he s => by
    have := g.2
    rw [show 16 * (3840 + t) + g = 61440 + (16 * t + g) by omega]
    exact rowB_ren P _ (full_gen_sig (by omega) he) z s
  simp only [genAt, h _ 0 (by norm_num), h _ 1 (by norm_num), h _ 2 (by norm_num), h _ 3 (by norm_num),
    h _ 4 (by norm_num), h _ 5 (by norm_num)]

theorem unit_block {b i : ℕ} (hb : b < 30) (hi : i < 5) (q₀ q₁ : E) :
    unitAt B D (cS P fullCirc) z q₀ q₁ (5 * b + i) = unitAt B D (cS P blockCirc) (z ∘ blockWord b) q₀ q₁ i := by
  have h : inp (cS P fullCirc) z (5 * b + i) = inp (cS P blockCirc) (z ∘ blockWord b) i := by
    funext x y s
    exact rowB_ren P _ (full_unit_block hb hi (by have := x.2; have := y.2; omega)) z s
  rw [unitAt, unitAt, h]

theorem unit_sig {i : ℕ} (hi : i < 10) (q₀ q₁ : E) :
    unitAt B D (cS P fullCirc) z q₀ q₁ (150 + i) = unitAt B D (cS P sigCirc) (z ∘ sigWord) q₀ q₁ i := by
  have h : inp (cS P fullCirc) z (150 + i) = inp (cS P sigCirc) (z ∘ sigWord) i := by
    funext x y s
    exact rowB_ren P _ (full_unit_sig hi (by have := x.2; have := y.2; omega)) z s
  rw [unitAt, unitAt, h]

theorem rows_blocks : rowsT B D (cS P fullCirc) z =
    ∑ b ∈ range 30, (blk D.rt b * part B D 7 5 (fun u => 24 * u) 0 (cS P blockCirc) (z ∘ blockWord b) +
      blk D.zt b * part B D 7 5 (fun u => 24 * u) 1 (cS P blockCirc) (z ∘ blockWord b)) +
    (top D.rt * part B D 8 10 (fun u => 128 * (u / 5) + 24 * (u % 5)) 0 (cS P sigCirc) (z ∘ sigWord) +
      top D.zt * part B D 8 10 (fun u => 128 * (u / 5) + 24 * (u % 5)) 1 (cS P sigCirc) (z ∘ sigWord)) := by
  have s1 : ∀ F : ℕ → E, ∑ t ∈ range (2 ^ 12), F t =
      ∑ b ∈ range 30, ∑ t ∈ range 128, F (128 * b + t) + ∑ t ∈ range 256, F (3840 + t) := fun F => by
    rw [show (2 : ℕ) ^ 12 = 128 * 30 + 256 by norm_num, sum_range_add, sum_mul_range]
  have s2 : ∀ F : ℕ → E, ∑ u ∈ range 160, F u =
      ∑ b ∈ range 30, ∑ i ∈ range 5, F (5 * b + i) + ∑ i ∈ range 10, F (150 + i) := fun F => by
    rw [show (160 : ℕ) = 5 * 30 + 10 by norm_num, sum_range_add, sum_mul_range]
  have g1 : ∀ b ∈ range 30, ∑ t ∈ range 128, genAt B D (cS P fullCirc) z (eqv 12 D.rt (128 * b + t))
      (eqv 12 D.zt (128 * b + t)) (128 * b + t) = ∑ t ∈ range 64, genAt B D (cS P blockCirc) (z ∘ blockWord b)
        (blk D.rt b * eqv 7 D.rt t) (blk D.zt b * eqv 7 D.zt t) t := fun b hb => by
    rw [← gen_cut B D P (z ∘ blockWord b) blockCirc Close.block_rows (fun t => blk D.rt b * eqv 7 D.rt t)
      (fun t => blk D.zt b * eqv 7 D.zt t) (show 64 ≤ 128 by norm_num)]
    exact sum_congr rfl fun t ht => by
      rw [gen_block B D P z (mem_range.1 hb) (mem_range.1 ht), step_block _ _ (mem_range.1 ht),
        step_block _ _ (mem_range.1 ht)]
  have g2 : ∑ t ∈ range 256, genAt B D (cS P fullCirc) z (eqv 12 D.rt (3840 + t))
      (eqv 12 D.zt (3840 + t)) (3840 + t) = ∑ t ∈ range 64, genAt B D (cS P sigCirc) (z ∘ sigWord)
        (top D.rt * eqv 8 D.rt t) (top D.zt * eqv 8 D.zt t) t := by
    rw [← gen_cut B D P (z ∘ sigWord) sigCirc Close.sig_rows (fun t => top D.rt * eqv 8 D.rt t)
      (fun t => top D.zt * eqv 8 D.zt t) (show 64 ≤ 256 by norm_num)]
    exact sum_congr rfl fun t ht => by
      rw [gen_sig B D P z (mem_range.1 ht), step_sig _ (mem_range.1 ht), step_sig _ (mem_range.1 ht)]
  have u1 : ∀ b ∈ range 30, ∑ i ∈ range 5, unitAt B D (cS P fullCirc) z (eqv 12 D.rt (tAt (5 * b + i)))
      (eqv 12 D.zt (tAt (5 * b + i))) (5 * b + i) = ∑ i ∈ range 5, unitAt B D (cS P blockCirc) (z ∘ blockWord b)
        (blk D.rt b * eqv 7 D.rt (24 * i)) (blk D.zt b * eqv 7 D.zt (24 * i)) i := fun b hb =>
    sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [unit_block B D P z (mem_range.1 hb) hi, show tAt (5 * b + i) = 128 * b + 24 * i by unfold tAt; omega,
        step_block _ _ (by omega), step_block _ _ (by omega)]
  have u2 : ∑ i ∈ range 10, unitAt B D (cS P fullCirc) z (eqv 12 D.rt (tAt (150 + i)))
      (eqv 12 D.zt (tAt (150 + i))) (150 + i) = ∑ i ∈ range 10, unitAt B D (cS P sigCirc) (z ∘ sigWord)
        (top D.rt * eqv 8 D.rt (128 * (i / 5) + 24 * (i % 5))) (top D.zt * eqv 8 D.zt (128 * (i / 5) + 24 * (i % 5))) i :=
    sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      rw [unit_sig B D P z hi, show tAt (150 + i) = 3840 + (128 * (i / 5) + 24 * (i % 5)) by unfold tAt; omega,
        step_sig _ (by omega), step_sig _ (by omega)]
  rw [rowsT, s1, s2, sum_congr rfl g1, g2, sum_congr rfl u1, u2, both, sum_congr rfl fun b _ => both B D 7 5 _ _ _ _ _,
    sum_add_distrib]
  ring

end Aggregate.Iop.Inner.Any.BoolK.SplitC
