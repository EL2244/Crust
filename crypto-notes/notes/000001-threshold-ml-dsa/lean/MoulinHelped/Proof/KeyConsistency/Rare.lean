import Common.Tools.Mean
import Moulin.Proof.Signer.Whole.KeyRealAlg
import MoulinHelped.Proof.KeyConsistency.Plan
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common Moulin.Proof.Up.KeyReal
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

theorem rowsOn_row (w : Weights) (x : Vals) (l : Fin 21) :
    rowsOn w x l = ∑ k, (((w l k).val : ℤ) - 128) • x k + x (1280 + l) := by
  have e : (Fin.ofNat 21 (l : ℕ) : Fin 21) = l := Fin.ext (Nat.mod_eq_of_lt l.2)
  simp only [rowsOn, cut, l.2, if_true, e]
theorem rows_fst (w : Weights) (x : Vals) (l : Fin 21) :
    (rowsOn w x l).1 = Up.weighed w (fun k => (x k).1) l + (x (1280 + l)).1 := by
  rw [rowsOn_row]; simp [Up.weighed, Prod.fst_sum, zsmul_eq_mul]
theorem rows_snd (w : Weights) (x : Vals) (l : Fin 21) :
    (rowsOn w x l).2 = Up.weighed w (fun k => (x k).2) l + (x (1280 + l)).2 := by
  rw [rowsOn_row]; simp [Up.weighed, Prod.snd_sum, zsmul_eq_mul]

theorem keyRare : KeyRare := by
  intro g rid s1 mb mq mbq r good hs hne
  let φ : Vec 5 Fq := fun k => mq k + ((r k).1.valMinAbs : Fq) + (r k).2 - (s1 k : Fq)
  have h0 : φ ≠ 0 := by
    obtain ⟨k, hk⟩ := hne
    intro h
    exact hk (sub_eq_zero.1 (congrFun h k))
  let B (l : Fin 21) : ℤ := (mb l - (r (1280 + l)).1).valMinAbs
  let a (l : Fin 21) : Fq := (B l : Fq) - mbq l - (r (1280 + l)).2
  let b (l : Fin 21) : Fq := a l - ((if 0 ≤ B l then 16476570255361 else -16476570255361 : ℤ) : Fq)
  refine le_trans (mean_mono _ fun ω _ => ?_) (good rid φ a b h0)
  split_ifs with h1 h2
  · exact le_rfl
  any_goals exact zero_le
  refine absurd (fun l => ?_) h2
  generalize g (.tie rid ω) = w at h1 ⊢
  have t := h1 l
  have hk (k : Fin (5 * 256)) : movedOf s1 mb mq mbq k = (((s1 k : ℤ) : Fp), mq k) := by
    simp [movedOf, nth, k.2]
  have hl : movedOf s1 mb mq mbq (1280 + l) = (mb l, mbq l) := by
    simp [movedOf, nth, l.2]
  rw [rows_fst, rows_snd, rows_snd, hl] at t
  simp only [hk] at t
  rw [weighed_int w s1 l, add_sub_assoc] at t
  have ws : |weigh w s1 l| ≤ 1280 * 1920 := (row_small (w l) hs).trans (by norm_num)
  have wd : Up.weighed w (fun k => (((r k).1.valMinAbs : ℤ) : Fq)) l = (weigh w (fun k => (r k).1.valMinAbs) l : Fq) :=
    weighed_int w _ l
  have wφ : Up.weighed w φ l = Up.weighed w mq l + (weigh w (fun k => (r k).1.valMinAbs) l : Fq) +
      Up.weighed w (fun k => (r k).2) l - (weigh w s1 l : Fq) := by
    rw [← wd, ← weighed_int w s1 l]
    simp only [Up.weighed, φ, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [wφ]
  rcases wraps ws (mb l - (r (1280 + l)).1) with e | e
  · left
    have e' : ((weigh w s1 l : Fp) + (mb l - (r (1280 + l)).1)).valMinAbs = weigh w s1 l + B l := by
      simp only [B]; omega
    rw [e'] at t
    push_cast at t
    simp only [a]
    linear_combination -t
  · right
    have e' : ((weigh w s1 l : Fp) + (mb l - (r (1280 + l)).1)).valMinAbs =
        weigh w s1 l + B l - (if 0 ≤ B l then 16476570255361 else -16476570255361) := by
      simp only [B]; omega
    rw [e'] at t
    push_cast at t
    simp only [b, a]
    push_cast
    linear_combination -t
end MoulinHelped
