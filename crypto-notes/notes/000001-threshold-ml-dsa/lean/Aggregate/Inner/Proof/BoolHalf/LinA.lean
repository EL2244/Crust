import Aggregate.Inner.Proof.BoolHalf.Adj
import Aggregate.Inner.Proof.BoolHalf.Defs
import Aggregate.Inner.Proof.BoolHalf.RowLin
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

variable {K E : Type} [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)
  (c : CCirc) (sel : Bool) (z : ℕ → W)

def hf (t y s : ℕ) : E :=
  eqv 8 D.zt t * eqv 5 D.zy y * (D.al 0 * fac (algebraMap K E B.A) c sel z 0 t y s +
    D.al 1 * fac (algebraMap K E B.A) c sel z 1 t y s + D.al 2 * fac (algebraMap K E B.A) c sel z 2 t y s +
    D.al 3 * fac (algebraMap K E B.A) c sel z 3 t y s) +
  D.al 4 * eqv 8 D.rt t * B.zk y * fac (algebraMap K E B.A) c sel z 4 t y s

omit [CharP E 2] in
theorem lhs_eq :
    (D.al 0 * ∑ t ∈ range (2 ^ 8), eqv 8 D.zt t * ∑ y ∈ range (2 ^ 5), eqv 5 D.zy y *
        ∑ s ∈ range 64, D.lag s * fac (algebraMap K E B.A) c sel z 0 t y s) +
      D.al 1 * (∑ t ∈ range (2 ^ 8), eqv 8 D.zt t * ∑ y ∈ range (2 ^ 5), eqv 5 D.zy y *
        ∑ s ∈ range 64, D.lag s * fac (algebraMap K E B.A) c sel z 1 t y s) +
      D.al 2 * (∑ t ∈ range (2 ^ 8), eqv 8 D.zt t * ∑ y ∈ range (2 ^ 5), eqv 5 D.zy y *
        ∑ s ∈ range 64, D.lag s * fac (algebraMap K E B.A) c sel z 2 t y s) +
      D.al 3 * (∑ t ∈ range (2 ^ 8), eqv 8 D.zt t * ∑ y ∈ range (2 ^ 5), eqv 5 D.zy y *
        ∑ s ∈ range 64, D.lag s * fac (algebraMap K E B.A) c sel z 3 t y s) +
      D.al 4 * ∑ t ∈ range (2 ^ 8), eqv 8 D.rt t * ∑ y ∈ range (2 ^ 5), B.zk y *
        ∑ s ∈ range 64, D.lag s * fac (algebraMap K E B.A) c sel z 4 t y s =
    ∑ t ∈ range (2 ^ 8), ∑ y ∈ range (2 ^ 5), ∑ s ∈ range 64, D.lag s * hf B D c sel z t y s := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
  simp only [hf]; ring

theorem pb_facts (t : ℕ) (s : Fin 64) :
    let dd := pb c sel z (t / 2) s
    let b : Fin 2 := ⟨t % 2, Nat.mod_lt _ two_pos⟩
    (∀ y x, dd.B b y x = (decide (t < 240) && Zerocheck.lin (prev c z t) x y s)) ∧
    (∀ y x, dd.O b y x = (decide (t < 240) && state 8 z t x y s)) ∧
    (∀ y x, dd.rc b y x = (decide (t < 240) && (sel && rcBit (RC.getD (t % 24) 0) x y s))) ∧
    (∀ g : Fin 16, dd.a1 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 0) s)) ∧
    (∀ g : Fin 16, dd.b1 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 1) s)) ∧
    (∀ g : Fin 16, dd.c1 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 2) s)) ∧
    (∀ g : Fin 16, dd.a2 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 3) s)) ∧
    (∀ g : Fin 16, dd.b2 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 4) s)) ∧
    (∀ g : Fin 16, dd.c2 b g = (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 5) s)) := by
  have ht : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
  simp [pb, ht]

noncomputable def chiT (t : ℕ) : E :=
  if t < 240 then
    eqv 8 D.zt t * lam D (Bool8.wb1 B D) (prev c z t) +
      D.al 4 * eqv 8 D.rt t * lam D B.wb0 (prev c z t) +
      D.al 4 * eqv 8 D.rt t * (∑ y : Fin 5, ∑ x : Fin 5, B.wo (x + 5 * y) *
        ∑ s : Fin 64, D.lag s * Chi.bit (state 8 z t x y s)) +
      D.al 4 * eqv 8 D.rt t * (if sel then B.wo 0 *
        ∑ s : Fin 64, D.lag s * Chi.bit ((RC.getD (t % 24) 0).getLsbD s) else 0)
  else 0

noncomputable def genT (t : ℕ) : E :=
  if t < 64 then ∑ g : Fin 16, ∑ s : Fin 64, D.lag s *
    (eqv 8 D.zt t * eqv 5 D.zy (16 + g) *
      (D.al 0 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 0) s) +
        D.al 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 1) s) +
        B.g 1 * D.al 2 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 3) s) +
        D.al 3 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 4) s)) +
      D.al 4 * eqv 8 D.rt t * B.zk (16 + g) *
        (Chi.bit (rowB c z 0 (8 * (16 * t + g) + 2) s) +
          B.g 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 5) s)))
  else 0

omit [CharP E 2] in
theorem split32 (F : ℕ → E) (h : ∀ y, 5 ≤ y → y < 16 → F y = 0) :
    ∑ y ∈ range (2 ^ 5), F y = ∑ y : Fin 5, F y + ∑ g : Fin 16, F (16 + g) := by
  have e1 : ∑ y ∈ range (2 ^ 5), F y = ∑ y ∈ range 16, F y + ∑ g ∈ range 16, F (16 + g) := by
    rw [show (2 : ℕ) ^ 5 = 16 + 16 by norm_num, sum_range_add]
  have e2 : ∑ y ∈ range 16, F y = ∑ y ∈ range 5, F y := by
    rw [show (16 : ℕ) = 5 + 11 from rfl, sum_range_add,
      sum_eq_zero fun y hy => h (5 + y) (by omega) (by have := mem_range.1 hy; omega), add_zero]
  rw [e1, e2, Fin.sum_univ_eq_sum_range (fun y => F y), Fin.sum_univ_eq_sum_range (fun g => F (16 + g))]

theorem per_step (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (t : ℕ) :
    ∑ y ∈ range (2 ^ 5), ∑ s ∈ range 64, D.lag s * hf B D c sel z t y s =
      chiT B D c sel z t + genT B D c z t := by
  rw [split32 _ fun y h5 h16 => sum_eq_zero fun s _ => by
    simp [hf, fac, show ¬ y < 5 by omega, show ¬ 16 ≤ y by omega]]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hc : ∀ (y : Fin 5) (s : Fin 64), hf B D c sel z t y s =
        ∑ x : Fin 5, (eqv 8 D.zt t * Bool8.wb1 B D (x + 5 * y) + D.al 4 * eqv 8 D.rt t * B.wb0 (x + 5 * y)) *
          Chi.bit (decide (t < 240) && Zerocheck.lin (prev c z t) x y s) +
        D.al 4 * eqv 8 D.rt t * ∑ x : Fin 5, B.wo (x + 5 * y) *
          (Chi.bit (decide (t < 240) && state 8 z t x y s) +
            Chi.bit (decide (t < 240) && (sel && rcBit (RC.getD (t % 24) 0) x y s))) := by
      intro y s
      obtain ⟨h1, h2, h3, -⟩ := pb_facts c sel z t s
      simp only [hf, fac, dif_pos s.2, dif_pos y.2, Fin.eta]
      rw [chi_row B D hA]
      simp only [h1, h2, h3]
    simp only [sum_range, hc, chiT]
    by_cases ht : t < 240
    · have hrc : (if sel then B.wo 0 *
          ∑ s : Fin 64, D.lag s * Chi.bit ((RC.getD (t % 24) 0).getLsbD s) else 0) =
          ∑ y : Fin 5, ∑ x : Fin 5, B.wo (x + 5 * y) * ∑ s : Fin 64, D.lag s *
            Chi.bit (sel && rcBit (RC.getD (t % 24) 0) x y s) := by
        cases sel
        · simp [Chi.bit]
        · rw [if_pos rfl, Fintype.sum_eq_single (0 : Fin 5), Fintype.sum_eq_single (0 : Fin 5)]
          · simp [rcBit]
          · intro x hx; simp [rcBit, hx, Chi.bit]
          · intro y hy; simp [rcBit, hy, Chi.bit]
      rw [if_pos ht, hrc]
      simp only [ht, decide_true, Bool.true_and, lam, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
    · simp [ht, Chi.bit]
  · have hg : ∀ (g : Fin 16) (s : Fin 64), hf B D c sel z t (16 + g) s =
        eqv 8 D.zt t * eqv 5 D.zy (16 + g) *
          (D.al 0 * Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 0) s) +
            D.al 1 * Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 1) s) +
            B.g 1 * D.al 2 * Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 3) s) +
            D.al 3 * Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 4) s)) +
        D.al 4 * eqv 8 D.rt t * B.zk (16 + g) *
          (Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 2) s) +
            B.g 1 * Chi.bit (decide (t < 64) && rowB c z 0 (8 * (16 * t + g) + 5) s)) := by
      intro g s
      obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6⟩ := pb_facts c sel z t s
      have e1 : ¬ 16 + (g : ℕ) < 5 := by omega
      have e2 : 16 ≤ 16 + (g : ℕ) ∧ 16 + (g : ℕ) < 32 := by have := g.2; omega
      simp only [hf, fac, dif_pos s.2, dif_neg e1, dif_pos e2, Nat.add_sub_cancel_left, Fin.eta]
      rw [gen_row B D]
      simp only [h1, h2, h3, h4, h5, h6]
    simp only [sum_range, hg, genT]
    by_cases ht : t < 64
    · simp only [ht, decide_true, Bool.true_and, if_true]
    · simp [ht, Chi.bit]

end Aggregate.Iop.Inner.BoolProof
