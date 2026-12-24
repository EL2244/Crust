import Aggregate.Inner.Proof.BoolHalf.LinA
import Aggregate.Unregistered.Statement.Inner.BoolDefs
open Aggregate.Circuit.Rounds.Zerocheck

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front
open Aggregate.Iop.Inner.BoolProof (rowB lam chi_row gen_row split32)
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK.StepA

variable {K E : Type} [Field K] [Field E] [Algebra K E] [CharP E 2] (B : Bool8 K E) (D : Drawn E)
  (c : CCirc) (sel : Bool) (z : ℕ → W)

def hf (t y s : ℕ) : E :=
  eqv 12 D.zt t * eqv 5 D.zy y * (D.al 0 * fac (algebraMap K E B.A) c sel z 0 t y s +
    D.al 1 * fac (algebraMap K E B.A) c sel z 1 t y s + D.al 2 * fac (algebraMap K E B.A) c sel z 2 t y s +
    D.al 3 * fac (algebraMap K E B.A) c sel z 3 t y s) +
  D.al 4 * eqv 12 D.rt t * B.zk y * fac (algebraMap K E B.A) c sel z 4 t y s

omit [CharP E 2] in
theorem lhs_eq (i : ℕ) : sides B D i z = ∑ t ∈ range (2 ^ 12), ∑ y ∈ range (2 ^ 5), ∑ s ∈ range 64,
    D.lag s * hf B D (inSlot B.s i) (decide (i < B.s)) z t y s := by
  simp only [sides, facAt, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => sum_congr rfl fun s _ => ?_
  simp only [hf]; ring

theorem pb_facts (t : ℕ) (s : Fin 64) :
    let dd := pb c sel z (t / 2) s
    let b : Fin 2 := ⟨t % 2, Nat.mod_lt _ two_pos⟩
    (∀ y x, dd.B b y x = (decide (t % 128 < 120) && Zerocheck.lin (prev c z t) x y s)) ∧
    (∀ y x, dd.O b y x = (decide (t % 128 < 120) && state 12 z t x y s)) ∧
    (∀ y x, dd.rc b y x =
      (decide (t % 128 < 120) && (sel && rcBit (RC.getD (t % 128 % 24) 0) x y s))) ∧
    (∀ g : Fin 16, dd.a1 b g = rowB c z 0 (8 * (16 * t + g) + 0) s) ∧
    (∀ g : Fin 16, dd.b1 b g = rowB c z 0 (8 * (16 * t + g) + 1) s) ∧
    (∀ g : Fin 16, dd.c1 b g = rowB c z 0 (8 * (16 * t + g) + 2) s) ∧
    (∀ g : Fin 16, dd.a2 b g = rowB c z 0 (8 * (16 * t + g) + 3) s) ∧
    (∀ g : Fin 16, dd.b2 b g = rowB c z 0 (8 * (16 * t + g) + 4) s) ∧
    (∀ g : Fin 16, dd.c2 b g = rowB c z 0 (8 * (16 * t + g) + 5) s) := by
  have ht : 2 * (t / 2) + t % 2 = t := Nat.div_add_mod t 2
  simp only [pb, ht, implies_true, and_self]

def outT (t : ℕ) : E :=
  ∑ y : Fin 5, ∑ x : Fin 5, B.wo (x + 5 * y) * ∑ s : Fin 64, D.lag s * Chi.bit (state 12 z t x y s)

def rcT (j : ℕ) : E :=
  if sel then B.wo 0 * ∑ s : Fin 64, D.lag s * Chi.bit ((RC.getD j 0).getLsbD s) else 0

noncomputable def chiT (t : ℕ) : E :=
  if t % 128 < 120 then
    eqv 12 D.zt t * lam D (Bool8.wb1 B D) (prev c z t) + D.al 4 * eqv 12 D.rt t * lam D B.wb0 (prev c z t) +
      D.al 4 * eqv 12 D.rt t * outT B D z t + D.al 4 * eqv 12 D.rt t * rcT B D sel (t % 128 % 24)
  else 0

theorem per_step (hA : B.A ^ 8 + B.A ^ 4 + B.A ^ 3 + B.A + 1 = 0) (t : ℕ) :
    ∑ y ∈ range (2 ^ 5), ∑ s ∈ range 64, D.lag s * hf B D c sel z t y s =
      chiT B D c sel z t + genAt B D c z (eqv 12 D.rt t) (eqv 12 D.zt t) t := by
  rw [split32 _ fun y h5 h16 => sum_eq_zero fun s _ => by
    simp [hf, fac, show ¬ y < 5 by omega, show ¬ 16 ≤ y by omega]]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hc : ∀ (y : Fin 5) (s : Fin 64), hf B D c sel z t y s =
        ∑ x : Fin 5, (eqv 12 D.zt t * Bool8.wb1 B D (x + 5 * y) + D.al 4 * eqv 12 D.rt t * B.wb0 (x + 5 * y)) *
          Chi.bit (decide (t % 128 < 120) && Zerocheck.lin (prev c z t) x y s) +
        D.al 4 * eqv 12 D.rt t * ∑ x : Fin 5, B.wo (x + 5 * y) *
          (Chi.bit (decide (t % 128 < 120) && state 12 z t x y s) +
            Chi.bit (decide (t % 128 < 120) && (sel && rcBit (RC.getD (t % 128 % 24) 0) x y s))) := by
      intro y s
      obtain ⟨h1, h2, h3, -⟩ := pb_facts c sel z t s
      simp only [hf, fac, dif_pos s.2, dif_pos y.2, Fin.eta]
      rw [chi_row B D hA]
      simp only [h1, h2, h3]
    simp only [sum_range, hc, chiT]
    by_cases ht : t % 128 < 120
    · have hrc : rcT B D sel (t % 128 % 24) =
          ∑ y : Fin 5, ∑ x : Fin 5, B.wo (x + 5 * y) * ∑ s : Fin 64, D.lag s *
            Chi.bit (sel && rcBit (RC.getD (t % 128 % 24) 0) x y s) := by
        unfold rcT
        cases sel
        · simp [Chi.bit]
        · rw [if_pos rfl, Fintype.sum_eq_single (0 : Fin 5), Fintype.sum_eq_single (0 : Fin 5)]
          · simp [rcBit]
          · intro x hx; simp [rcBit, hx, Chi.bit]
          · intro y hy; simp [rcBit, hy, Chi.bit]
      rw [if_pos ht, hrc]
      simp only [ht, decide_true, Bool.true_and, lam, outT, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun s _ => by ring
    · simp [ht, Chi.bit]
  · have hg : ∀ (g : Fin 16) (s : Fin 64), hf B D c sel z t (16 + g) s =
        eqv 12 D.zt t * eqv 5 D.zy (16 + g) *
          (D.al 0 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 0) s) +
            D.al 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 1) s) +
            B.g 1 * D.al 2 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 3) s) +
            D.al 3 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 4) s)) +
        D.al 4 * eqv 12 D.rt t * B.zk (16 + g) *
          (Chi.bit (rowB c z 0 (8 * (16 * t + g) + 2) s) +
            B.g 1 * Chi.bit (rowB c z 0 (8 * (16 * t + g) + 5) s)) := by
      intro g s
      obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6⟩ := pb_facts c sel z t s
      have e1 : ¬ 16 + (g : ℕ) < 5 := by omega
      have e2 : 16 ≤ 16 + (g : ℕ) ∧ 16 + (g : ℕ) < 32 := by have := g.2; omega
      simp only [hf, fac, dif_pos s.2, dif_neg e1, dif_pos e2, Nat.add_sub_cancel_left, Fin.eta]
      rw [gen_row B D]
      simp only [h1, h2, h3, h4, h5, h6]
    simp only [sum_range, hg, genAt]

end Aggregate.Iop.Inner.Any.BoolK.StepA
