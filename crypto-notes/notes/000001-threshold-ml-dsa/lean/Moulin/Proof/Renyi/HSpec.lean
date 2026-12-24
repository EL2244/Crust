import Moulin.Proof.Renyi.NumSpec

open MeasureTheory Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.H

def ub : List (ℕ × ℕ) := [(0, 0), (0, 0), (12136652, 106), (7191994, 91), (9670054, 77), (10622929, 64), (7344979, 41), (4841673, 39), (9217316, 41), (5678725, 48), (6075232, 42), (7604907, 42), (7988660, 44), (9206946, 51), (7990184, 45), (9529724, 45), (9216242, 46), (8198269, 48), (13532795, 55), (5864801, 49), (13792806, 48), (7821341, 46), (10940484, 46), (8707421, 46), (9519756, 48), (6956291, 50), (9037955, 46), (5522526, 44), (13027425, 45), (7955787, 45), (10426394, 48), (7356679, 48), (8308702, 45), (8348095, 44), (4491845, 43), (10918812, 45), (9426995, 47), (11967636, 50), (6779346, 45), (7887331, 44), (9757537, 44)]

def ubq (j : ℕ) : ℚ := ((ub.getD j (0, 0)).1 : ℚ) / 2 ^ (ub.getD j (0, 0)).2

def zq : List ℚ := [1 / 2, 3 / 5, 7 / 10, 4 / 5, 17 / 20, 9 / 10, 93 / 100, 19 / 20, 97 / 100, 49 / 50, 99 / 100, 199 / 200, 499 / 500, 1 / 1]

def Xl : List (ℕ × ℕ) := [(50115, 45), (34069, 41), (33614, 38), (52913, 36), (62421, 35), (35799, 33), (58599, 33), (40975, 32), (58927, 32), (36472, 31), (48063, 31), (58777, 31), (34956, 30), (41898, 30)]

def Xq (i : ℕ) : ℚ := ((Xl.getD i (0, 0)).1 : ℚ) / 2 ^ (Xl.getD i (0, 0)).2

structure DBH (d : ℕ → ℝ) : Prop where
  d0 : d 0 = 0
  d2 : d 2 = 0
  odd : ∀ k, Odd k → d k = 0
  le : ∀ j, 2 ≤ j → j ≤ 40 → d (2 * j) ^ 2 ≤ (ubq j : ℝ)
  X : ∀ i < zq.length, ∀ n, ∑ k ∈ range n, d k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Ctx (d : ℕ → ℝ) (U : Matrix ι ι ℝ) : Prop where
  card : Fintype.card ι = 84480
  flat : Flat U
  db : DBH d

def K1 : Finset ℕ := (Icc 2 12).image (2 * ·)

def n1l : List (ℕ × ℕ × ℕ) := [(4, 53562, 56), (6, 57420, 56), (8, 38789, 55), (10, 37980, 55), (12, 65234, 51), (14, 42049, 56), (16, 49477, 63), (18, 49862, 73), (20, 49500, 76), (22, 55883, 82), (24, 60484, 89)]

def n1q (k : ℕ) : ℚ :=
  match n1l.find? (fun x => x.1 = k) with
  | some x => (x.2.1 : ℚ) / 2 ^ x.2.2
  | none => 0

noncomputable def AK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  GK d U K y - if K ∈ K1 then FrK d U 1 K y else 0

def SpecL4 (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    nrm (γ ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 9 ∧
    nrm (γ ι) 20 (Num.P20 d U) ≤ 1 / 2 ^ 19 ∧
    nrm (γ ι) 12 (Num.P12 d U) ≤ 1 / 2 ^ 24 ∧
    nrm (γ ι) 6 (Num.P6 d U) ≤ 1 / 2 ^ 46 ∧
    (∀ k ∈ K1, ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ (n1q k : ℝ) ^ 2) ∧
    ∑ K ∈ Ico 64 80, ∫ y, GK d U K y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 234 ∧
    ∑ K ∈ range 80, ∫ y, AK d U K y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 117

def SpecRem (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    ∀ n, ∑ j ∈ range n, ∫ y, GK d U (80 + j) y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 236

end Moulin.Proof.Renyi.H
