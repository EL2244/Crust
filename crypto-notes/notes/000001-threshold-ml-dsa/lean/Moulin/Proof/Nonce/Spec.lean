import Moulin.Proof.Renyi.NumSpec

open MeasureTheory Finset
open scoped ENNReal

namespace Moulin.Proof.Nonce
open Moulin.Proof.Renyi

def ub : List (ℕ × ℕ) := [(0, 0), (0, 0), (13750849, 91), (14808182, 86), (10263770, 84), (11207163, 69), (14488985, 61), (8396227, 54), (8789754, 51), (13909135, 52), (16506306, 49), (10608577, 46), (12671723, 47), (9606867, 50), (8558925, 45), (12477182, 45), (15136026, 47), (8847723, 49), (8447095, 45), (12239618, 45), (13093444, 46), (14336389, 49), (13485603, 52), (14719111, 50), (8732220, 53), (12366004, 50), (10160053, 48), (15427629, 49), (15445148, 53), (15558698, 50), (14814012, 48), (15584331, 48), (8642023, 49), (10238527, 51), (10375092, 47), (12392353, 46), (15355498, 46), (11656940, 46), (10171775, 47), (12441370, 50), (14561936, 54)]

def ubq (j : ℕ) : ℚ := ((ub.getD j (0, 0)).1 : ℚ) / 2 ^ (ub.getD j (0, 0)).2

def zq : List ℚ := [1 / 2, 3 / 5, 7 / 10, 4 / 5, 17 / 20, 9 / 10, 93 / 100, 19 / 20, 97 / 100, 49 / 50, 99 / 100, 199 / 200, 499 / 500, 1 / 1]

def Xl : List (ℕ × ℕ) := [(99158, 59), (99660, 54), (80678, 49), (115027, 45), (68215, 42), (82726, 40), (110213, 39), (110053, 38), (119586, 37), (94859, 36), (84081, 35), (122768, 35), (82535, 34), (106406, 34)]

def Xq (i : ℕ) : ℚ := ((Xl.getD i (0, 0)).1 : ℚ) / 2 ^ (Xl.getD i (0, 0)).2

structure DBH (d : ℕ → ℝ) : Prop where
  d0 : d 0 = 0
  d2 : d 2 = 0
  odd : ∀ k, Odd k → d k = 0
  le : ∀ j, 2 ≤ j → j ≤ 40 → d (2 * j) ^ 2 ≤ (ubq j : ℝ)
  X : ∀ i < zq.length, ∀ n, ∑ k ∈ range n, d k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Ctx (d : ℕ → ℝ) (U : Matrix ι ι ℝ) : Prop where
  card : Fintype.card ι = 11264
  flat : Flat U
  db : DBH d

def K1 : Finset ℕ := (Icc 2 12).image (2 * ·)

def n1l : List (ℕ × ℕ × ℕ) := [(4, 40314, 48), (6, 39888, 51), (8, 52982, 56), (10, 35411, 53), (12, 40263, 54), (14, 47121, 56), (16, 39810, 59), (18, 44022, 64), (20, 44567, 67), (22, 34907, 70), (24, 39008, 75)]

def n1q (k : ℕ) : ℚ :=
  match n1l.find? (fun x => x.1 = k) with
  | some x => (x.2.1 : ℚ) / 2 ^ x.2.2
  | none => 0

noncomputable def AK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  GK d U K y - if K ∈ K1 then FrK d U 1 K y else 0

def SpecL4 (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    nrm (γ ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 9 ∧
    nrm (γ ι) 20 (Num.P20 d U) ≤ 1 / 2 ^ 20 ∧
    nrm (γ ι) 12 (Num.P12 d U) ≤ 1 / 2 ^ 22 ∧
    nrm (γ ι) 6 (Num.P6 d U) ≤ 1 / 2 ^ 42 ∧
    (∀ k ∈ K1, ∫ y, FrK d U 1 k y ^ 2 ∂(γ ι) ≤ (n1q k : ℝ) ^ 2) ∧
    ∑ K ∈ Ico 64 80, ∫ y, GK d U K y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 224 ∧
    ∑ K ∈ range 80, ∫ y, AK d U K y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 124

def SpecRem (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    ∀ n, ∑ j ∈ range n, ∫ y, GK d U (80 + j) y ^ 2 ∂(γ ι) ≤ 1 / 2 ^ 236

end Moulin.Proof.Nonce
