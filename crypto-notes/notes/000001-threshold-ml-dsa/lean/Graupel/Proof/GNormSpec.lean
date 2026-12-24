import Graupel.Proof.Rejection.NumSpec
open Graupel.Rejection.Abstract

open MeasureTheory Finset
open scoped ENNReal

namespace Mldsa.LawG.At120

def ub : List (ℕ × ℕ) := [(0, 0), (0, 0), (9489728, 100), (6696878, 94), (7440077, 61), (10039654, 51), (11489388, 48), (6740107, 46), (7190139, 47), (6552399, 49), (10017729, 53), (13624415, 57), (11937242, 59), (7438192, 50), (9858224, 47), (9383663, 45), (9254905, 44), (10675771, 44), (14423089, 45), (9701230, 46), (5109882, 49), (6081408, 50), (8254930, 50), (7511641, 53), (9918783, 48), (6481958, 46), (7417221, 46), (8980997, 47), (9876596, 49), (12791195, 54), (13707247, 56), (4494236, 52), (6231484, 48), (6294989, 46), (6690662, 45), (9597406, 45), (10253770, 45), (4270091, 44), (5665230, 45), (6058072, 46), (10661132, 48)]

def ubq (j : ℕ) : ℚ := ((ub.getD j (0, 0)).1 : ℚ) / 2 ^ (ub.getD j (0, 0)).2

def zq : List ℚ := [1 / 2, 5 / 8, 45 / 64, 51 / 64, 109 / 128, 115 / 128, 119 / 128, 243 / 256, 497 / 512, 1003 / 1024, 1013 / 1024, 2037 / 2048, 4087 / 4096, 1 / 1]

def Xl : List (ℕ × ℕ) := [(47297, 51), (49179, 47), (28965, 44), (21769, 41), (35080, 40), (29173, 38), (37033, 37), (35330, 36), (19697, 34), (29328, 34), (54240, 34), (45058, 33), (33735, 32), (49164, 31)]

def Xq (i : ℕ) : ℚ := ((Xl.getD i (0, 0)).1 : ℚ) / 2 ^ (Xl.getD i (0, 0)).2

structure DBH (d : ℕ → ℝ) : Prop where
  d0 : d 0 = 0
  d2 : d 2 = 0
  odd : ∀ k, Odd k → d k = 0
  le : ∀ j, 2 ≤ j → j ≤ 40 → d (2 * j) ^ 2 ≤ (ubq j : ℝ)
  X : ∀ i < zq.length, ∀ n, ∑ k ∈ range n, d k ^ 2 * ((zq.getD i 0 : ℚ) : ℝ) ^ k ≤ (Xq i : ℝ)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Ctx (d : ℕ → ℝ) (U : Matrix ι ι ℝ) : Prop where
  card : Fintype.card ι = 20480
  flat : Flat U
  db : DBH d

def K1 : Finset ℕ := (Icc 2 20).image (2 * ·)

def n1l : List (ℕ × ℕ × ℕ) := [(4, 42686, 53), (6, 35859, 56), (8, 31622, 45), (10, 49283, 46), (12, 27648, 49), (14, 34145, 54), (16, 43192, 60), (18, 38015, 66), (20, 45814, 73), (22, 27374, 79), (24, 27478, 85), (26, 34295, 86), (28, 32437, 89), (30, 38108, 93), (32, 33317, 97), (34, 45964, 102), (36, 49975, 107), (38, 39420, 112), (40, 56498, 119)]

def n1q (k : ℕ) : ℚ :=
  match n1l.find? (fun x => x.1 = k) with
  | some x => (x.2.1 : ℚ) / 2 ^ x.2.2
  | none => 0

noncomputable def AK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K : ℕ) (y : ι → ℝ) : ℝ :=
  GK d U K y - if K ∈ K1 then FrK d U 1 K y else 0

def SpecL4 (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    nrm (gaussian ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 7 ∧
    nrm (gaussian ι) 20 (Num.P20 d U) ≤ 1 / 2 ^ 16 ∧
    nrm (gaussian ι) 12 (Num.P12 d U) ≤ 1 / 2 ^ 21 ∧
    nrm (gaussian ι) 6 (Num.P6 d U) ≤ 1 / 2 ^ 41 ∧
    (∀ k ∈ K1, ∫ y, FrK d U 1 k y ^ 2 ∂(gaussian ι) ≤ (n1q k : ℝ) ^ 2) ∧
    ∑ K ∈ Ico 64 80, ∫ y, GK d U K y ^ 2 ∂(gaussian ι) ≤ 1 / 2 ^ 221 ∧
    ∑ K ∈ range 80, ∫ y, AK d U K y ^ 2 ∂(gaussian ι) ≤ 1 / 2 ^ 102

def SpecRem (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (d : ℕ → ℝ) (U : Matrix ι ι ℝ), Ctx d U →
    ∀ n, ∑ j ∈ range n, ∫ y, GK d U (80 + j) y ^ 2 ∂(gaussian ι) ≤ 1 / 2 ^ 230

end Mldsa.LawG.At120
