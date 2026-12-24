import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

noncomputable def gN (W x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * W)) / √(2 * Real.pi * W)

noncomputable def psi (W x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x / W
  | n + 2 => (x * psi W x (n + 1) - ((n : ℝ) + 1) * psi W x n) / W

noncomputable def psiM (W X : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => X / W
  | n + 2 => (X * psiM W X (n + 1) + ((n : ℝ) + 1) * psiM W X n) / W

def cQ (m : List ℕ) (r : ℕ) : ℚ := (tanN r : ℚ) * (Asum m r : ℚ) / ((2 * r)! : ℚ)

def dQ (m : List ℕ) : List ℚ :=
  (List.range' 2 9).foldl (fun (d : List ℚ) (n : ℕ) =>
    d ++ [((List.range' 2 (n - 1)).map fun (r : ℕ) => (r : ℚ) * (cQ m r * d.getD (n - r) 0)).sum / (n : ℚ)])
    [1, 0]

noncomputable def dR (m : List ℕ) (r : ℕ) : ℝ := (((dQ m).getD r 0 : ℚ) : ℝ)

noncomputable def TT (m : List ℕ) : ℝ := 2 ^ (m.length + 1)

noncomputable def sR (m : List ℕ) (W X : ℝ) : ℝ :=
  ∑ r ∈ Finset.range 11, (-1) ^ r * dR m r * psi (W - (Asum m 1 : ℝ)) X (2 * r)

noncomputable def Fr (m : List ℕ) (W X : ℝ) : ℝ := gN (W - (Asum m 1 : ℝ)) X * sR m W X

def mu (m : List ℕ) (b D : ℕ) : ℕ := ∑ i ∈ Finset.range D, m.getD (b + i) 0 * 2 ^ i

noncomputable def ex {M : Type*} [AddCommMonoid M] [Module ℝ M] (m : List ℕ) (b : ℕ) : ℕ → (ℤ → M) → M
  | 0, f => f 0
  | D + 1, f => ex m b D fun u => ∑ k ∈ Finset.range (m.getD (b + D) 0 + 1),
      (((m.getD (b + D) 0).choose k : ℝ) / 2 ^ m.getD (b + D) 0) • f (u + 2 ^ D * (k : ℤ))

noncomputable def Kz (m : List ℕ) (z : ℤ) : ℝ := (ladCount m z : ℝ) / 2 ^ m.sum

noncomputable def Po (m : List ℕ) (V : ℝ) (y : ℤ) : ℝ :=
  ex m 0 m.length fun u => if (2 : ℤ) ^ m.length ∣ u - (y + half m) then
    TT m * Fr m (4 * V) (2 * (y : ℝ) - (2 * (u : ℝ) - (mu m 0 m.length : ℝ))) else 0

noncomputable def eS (a : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => a ^ n / (n ! : ℝ)

noncomputable def gS (A : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (-A / 2) ^ (n / 2) / ((n / 2)! : ℝ) else 0

noncomputable def prS (m : List ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => if n % 2 = 0 then (-1) ^ (n / 2) * dR m (n / 2) else 0

noncomputable def PS (m : List ℕ) : PowerSeries ℝ := prS m * gS (Asum m 1 : ℝ)

noncomputable def cosS (m : List ℕ) (l : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range (m.getD l 0 + 1),
    (((m.getD l 0).choose k : ℝ) / 2 ^ m.getD l 0) • eS (2 ^ l * (2 * (k : ℝ) - (m.getD l 0 : ℝ)))

noncomputable def sinS (m : List ℕ) (l : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range (m.getD l 0 + 1),
    ((-1) ^ k * (((m.getD l 0).choose k : ℝ) / 2 ^ m.getD l 0)) • eS (2 ^ l * (2 * (k : ℝ) - (m.getD l 0 : ℝ)))

noncomputable def cup (m : List ℕ) (l : ℕ) : PowerSeries ℝ := ∏ i ∈ Finset.Ico l m.length, cosS m i

noncomputable def KS (m : List ℕ) (l : ℕ) : PowerSeries ℝ := PS m * sinS m l * cup m (l + 1)

noncomputable def rhoS (m : List ℕ) : PowerSeries ℝ := PS m * cup m 0 - 1

def chiD (D : ℕ) (n : ℤ) : ℤ := if (2 : ℤ) ^ (D + 1) ∣ n then 1 else if (2 : ℤ) ^ D ∣ n then -1 else 0

noncomputable def OS (m : List ℕ) (b D : ℕ) (s : ℤ) : PowerSeries ℝ :=
  ((2 : ℝ) ^ D) • ex m b D fun u => (chiD D (u - s) : ℝ) • eS (2 ^ b * (2 * (u : ℝ) - (mu m b D : ℝ)))

noncomputable def ES (m : List ℕ) (l : ℕ) (s : ℤ) : PowerSeries ℝ :=
  ((2 : ℝ) ^ l) • ex m 0 l fun u => if (2 : ℤ) ^ l ∣ u - s then eS (2 * (u : ℝ) - (mu m 0 l : ℝ)) else 0

noncomputable def absS (f : PowerSeries ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => |PowerSeries.coeff n f|

def NN : ℕ := 96
def N1 : ℕ := 26
def DP : ℕ := 5

def dep (l n : ℕ) : ℕ := if n ≤ N1 then min DP l else 0

noncomputable def majC (m : List ℕ) (l D : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n (eS (mu m 0 (l - D) : ℝ) * absS (KS m l * OS m (l - D) D s))

noncomputable def lev2 (m : List ℕ) (l n : ℕ) : ℝ :=
  (∑ s ∈ Finset.range (2 ^ dep l n), majC m l (dep l n) (s : ℤ) n ^ 2) / 2 ^ dep l n

noncomputable def levS (m : List ℕ) (l n : ℕ) : ℝ :=
  ⨆ s : Fin (2 ^ dep l n), majC m l (dep l n) ((s : ℕ) : ℤ) n

noncomputable def chiR (m : List ℕ) (W : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (NN + 1),
    (PowerSeries.coeff n (rhoS m) ^ 2 + ∑ l ∈ Finset.range m.length, lev2 m l n) * ((n ! : ℝ) / W ^ n)

noncomputable def dbR (m : List ℕ) (W Xm : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (NN + 1),
    (|PowerSeries.coeff n (rhoS m)| + ∑ l ∈ Finset.range m.length, levS m l n) * psiM W Xm n

def dMax (r : ℕ) : ℚ :=
  [1, 0, 1 / 2 ^ 7, 1 / 2 ^ 13, 1 / 2 ^ 16, 1 / 2 ^ 21, 1 / 2 ^ 25, 1 / 2 ^ 29, 1 / 2 ^ 34, 1 / 2 ^ 38,
    1 / 2 ^ 43].getD r 0

structure Par (m : List ℕ) (W : ℝ) : Prop where
  j1 : 1 ≤ m.length
  j12 : m.length ≤ 12
  pos : ∀ l < m.length, 1 ≤ m.getD l 0
  le14 : ∀ l, m.getD l 0 ≤ 14
  even : 2 ∣ m.getD 0 0
  lo : 124 * TT m ^ 2 ≤ W
  hi : W ≤ 496 * TT m ^ 2
  a1 : (Asum m 1 : ℝ) ≤ TT m ^ 2
  muLo : 3 * TT m ≤ (mu m 0 m.length : ℝ)
  muHi : (mu m 0 m.length : ℝ) ≤ 5.1 * TT m
  d : ∀ r, 0 ≤ dR m r ∧ dR m r ≤ (dMax r : ℝ) * TT m ^ (2 * r)

noncomputable def Xw (m : List ℕ) (W : ℝ) : ℝ := 12 * √W + (mu m 0 m.length : ℝ)

def linOf (j Vb : ℕ) : ℕ := if Vb ≤ 451 * 4 ^ j then 44 else 94

end Rime.Lemmas.Sampler.S
