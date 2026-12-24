import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

def Expand : Prop := ∀ (m : List ℕ) (W l X : ℝ), 0 < (Asum m 1 : ℝ) → (Asum m 1 : ℝ) < W →
  HasSum (fun n => PowerSeries.coeff n (PS m * eS l) * psi W X n) (Fr m W (X - l) / gN W X)

def TailB : Prop := ∀ (m : List ℕ) (W l X : ℝ), Par m W → |l| ≤ (mu m 0 m.length : ℝ) → |X| ≤ Xw m W →
  |Fr m W (X - l) / gN W X -
    ∑ n ∈ Finset.range (NN + 1), PowerSeries.coeff n (PS m * eS l) * psi W X n| ≤ 1 / 2 ^ 65

def Orth : Prop := ∀ (W T θ : ℝ) (q : ℕ → ℝ), 0 < T → 100 * T ^ 2 ≤ W →
  Summable (fun g : ℤ => gN W (θ + T * g) * (∑ n ∈ Finset.range (NN + 1), q n * psi W (θ + T * g) n) ^ 2) ∧
  T * ∑' g : ℤ, gN W (θ + T * g) * (∑ n ∈ Finset.range (NN + 1), q n * psi W (θ + T * g) n) ^ 2 ≤
    (1 + 1 / 2 ^ 100) * ∑ n ∈ Finset.range (NN + 1), q n ^ 2 * ((n ! : ℝ) / W ^ n)

def LadEx : Prop := ∀ (m : List ℕ) (z : ℤ),
  Kz m z = ex m 0 m.length fun u => if u - half m = z then (1 : ℝ) else 0

def HaarL2 : Prop := ∀ (m : List ℕ), (∀ l < m.length, 1 ≤ m.getD l 0) → ∀ n : ℕ,
  (∑ s ∈ Finset.range (2 ^ m.length), PowerSeries.coeff n (PS m * ES m m.length (s : ℤ) - 1) ^ 2) / 2 ^ m.length ≤
    PowerSeries.coeff n (rhoS m) ^ 2 + ∑ l ∈ Finset.range m.length, lev2 m l n

def HaarSup : Prop := ∀ (m : List ℕ), (∀ l < m.length, 1 ≤ m.getD l 0) → ∀ (n : ℕ) (s : ℤ),
  |PowerSeries.coeff n (PS m * ES m m.length s - 1)| ≤
    |PowerSeries.coeff n (rhoS m)| + ∑ l ∈ Finset.range m.length, levS m l n

def CoreAt (m : List ℕ) (V chi db : ℝ) : Prop :=
  (∀ y : ℤ, |2 * (y : ℝ)| ≤ Xw m (4 * V) → |Po m V y - gN V y| ≤ db * gN V y) ∧
  ∀ Wn : Finset ℤ, (∀ y ∈ Wn, |2 * (y : ℝ)| ≤ Xw m (4 * V)) →
    ∑ y ∈ Wn, (Po m V y - gN V y) ^ 2 / gN V y ≤ chi

def Core : Prop := ∀ (m : List ℕ) (V : ℝ), Par m (4 * V) →
  CoreAt m V (1.001 * chiR m (4 * V) + 1 / 2 ^ 118) (dbR m (4 * V) (Xw m (4 * V)) + 1 / 2 ^ 65)

def FixAt (num den : ℕ) : Prop :=
  let m := ladder num den
  let W : ℝ := 4 * ((num : ℝ) / den)
  (pList num den m).length = 256 ∧ ∀ g < 256,
    (inCut num den m.length g = true →
      |(((pList num den m).getD g 0 : ℤ) : ℝ) - 2 ^ 256 * (if g = 0 then 1 else 2) *
          (Real.exp (-(TT m * g) ^ 2 / (2 * (W - (Asum m 1 : ℝ)))) * sR m W (TT m * g))| ≤
        2 ^ 128 * Real.exp (-(TT m * g) ^ 2 / (2 * (W - (Asum m 1 : ℝ))))) ∧
    (inCut num den m.length g = false → (pList num den m).getD g 0 = 0)

def FixErr : Prop := ∀ num den : ℕ, 0 < den → Par (ladder num den) (4 * ((num : ℝ) / den)) → FixAt num den

def SNear : Prop := ∀ (m : List ℕ) (W X : ℝ), Par m W → |X| ≤ 13 * √W → |sR m W X - 1| ≤ 1 / 50

def Asm : Prop := ∀ num den : ℕ, 0 < den → Par (ladder num den) (4 * ((num : ℝ) / den)) →
  WeightsOK (weights num den) → FixAt num den → ∀ chi db : ℝ,
  CoreAt (ladder num den) ((num : ℝ) / den) chi db → chi ≤ 1 / 2 ^ 100 → db ≤ 1 / 2 ^ 23 - 1 / 2 ^ 30 →
  ∀ Vb : ℕ, num ≤ Vb * den → ∀ a : ℕ, 1024 ≤ a → a ≤ 16384 → ∀ eps : ℝ,
  (a : ℝ) / 2 * 1.007 * chi + (a : ℝ) / 2 ^ 114 + 1.001 * (linOf (ladder num den).length Vb : ℝ) / 2 ^ 104 ≤ eps →
  SampClose num den a eps ((2 : ℝ) ^ (-23 : ℝ))

noncomputable def epsS (a : ℕ) : ℝ :=
  if a = 1024 then (2 : ℝ) ^ (-96.07 : ℝ) else if a = 2048 then (2 : ℝ) ^ (-95.29 : ℝ) else (2 : ℝ) ^ (-92.43 : ℝ)

def CertAt (m : List ℕ) (Va Vb : ℕ) : Prop := ∀ V : ℝ, (Va : ℝ) ≤ V → V ≤ Vb →
  Par m (4 * V) ∧ 1.001 * chiR m (4 * V) + 1 / 2 ^ 118 ≤ 1 / 2 ^ 100 ∧
  dbR m (4 * V) (Xw m (4 * V)) + 1 / 2 ^ 65 ≤ 1 / 2 ^ 23 - 1 / 2 ^ 30 ∧
  ∀ a ∈ ({1024, 2048, 16384} : Finset ℕ),
    (a : ℝ) / 2 * 1.007 * (1.001 * chiR m (4 * V) + 1 / 2 ^ 118) + (a : ℝ) / 2 ^ 114 +
      1.001 * (linOf m.length Vb : ℝ) / 2 ^ 104 ≤ epsS a

end Rime.Lemmas.Sampler.S
