import MoulinTracked.Proof.Lines35.LibLinesB

open MeasureTheory Matrix Finset
open scoped BigOperators Classical

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

noncomputable def chiT (σ : Fin XS → Bool) (T : Finset (Fin XS)) : ℝ := ∏ x ∈ T, sgn σ x

noncomputable def lc (G : PLines ι Pt XS) (ρ : ℝ) (a : ι) (T : Finset (Fin XS)) (k : ℕ) : ℝ :=
  ρ ^ k * ((∑ ω : LCoin XS, chiT ω.1 T * h k (G.tl a ω / G.σt)) / (Fintype.card (LCoin XS) : ℝ))

abbrev Sub (ι : Type) (XS : ℕ) := ι → Finset (Fin XS)

def inc (S : Sub ι XS) : Finset (ι × Fin XS) := univ.filter fun e => e.2 ∈ S e.1
def lns (S : Sub ι XS) : Finset ι := univ.filter fun a => (S a).Nonempty

def EvenS (G : PLines ι Pt XS) (S : Sub ι XS) : Prop :=
  ∀ p : Pt, Even ((inc S).filter fun e => G.pt e.1 e.2 = p).card

noncomputable def chiS (A : ι → Fin XS → Bool) (S : Sub ι XS) : ℝ := ∏ a, chiT (A a) (S a)

noncomputable def GS (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) :
    (ι → ℝ) → ℝ :=
  Pi (rot U (chaos univ K fun m => ∏ a, lc G ρ a (S a) (m a)))

def Expand (G : PLines ι Pt XS) : Prop :=
  ∀ (U : Matrix ι ι ℝ) (ρ : ℝ), Uᵀ * U = 1 → ρ ≠ 0 → ∀ A K y,
    wick (projK (G.src U ρ A) ρ K) y = ∑ S ∈ univ.filter (EvenS G), chiS A S * GS G U ρ S K y

noncomputable def wS (G : PLines ι Pt XS) (ρ : ℝ) (S : Sub ι XS) (K : ℕ) : ℝ :=
  ∑ m ∈ piAntidiag (lns S) K, ∏ a ∈ lns S, lc G ρ a (S a) (m a) ^ 2

noncomputable def Zd (G : PLines ι Pt XS) (ρ : ℝ) (d K : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Sub ι XS => EvenS G S ∧ (inc S).card = d), wS G ρ S K

structure BetaLe (U : Matrix ι ι ℝ) (K : ℕ) (b : ℕ → ℝ) : Prop where
  le : ∀ R : Finset ι, R.Nonempty → betaS U R K ≤ b R.card
  nonneg : ∀ r, 0 ≤ b r
  mono : Monotone b

structure LineLe (G : PLines ι Pt XS) (ρ : ℝ) (K : ℕ) (dm : ℕ → ℝ) : Prop where
  zero : dm 0 = 0
  le : ∀ a k, 1 ≤ k → k ≤ K → |lc G ρ a ∅ k| ≤ dm k

def ZeroL2 (G : PLines ι Pt XS) : Prop :=
  ∀ (U : Matrix ι ι ℝ) (ρ : ℝ) (K : ℕ) (b dm db : ℕ → ℝ), Flat U → ρ ≠ 0 → 1 ≤ K → BetaLe U K b →
    LineLe G ρ K dm →
    (√(∫ y, wick (projK (G.srcInd U ρ) ρ K) y ^ 2 ∂(γ ι)) ≤
      ∑ r ∈ Icc 1 K, ((Fintype.card ι).choose r : ℝ) * √(aRK dm r K * b r)) ∧
    ((Fintype.card ι : ℝ) * db K = ∑ a, lc G ρ a ∅ K →
      √(∫ y, wick (projK (G.srcInd U ρ) ρ K - FP db U 1 K) y ^ 2 ∂(γ ι)) ≤
        ∑ r ∈ Icc 2 K, ((Fintype.card ι).choose r : ℝ) * √(aRK dm r K * b r))

structure Geo8 (G : PLines ι Pt XS) (D : ℕ) : Prop where
  pos : ∀ a b x y, G.pt a x = G.pt b y → x = y
  once : ∀ a b x y, x ≠ y → G.pt a x = G.pt b x → G.pt a y = G.pt b y → a = b
  tri : ∀ a b c x y z, a ≠ b → b ≠ c → a ≠ c → G.pt a x = G.pt b x → G.pt b y = G.pt c y →
    G.pt c z = G.pt a z → x = y
  deg : ∀ p x, (univ.filter fun a => G.pt a x = p).card ≤ D

structure Peel (W : ι → Finset (Fin XS) → ℝ) (om : ι → Fin XS → Fin XS → ℝ)
    (M cl : Fin XS → Fin XS → ℝ) : Prop where
  W0 : ∀ a, W a ∅ = 1
  Wn : ∀ a T, 0 ≤ W a T
  omn : ∀ a x y, 0 ≤ om a x y
  peel : ∀ a T x, x ∈ T → W a T ≤ ∑ y ∈ T.erase x, om a x y * W a ((T.erase x).erase y)
  hM : ∀ a x y, om a x y ≤ M x y
  hcl : ∀ a b x0 x y, om a x0 x * om b y x0 ≤ cl x y

noncomputable def ZW (G : PLines ι Pt XS) (W : ι → Finset (Fin XS) → ℝ) (L : ℕ) : ℝ :=
  ∑ S ∈ univ.filter (fun S : Sub ι XS => EvenS G S ∧ (inc S).card = 2 * L), ∏ a, W a (S a)

noncomputable def Rl (H D : ℕ) (M cl : Fin XS → Fin XS → ℝ) (l : ℕ) : ℝ :=
  H * ((D : ℝ) - 1) ^ (l - 2) * ∑ x, ∑ y, ((Matrix.of M) ^ (l - 2)) x y * cl x y

def TrailBound (G : PLines ι Pt XS) : Prop :=
  ∀ (D : ℕ) (W : ι → Finset (Fin XS) → ℝ) (om : ι → Fin XS → Fin XS → ℝ) (M cl : Fin XS → Fin XS → ℝ),
    1 ≤ D → Geo8 G D → Peel W om M cl → ∀ L : ℕ,
      2 * (L : ℝ) * ZW G W L ≤ ∑ l ∈ Icc 4 L, Rl (Fintype.card ι) D M cl l * ZW G W (L - l)

end MoulinTracked.Proof.Signs35.Names
