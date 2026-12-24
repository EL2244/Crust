import Rime.Model.Sampler

open scoped BigOperators

namespace Rime.Lemmas.Sampler

def aliasMass (thr : List ℤ) (al : List ℕ) (k : ℕ) : ℤ :=
  ((List.range 256).map fun i =>
    (if i = k then thr.getD i 0 else 0) + (if al.getD i 0 = k then C96 - thr.getD i 0 else 0)).sum

def WeightsOK (n : List ℤ) : Prop :=
  n.length = 256 ∧ (∀ i < 256, 0 ≤ n.getD i 0) ∧ n.sum = 2 ^ 104

def AliasExact (n : List ℤ) : Prop :=
  ∃ thr al, tableOf n = some (thr, al) ∧ thr.length = 256 ∧ al.length = 256 ∧
    (∀ i < 256, 0 ≤ thr.getD i 0 ∧ thr.getD i 0 < C96 ∧ al.getD i 0 < 256) ∧
    (∀ k < 256, aliasMass thr al k = n.getD k 0) ∧
    (∀ i < 256, (0 < thr.getD i 0 → 0 < n.getD i 0) ∧
      (thr.getD i 0 < C96 → 0 < n.getD (al.getD i 0) 0))

def MagLaw (B : Blk) (n : List ℤ) : Prop :=
  ∀ k < 256, ((((Finset.range 256) ×ˢ (Finset.range (2 ^ 96))).filter fun p =>
    magOf B p.1 (p.2 / 2 ^ 60) (p.2 % 2 ^ 60) = k).card : ℤ) = n.getD k 0

def extB {M : ℕ} (f : Fin M → Bool) : ℕ → Bool := fun p => if h : p < M then f ⟨p, h⟩ else false

def val1 (B : Blk) (i : ℕ) (sgn : Bool) (u : ℕ) (lad : ℕ → Bool) : ℤ :=
  2 ^ B.m.length * (magOf B i (u / 2 ^ 60) (u % 2 ^ 60) : ℤ) * (1 - 2 * (if sgn then 1 else 0))
    + ladSum B.m lad - half B.m

def ValueEq : Prop :=
  ∀ (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ), (value X b1 b2 g).1 =
    val1 (if g < 20 then b1 else b2) (idxOf X g) (X (352 + g)) (hiOf X g * 2 ^ 60 + loOf X g)
      (ladBit X b1.m.sum g)

def ladCount (m : List ℕ) (z : ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin m.sum → Bool)).filter fun f => ladSum m (extB f) - half m = z).card

def valCount (B : Blk) (y : ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin 256 × Bool × Fin (2 ^ 96) × (Fin B.m.sum → Bool))).filter fun ω =>
    val1 B ω.1 ω.2.1 ω.2.2.1 (extB ω.2.2.2) = y).card

def ValueLaw (B : Blk) (n : List ℤ) : Prop :=
  ∀ y : ℤ, (valCount B y : ℤ) = ∑ k ∈ Finset.range 256,
    n.getD k 0 * ((ladCount B.m (y - 2 ^ B.m.length * k) : ℤ) + ladCount B.m (y + 2 ^ B.m.length * k))

def polyAddShift (p : List ℕ) (s : ℕ) : List ℕ :=
  (List.range (p.length + s)).map fun t => p.getD t 0 + (if s ≤ t then p.getD (t - s) 0 else 0)

def ladPoly (m : List ℕ) : List ℕ :=
  (List.range m.length).foldl (fun p l =>
    (List.range (m.getD l 0)).foldl (fun p _ => polyAddShift p (2 ^ l)) p) [1]

def LadClosed (m : List ℕ) : Prop :=
  ∀ z : ℤ, (ladCount m z : ℤ) =
    if 0 ≤ z + half m then ((ladPoly m).getD (z + half m).toNat 0 : ℤ) else 0

noncomputable def PV (B : Blk) (y : ℤ) : ℝ := (valCount B y : ℝ) / 2 ^ (105 + B.m.sum)

def strBits (b1 b2 : Blk) : ℕ := 2289 + 20 * b1.m.sum + 24 * b2.m.sum

def JointLe (b1 b2 : Blk) : Prop :=
  ∀ x : ℕ → ℤ,
    ((((Finset.univ : Finset (Fin (strBits b1 b2) → Bool)).filter fun ω =>
        (∀ g ∈ Finset.range 44, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card : ℝ) /
        2 ^ strBits b1 b2)
      ≤ ∏ g ∈ Finset.range 44, PV (if g < 20 then b1 else b2) (x g)

def TieBound (b1 b2 : Blk) : Prop :=
  (((Finset.univ : Finset (Fin (strBits b1 b2) → Bool)).filter fun ω =>
      4 ≤ ties (extB ω) b1 b2).card : ℝ) / 2 ^ strBits b1 b2 ≤ (Nat.choose 44 4 : ℝ) / 2 ^ 144

def strs {N : ℕ} (ω : Fin 64 → Fin N → Bool) : ℕ → ℕ → Bool :=
  fun i => if h : i < 64 then extB (ω ⟨i, h⟩) else fun _ => false

def VecLe (b1 b2 : Blk) : Prop :=
  (∀ x : List ℤ,
    ((((Finset.univ : Finset (Fin 64 → Fin (strBits b1 b2) → Bool)).filter fun ω =>
        sampleVec (strs ω) b1 b2 = (x, false)).card : ℝ) / 2 ^ (64 * strBits b1 b2))
      ≤ ∏ k ∈ Finset.range 2816, PV (if k / 256 < 5 then b1 else b2) (x.getD k 0)) ∧
  ((((Finset.univ : Finset (Fin 64 → Fin (strBits b1 b2) → Bool)).filter fun ω =>
        (sampleVec (strs ω) b1 b2).2 = true).card : ℝ) / 2 ^ (64 * strBits b1 b2))
      ≤ 64 * (Nat.choose 44 4 : ℝ) / 2 ^ 144

def BoundHolds (num den : ℕ) : Prop :=
  ∀ (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ), (if g < 20 then b1 else b2) = blk num den →
    |(value X b1 b2 g).1| ≤ bound num den

noncomputable def DV (num den : ℕ) (y : ℤ) : ℝ :=
  Real.exp (-(y : ℝ) ^ 2 / (2 * ((num : ℝ) / den))) /
    ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * ((num : ℝ) / den)))

noncomputable def Sa (a : ℝ) (P Q : ℤ → ℝ) : ENNReal :=
  ∑' y, ENNReal.ofReal (P y) ^ a / ENNReal.ofReal (Q y) ^ (a - 1)

def SampClose (num den : ℕ) (a eps delta : ℝ) : Prop :=
  Sa a (PV (blk num den)) (DV num den) ≤ ENNReal.ofReal (Real.exp ((a - 1) * eps)) ∧
    ∀ y, PV (blk num den) y ≤ (1 + delta) * DV num den y

def TheoremS16384 : Prop :=
  ∀ num den : ℕ, 0 < den → den ≤ 4 * num → num ≤ 496 * 4 ^ 12 * den →
    SampClose num den 16384 ((2 : ℝ) ^ (-92.43 : ℝ)) ((2 : ℝ) ^ (-23 : ℝ))

noncomputable def maskLaw (q b r : ℕ) : ℝ :=
  (((Finset.range (2 ^ b)).filter fun u => u % q = r).card : ℝ) / 2 ^ b

noncomputable def maskS (q b : ℕ) (a : ℝ) : ℝ :=
  ∑ r ∈ Finset.range q, maskLaw q b r ^ a * (1 / (q : ℝ)) ^ (1 - a)

end Rime.Lemmas.Sampler
