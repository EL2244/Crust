import Shared.Gauss.Lemmas.RenyiChain
import Moulin.Model.Renyi.Chain
import Moulin.Proof.Renyi.BlockIdealA
/-! # Rejection sampling on a nearly Gaussian nonce: the model

A block has slots on disjoint sets of coordinates. The environment stands for the adversary together with all that
knows the key. From its coins and all earlier observations it picks a block, an unused slot and an action. -/
open Shared.Mldsa

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Moulin.Proof.Renyi.Ad

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Ξ : Type} [Fintype Ξ]

/-- A finite source for the nonce `x` of one block. -/
structure Src (Ξ ι : Type) [Fintype Ξ] where
  w : Ξ → ℝ
  x : Ξ → ι → ℝ
  w_nonneg : ∀ ξ, 0 ≤ w ξ
  sum_w : ∑ ξ, w ξ = 1

noncomputable def Src.Ex (S : Src Ξ ι) (f : (ι → ℝ) → ℝ) : ℝ := ∑ ξ, S.w ξ * f (S.x ξ)

noncomputable def Src.F (S : Src Ξ ι) (ρ : ℝ) (u : ι → ℝ) : ℝ :=
  S.Ex (fun x => Nd (1 - ρ ^ 2) (u - x)) / Nd 1 u

/-- The source `x = ρ D U τ`: independent coordinates `τ`, mixed by `U`, with uniform signs `D`. -/
noncomputable def srcG (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) : Src ((ι → Bool) × (ι → Ω)) ι where
  w ξ := (∏ i, L.w (ξ.2 i)) / 2 ^ Fintype.card ι
  x ξ := L.x ρ U ξ.1 ξ.2
  w_nonneg ξ := div_nonneg (prod_nonneg fun i _ => L.w_nonneg _) (by positivity)
  sum_w := by
    have h : ∑ om : ι → Ω, ∏ i, L.w (om i) = 1 := by
      rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [L.sum_w]
    rw [Fintype.sum_prod_type]
    simp only [← sum_div, h]
    simp

lemma srcG_Ex (L : Law Ω) (ρ : ℝ) (U : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) :
    (srcG L ρ U).Ex f = L.Ex ρ U f := by
  unfold Src.Ex Law.Ex avg
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun ε _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun om _ => ?_
  simp only [srcG]; ring

lemma srcG_F (L : Law Ω) {ρ : ℝ} (hρ : ρ ^ 2 < 1) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    (srcG L ρ U).F ρ = L.F ρ U := by
  funext u
  rw [Src.F, srcG_Ex, density_F L hρ hU, mul_div_cancel_left₀ _ (Nd_pos one_pos u).ne']

/-- The slots of a block: disjoint sets of coordinates that are not empty. -/
structure Layout (ι J : Type) where
  I : J → Finset ι
  disj : ∀ j j', j ≠ j' → Disjoint (I j) (I j')
  rep : J → ι
  rep_mem : ∀ j, rep j ∈ I j

/-- An action on a slot: a shift `v` inside the slot, a public probability `g`, and the probability `p x` of acceptance at
the nonce `x`. -/
structure Acts (Y : Layout ι J) (V : Type) where
  v : J → V → ι → ℝ
  supp : ∀ j a i, i ∉ Y.I j → v j a i = 0
  g : J → V → ℝ
  p : J → V → (ι → ℝ) → ℝ

variable {Y : Layout ι J}

/-- The simulator: no shift, and acceptance with the public probability. It uses no secret. -/
def Acts.sim (A : Acts Y V) : Acts Y V :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, A.g, fun j a _ => A.g j a⟩

/-- What one attempt shows: the bit of acceptance, and the response if it is accepted. -/
abbrev Obs (ι : Type) := Bool × (ι → ℝ)

/-- One attempt: accept with probability `p x`, and then show `x + v` plus fresh Gaussian noise on the slot. -/
noncomputable def stepM (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (x : ι → ℝ) : Measure (Obs ι) :=
  ENNReal.ofReal (A.p j a x) •
      (γ ι).map (fun z => (true, mask (Y.I j) (x + A.v j a + √(1 - ρ ^ 2) • z))) +
    ENNReal.ofReal (1 - A.p j a x) • Measure.dirac (false, 0)

/-- A move of the environment: idle, or a block, a slot and an action. -/
def Move (β J V : Type) := Option (β × J × V)

instance {β : Type} : MeasurableSpace (Move β J V) := ⊤
instance {β : Type} : MeasurableSingletonClass (Move β J V) := ⟨fun _ => trivial⟩
instance {β : Type} [Countable β] [Countable V] : Countable (Move β J V) :=
  inferInstanceAs (Countable (Option (β × J × V)))

variable {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]

/-- Histories: the environment's coins and the observations so far. -/
abbrev Hs (A₀ ι : Type) (t : ℕ) := Renyi.Hist A₀ (fun _ => Obs ι) t

/-- The pairs of block and slot that were used before the time `t`. -/
def used (ch : ∀ t, Hs A₀ ι t → Move β J V) : ∀ t, Hs A₀ ι t → Finset (β × J)
  | 0, _ => ∅
  | t + 1, h => match (ch t h.1 : Option (β × J × V)) with
    | none => used ch t h.1
    | some m => insert (m.1, m.2.1) (used ch t h.1)

/-- Each slot of each block is used at most once. -/
def Legal (ch : ∀ t, Hs A₀ ι t → Move β J V) : Prop :=
  ∀ t h B j a, ch t h = (some (B, j, a) : Option (β × J × V)) → (B, j) ∉ used ch t h

/-- The answer to a move when the blocks hold the nonces `x`. -/
noncomputable def respond (ρ : ℝ) (A : Acts Y V) (x : β → ι → ℝ) (m : Move β J V) :
    Measure (Obs ι) :=
  match (m : Option (β × J × V)) with
  | none => Measure.dirac (false, 0)
  | some m => stepM ρ A m.2.1 m.2.2 (x m.1)

/-- The view after `T` moves, where each block has a fresh nonce of its own. -/
noncomputable def proc [Countable V] (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V)
    (μ : Measure A₀) (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    Measure (Hs A₀ ι T) :=
  ∑ ξ : β → Ξ, ENNReal.ofReal (∏ B, S.w (ξ B)) •
    Renyi.law μ (fun t => stepK (respond ρ A fun B => S.x (ξ B)) (ch t) (hch t)) T

/-- The log ratio of an action at the nonce `x`. -/
noncomputable def Acts.S (A : Acts Y V) (ρ : ℝ) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  Sst (ρ ^ 2) (A.v j a) x

/-- The premise on the test: shifts are short, the public probabilities are bounded, and the probability of acceptance
follows `g exp(S)` inside the window. Nothing is asked where `|S|` passes `cap`. -/
structure Gate (ρ bb Smax cap gb cb ρ0 : ℝ) (A : Acts Y V) : Prop where
  v_le : ∀ j a, sq (A.v j a) ≤ bb ^ 2 * ρ ^ 2
  g_pos : ∀ j a, 0 < A.g j a
  g_le : ∀ j a, A.g j a ≤ gb
  c_le : ∀ j a, A.g j a * Real.exp Smax ≤ cb
  nonneg : ∀ j a x, 0 ≤ A.p j a x
  le_one : ∀ j a x, A.p j a x ≤ 1
  window : ∀ j a x, |A.S ρ j a x| ≤ cap → A.S ρ j a x ≤ Smax →
    |A.p j a x - A.g j a * Real.exp (A.S ρ j a x)| ≤ ρ0 * (A.g j a * Real.exp (A.S ρ j a x))
  above_le : ∀ j a x, |A.S ρ j a x| ≤ cap → Smax < A.S ρ j a x →
    A.p j a x ≤ A.g j a * Real.exp (A.S ρ j a x) * (1 + ρ0)
  above_ge : ∀ j a x, |A.S ρ j a x| ≤ cap → Smax < A.S ρ j a x →
    A.g j a * Real.exp (A.S ρ j a x) - gb * (Real.exp (A.S ρ j a x) - Real.exp Smax) -
      ρ0 * (A.g j a * Real.exp Smax) ≤ A.p j a x

abbrev Dst (J V : Type) := J → Option (V × Bool)
abbrev St (ι J V : Type) := Dst J V × (ι → ℝ)

def init (ι J V : Type) : St ι J V := (fun _ => none, fun _ => 0)

def accU (Y : Layout ι J) (s : St ι J V) (j : J) (a : V) (z : ι → ℝ) : St ι J V :=
  (Function.update s.1 j (some (a, true)), merge (Y.I j) s.2 z)
def rejU (s : St ι J V) (j : J) (a : V) : St ι J V := (Function.update s.1 j (some (a, false)), s.2)

def nfree (d : Dst J V) : ℕ := (univ.filter fun j => (d j).isNone).card
def nused (d : Dst J V) : ℕ := (univ.filter fun j => (d j).isSome).card

noncomputable def Estep (A : Acts Y V) (f : St ι J V → ℝ) (s : St ι J V) (j : J) (a : V) : ℝ :=
  A.g j a * ∫ z, f (accU Y s j a z) ∂(γ ι) + (1 - A.g j a) * f (rejU s j a)

structure SupG (A : Acts Y V) (σ : ℝ) (f : St ι J V → ℝ) : Prop where
  meas : ∀ d, Measurable fun y => f (d, y)
  int : ∀ s j a, s.1 j = none → Integrable (fun z => f (accU Y s j a z)) (γ ι)
  le : ∀ s j a, s.1 j = none → Estep A f s j a ≤ σ * f s

abbrev Sup (A : Acts Y V) (f : St ι J V → ℝ) : Prop := SupG A 1 f

def Pot (A : Acts Y V) (f : St ι J V → ℝ) (c : ℝ) : Prop :=
  ∃ Λ, Sup A Λ ∧ (∀ s, 0 ≤ Λ s) ∧ (∀ s, f s ≤ Λ s) ∧ Λ (init ι J V) ≤ c

noncomputable def n1 (φ t : ℝ) : ℝ := (√(2 * Real.pi * φ))⁻¹ * Real.exp (-t ^ 2 / (2 * φ))

noncomputable def nI (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (y x : ι → ℝ) : ℝ :=
  ∏ i ∈ Y.I j, n1 (1 - ρ ^ 2) (y i - A.v j a i - x i) / n1 1 (y i)

noncomputable def lik (ρ : ℝ) (A : Acts Y V) (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V)
    (x : ι → ℝ) : ℝ :=
  ∏ j, match s.1 j with
    | none => 1
    | some (a, true) => al j a x / A.g j a * nI ρ A j a s.2 x
    | some (a, false) => be j a x / (1 - A.g j a)

noncomputable def Dens (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V)
    (al be : J → V → (ι → ℝ) → ℝ) (s : St ι J V) : ℝ := S.Ex (lik ρ A al be s)

noncomputable def Rp (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V) : St ι J V → ℝ :=
  Dens S ρ A A.p fun j a x => 1 - A.p j a x

def BlockPot (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V) (a : ℕ) (s0 σ eps : ℝ) : Prop :=
  ∃ R' Ψ : St ι J V → ℝ, (∀ d, Measurable fun y => R' (d, y)) ∧ (∀ s, 0 ≤ R' s) ∧
    (∀ s, R' s ≤ Rp S ρ A s) ∧ (∀ s, R' s ^ a / Rp S ρ A.sim s ^ (a - 1) ≤ Ψ s) ∧
    SupG A σ Ψ ∧ Ψ (init ι J V) ≤ s0 ∧ Pot A (fun s => Rp S ρ A s - R' s) eps

def Tame (G : (ι → ℝ) → ℝ) : Prop :=
  Measurable G ∧ ∃ C K : ℝ, ∀ y, |G y| ≤ C * Real.exp (K * ∑ i, |y i|)

def isAcc : Option (V × Bool) → Bool
  | some (_, true) => true
  | _ => false
def isRej : Option (V × Bool) → Bool
  | some (_, false) => true
  | _ => false

def AccC (Y : Layout ι J) (d : Dst J V) : Finset ι := (univ.filter fun j => isAcc (d j)).biUnion Y.I
def RejC (Y : Layout ι J) (d : Dst J V) : Finset ι := (univ.filter fun j => isRej (d j)).biUnion Y.I
def Unt (Y : Layout ι J) (d : Dst J V) : Finset ι := (AccC Y d ∪ RejC Y d)ᶜ

noncomputable def Acts.vt (A : Acts Y V) (ρ : ℝ) (j : J) (a : V) : ι → ℝ := (ρ ^ 2)⁻¹ • A.v j a

noncomputable def psi1 (Smax : ℝ) (u y : ι → ℝ) : ℝ := max (wl u y - Real.exp Smax) 0

noncomputable def ut1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) (y : ι → ℝ) : ℝ :=
  1 - A.g j a * wl (A.vt ρ j a) y + gb * psi1 Smax (A.vt ρ j a) y

noncomputable def W1 (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) (y : ι → ℝ) : ℝ :=
  ut1 ρ Smax gb A j a y / (1 - A.g j a)

noncomputable def uD (ρ : ℝ) (A : Acts Y V) (d : Dst J V) : ι → ℝ :=
  ∑ j, match d j with
    | some (a, true) => A.vt ρ j a
    | _ => 0

noncomputable def WD (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (y : ι → ℝ) : ℝ :=
  ∏ j, match d j with
    | some (a, false) => W1 ρ Smax gb A j a y
    | _ => 1

noncomputable def TP (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) (G : (ι → ℝ) → ℝ) :
    (ι → ℝ) → ℝ := mg (RejC Y d) fun z => WD ρ Smax gb A d z * G (z - uD ρ A d)
noncomputable def TQ (Y : Layout ι J) (d : Dst J V) (G : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  mg (RejC Y d) G

noncomputable def PP (ρ Smax gb : ℝ) (A : Acts Y V) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (TP ρ Smax gb A s.1 G) s.2
noncomputable def QQ (Y : Layout ι J) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (TQ Y s.1 G) s.2
noncomputable def NP (ρ Smax gb : ℝ) (A : Acts Y V) (q : ℕ) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (fun z => TP ρ Smax gb A s.1 G z ^ (2 * q)) s.2
noncomputable def NQ (Y : Layout ι J) (q : ℕ) (G : (ι → ℝ) → ℝ) (s : St ι J V) : ℝ :=
  mg (Unt Y s.1) (fun z => TQ Y s.1 G z ^ (2 * q)) s.2

noncomputable def ell (ρ : ℝ) (A : Acts Y V) (s : St ι J V) : ℝ :=
  Real.exp (s.2 ⬝ᵥ uD ρ A s.1 - sq (uD ρ A s.1) / 2)

noncomputable def EWd (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) : ℝ :=
  ∫ z, WD ρ Smax gb A d z ∂(γ ι)

noncomputable def sm (ρ : ℝ) (Φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ z, Φ (x + √(1 - ρ ^ 2) • z) ∂(γ ι)

noncomputable def aI (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (x : ι → ℝ) : ℝ :=
  A.g j a * Real.exp (A.S ρ j a x)
noncomputable def bI (ρ Smax gb : ℝ) (A : Acts Y V) (j : J) (a : V) : (ι → ℝ) → ℝ :=
  sm ρ (ut1 ρ Smax gb A j a)

structure Test (Y : Layout ι J) (j : J) (Φ : (ι → ℝ) → ℝ) (m1 m2 : ℝ) : Prop where
  tame : Tame Φ
  nonneg : ∀ y, 0 ≤ Φ y
  dep : Dep (Y.I j) Φ
  mean : ∫ y, Φ y ∂(γ ι) ≤ m1
  m2_nonneg : 0 ≤ m2
  l2 : ∫ y, Φ y ^ 2 ∂(γ ι) ≤ m2 ^ 2

end Moulin.Proof.Renyi.Ad
