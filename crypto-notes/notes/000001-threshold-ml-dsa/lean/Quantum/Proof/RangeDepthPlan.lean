import Quantum.Proof.RangePlan
import Quantum.Statement.SmallRangeDepth
import Common.Prog
import Common.Oracle
/-! # The parts of the proof of SmallRangeDepthRule

These statements are tools, and no claim names them. A world is an
address map a: the answer at x is (f x, Γ (a x (f x))) for uniform f and Γ. Real states lie on a database of f and on Γ. Ideal states lie on databases of pairs whose first parts differ, and one ideal run serves all worlds. -/
noncomputable section
namespace Quantum.Deep
open Classical Common Matrix Finset
variable {n B C V Y U A O : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A]
  [Fintype O]

def len (v : n → ℂ) : ℝ := √(∑ i, ‖v i‖ ^ 2)
def rot (J : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ := NormedSpace.exp (t • J)
/-- v vanishes outside P. -/
def On (P : n → Prop) (v : n → ℂ) : Prop := ∀ i, v i ≠ 0 → P i
abbrev DB (C V : Type) := C → Option V
abbrev Real (B C Y U A : Type) := B × DB C Y × (A → U)
abbrev Ideal (B C Y U : Type) := B × DB C (Y × U)
/-- The generator |+><none| - |none><+| of one cell. -/
def turn : Option V → Option V → ℂ
  | some _, none => (√(Fintype.card V) : ℝ)⁻¹
  | none, some _ => -(√(Fintype.card V) : ℝ)⁻¹
  | _, _ => 0
def gen (T : Finset C) (D' D : DB C V) : ℂ := ∑ x ∈ T, if ∀ c, c ≠ x → D' c = D c then turn (D' x) (D x) else 0
def genR (T : B → Finset C) : Matrix (Real B C Y U A) (Real B C Y U A) ℂ :=
  fun i i' => if i.1 = i'.1 ∧ i.2.2 = i'.2.2 then gen (T i.1) i.2.1 i'.2.1 else 0
def Apart (D : DB C (Y × U)) : Prop := ∀ x x' p p', D x = some p → D x' = some p' → p.1 = p'.1 → x = x'
/-- First parts differ, and at most m cells outside T are filled. -/
def Good (T : B → Finset C) (m : ℕ) (i : Ideal B C Y U) : Prop :=
  Apart i.2 ∧ #{c | c ∉ T i.1 ∧ i.2 c ≠ none} ≤ m
def genI (T : B → Finset C) (m : ℕ) : Matrix (Ideal B C Y U) (Ideal B C Y U) ℂ :=
  fun i i' => if Good T m i ∧ Good T m i' ∧ i.1 = i'.1 then gen (T i.1) i.2 i'.2 else 0
def Thin (m : ℕ) (ω : Ideal B C Y U → ℂ) : Prop := On (Good (fun _ => ∅) m) ω
/-- Equal addresses have equal values. -/
def Addr (a : C → Y → A) : Prop := ∀ x u x' u', a x u = a x' u' → u = u'
variable (a : C → Y → A)
def lift (D : DB C Y) (Γ : A → U) : DB C (Y × U) := fun x => (D x).map fun u => (u, Γ (a x u))
def iota : Matrix (Real B C Y U A) (Ideal B C Y U) ℂ := fun i j => if j = (i.1, lift a i.2.1 i.2.2) then
  (√((Fintype.card U : ℝ) ^ #{c | i.2.1 c ≠ none} / Fintype.card U ^ Fintype.card A) : ℝ) else 0
/-- A joint state of the register and the tables. -/
abbrev Joint (B C Y U A : Type) := B → (C → Y) × (A → U) → ℂ
def emb (Ψ : Joint B C Y U A) : Real B C Y U A → ℂ := fun i => ∑ f : C → Y, if i.2.1 = some ∘ f then Ψ i.1 (f, i.2.2) else 0
def comp (Ψ : Joint B C Y U A) : Real B C Y U A → ℂ := rot (genR fun _ => univ) (-(Real.pi / 2)) *ᵥ emb Ψ
def dist (Ψ : Joint B C Y U A) (ω : Ideal B C Y U → ℂ) : ℝ := len (comp Ψ - iota a *ᵥ ω)
def answers (w : (C → Y) × (A → U)) (x : C) : Y × U := (w.1 x, w.2 (a x (w.1 x)))
def actF (κ : DB C (Y × U) → Matrix B B ℂ) (Ψ : Joint B C Y U A) : Joint B C Y U A :=
  fun b w => (κ (some ∘ answers a w) *ᵥ fun b' => Ψ b' w) b
def actR (κ : DB C (Y × U) → Matrix B B ℂ) : Matrix (Real B C Y U A) (Real B C Y U A) ℂ :=
  fun i i' => if i.2 = i'.2 then κ (lift a i.2.1 i.2.2) i.1 i'.1 else 0
def actI (κ : DB C (Y × U) → Matrix B B ℂ) : Matrix (Ideal B C Y U) (Ideal B C Y U) ℂ :=
  fun i i' => if i.2 = i'.2 then κ i.2 i.1 i'.1 else 0
/-- A measured step that reads the cells T b alone. An act has T = ∅, a classical call one cell, a layer its slots' cells. -/
structure Local (T : B → Finset C) (κ : O → DB C (Y × U) → Matrix B B ℂ) : Prop where
  keeps : ∀ o D b b', κ o D b b' ≠ 0 → T b = T b'
  reads : ∀ o D D' b b', (∀ c ∈ T b, D c = D' c) → κ o D b b' = κ o D' b b'
  norm : ∀ D v, ∑ o, len (κ o D *ᵥ v) ^ 2 ≤ len v ^ 2
def deep (q d N M : ℝ) : ℝ := 2 * Real.pi * √(3 * (q + N) / M) * (√(d * q) + N)

/-! ## Part 1: rotations, and the step -/
def RotBasic : Prop := ∀ (n : Type) [Fintype n] (J K X : Matrix n n ℂ) (t : ℝ),
  (Jᴴ = -J → ∀ v, len (rot J t *ᵥ v) = len v) ∧ rot J t * rot J (-t) = 1 ∧
  (Commute J K → rot (J + K) t = rot J t * rot K t) ∧ (Commute X J → Commute X (rot J t))
def RotNear : Prop := ∀ (n m : Type) [Fintype n] [Fintype m] (J : Matrix n n ℂ) (K : Matrix m m ℂ) (I : Matrix n m ℂ)
  (W : m → Prop) (g t : ℝ), Jᴴ = -J → Kᴴ = -K → (∀ i j, K i j ≠ 0 → W i ∧ W j) →
  (∀ ω, On W ω → len ((J * I - I * K) *ᵥ ω) ≤ g * len ω) → ∀ ω, On W ω →
  On W (rot K t *ᵥ ω) ∧ len (rot J t *ᵥ (I *ᵥ ω) - I *ᵥ (rot K t *ᵥ ω)) ≤ |t| * g * len ω
def RotStart : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (φ : B → (A → U) → ℂ), rot (genR fun _ => univ) (Real.pi / 2) *ᵥ
    (fun i : Real B C Y U A => if i.2.1 = fun _ => none then φ i.1 i.2.2 else 0) =
    emb fun b w => φ b w.2 / (√(Fintype.card (C → Y)) : ℝ)
/-- One next ideal state serves every world. -/
def Step : Prop := ∀ (B C Y U O : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype O]
  (T : B → Finset C) (κ : O → DB C (Y × U) → Matrix B B ℂ) (k m s : ℕ) (ω : Ideal B C Y U → ℂ), Local T κ →
  (∀ b, #(T b) ≤ k) → m + k ≤ s → Thin m ω → ∃ ω' : O → Ideal B C Y U → ℂ, (∀ o, Thin (m + k) (ω' o)) ∧
    ∑ o, len (ω' o) ^ 2 ≤ len ω ^ 2 ∧ ∀ (A : Type) [Fintype A] (a : C → Y → A) (Ψ : Joint B C Y U A), Addr a →
    √(∑ o, dist a (actF a (κ o) Ψ) (ω' o) ^ 2) ≤ dist a Ψ ω + Real.pi * √(k * (2 * s + k) / Fintype.card Y) * len ω
/-! ## Part 2: counts -/
def IotaNorm : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Nonempty U] [Fintype A]
  (a : C → Y → A) (ω : Ideal B C Y U → ℂ), Addr a → On (fun i => Apart i.2) ω → len (iota a *ᵥ ω) = len ω
def GenNear : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U]
  [Fintype A] (a : C → Y → A) (T : B → Finset C) (k m s : ℕ) (ω : Ideal B C Y U → ℂ), Addr a → (∀ b, #(T b) ≤ k) →
  m + k ≤ s → On (Good T m) ω →
  len ((genR T * iota a - iota a * genI T m) *ᵥ ω) ≤ √(k * (2 * s + k) / Fintype.card Y) * len ω
/-! ## Part 3: algebra, and the walk down a tree -/
def Algebra : Prop := ∀ (B C Y U A O : Type) [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype O]
  (a : C → Y → A) (T : B → Finset C) (m : ℕ) (κ : O → DB C (Y × U) → Matrix B B ℂ),
  let J : (B → Finset C) → Matrix (Real B C Y U A) (Real B C Y U A) ℂ := genR
  (J T)ᴴ = -J T ∧ (genI (Y := Y) (U := U) T m)ᴴ = -genI T m ∧ (J fun _ => univ) = J T + J (fun b => (T b)ᶜ) ∧
  Commute (J T) (J fun b => (T b)ᶜ) ∧ (∀ o, actR a (κ o) * iota a = iota a * actI (κ o)) ∧
  (∀ o Ψ, emb (actF a (κ o) Ψ) = actR a (κ o) *ᵥ emb Ψ) ∧
  (∀ Ψ : Joint B C Y U A, len (emb Ψ) = √(∑ w, ∑ b, ‖Ψ b w‖ ^ 2)) ∧
  (Local T κ → (∀ o, Commute (actR a (κ o)) (J fun b => (T b)ᶜ)) ∧
    (∀ v, ∑ o, len (actR a (κ o) *ᵥ v) ^ 2 ≤ len v ^ 2) ∧ (∀ ω, ∑ o, len (actI (κ o) *ᵥ ω) ^ 2 ≤ len ω ^ 2) ∧
    ∀ o ω, On (Good T m) ω → On (Good T m) (actI (κ o) *ᵥ ω))
/-- The chance of E in the world a. -/
def chance {α : Type} (p : Prog C (fun _ => Y × U) α) (E : α → Prop) : ℝ := Range.avg fun w : (C → Y) × (A → U) =>
  (mean (Range.table (answers a w)) p () fun y => if E y.1 then 1 else 0).toReal
/-- Two worlds are near, for a tree of the usual model on finite cells. -/
def Core : Prop := ∀ (C Y U A A' α : Type) [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A]
  [Fintype A'] (a : C → Y → A) (a' : C → Y → A') (S : Regs) (t : Tree S C (fun _ => Y × U) α) enc (q d N : ℕ) ψ (E : α → Prop),
  Addr a → Addr a' → t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N → mass ψ = 1 →
  Near (chance a (t.shadow ψ) E) (chance a' (t.shadow ψ) E) (deep q d N (Fintype.card Y)) 0
/-! ## Part 4: the game and the rule -/
def Game : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)]
  (s : X → P) (S : Regs) (t : Tree S (Probe X) (fun c => Y × Z (s c.point)) Bool) (a : Probe X → Bool) (J q d N : ℕ) ψ b,
  t.Caps (fun _ => true) (Law.Plain a · J) q d N → mass ψ = 1 →
  Near (SmallRange.chance s b (t.shadow ψ)) (SmallRange.chance s (!b) (t.shadow ψ)) (deep (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0
end Quantum.Deep
