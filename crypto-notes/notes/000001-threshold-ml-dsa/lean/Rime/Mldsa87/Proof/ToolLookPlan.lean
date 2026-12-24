import Quantum.Proof.RangeDepthPlan
open Common.SmallRange
noncomputable section
namespace Quantum.Deep.Looks
open Classical Common Matrix Finset Function
variable {n B C V Y U A O : Type} [Fintype n] [Fintype B] [Fintype C] [Fintype V] [Fintype Y] [Fintype U] [Fintype A]
  [Fintype O]

def cut (P : n → Prop) (v : n → ℂ) : n → ℂ := fun i => if P i then v i else 0
def size (P : DB C Y → Prop) (v : Real B C Y U A → ℂ) : ℝ := len (cut (fun i => P i.2.1) v)
def real (L : Finset C) (Ψ : Joint B C Y U A) : Real B C Y U A → ℂ := rot (genR fun _ => Lᶜ) (-(Real.pi / 2)) *ᵥ emb Ψ
def opened (x : C) (w : DB C V → ℂ) (D : DB C V) : ℂ := if D x = none then 0 else let t : ℂ := ((√(Fintype.card V))⁻¹ : ℝ)
  w D + t * (w (update D x none) - t * ∑ y, w (update D x (some y)))
def openR (x : C) (v : Real B C Y U A → ℂ) : Real B C Y U A → ℂ := fun i => opened x (fun D => v (i.1, D, i.2.2)) i.2.1
def openI (x : C) (ω : Ideal B C Y U → ℂ) : Ideal B C Y U → ℂ :=
  cut (fun j => Apart j.2) fun j => opened x (fun E => ω (j.1, E)) j.2
def probe (x : C) (r : Y × U) (D : DB C (Y × U)) : Matrix B B ℂ := if D x = some r then 1 else 0
def One (L : Finset C) (D : DB C Y) : Prop := ∃ c c' u, c ∉ L ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u
def Both (L : Finset C) (D : DB C Y) : Prop := ∃ c c' u, c ∉ L ∧ c' ∉ L ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u
def Clash (x : C) (D : DB C Y) : Prop := ¬ One ∅ (update D x none) ∧ ∃ c u, c ≠ x ∧ D c = some u ∧ D x = some u
def Few (T : B → Finset C) (L : Finset C) (m : ℕ) (i : Real B C Y U A) : Prop := #{c | c ∉ T i.1 ∧ c ∉ L ∧ i.2.1 c ≠ none} ≤ m
def weight (a : C → Y → A) (L : Finset C) (β : ℝ) (ψ : Real B C Y U A → ℂ) (ω : Ideal B C Y U → ℂ) : ℝ :=
  len (ψ - iota a *ᵥ ω) ^ 2 + 2 * size (One L) ψ ^ 2 + 6 * size (Both L) ψ ^ 2 + β * len ψ ^ 2
def look (q d N M : ℝ) : ℝ := (37 * √((q + N) * d * q) + 7 * √(q * N) + 6 * N) / √M

def Quiet : Prop := ∀ (B C Y U A O : Type) [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] [Fintype O]
  (a : C → Y → A) (L : Finset C) (κ : O → DB C (Y × U) → Matrix B B ℂ), Local (fun _ => L) κ →
  (∀ o Ψ, real L (actF a (κ o) Ψ) = actR a (κ o) *ᵥ real L Ψ) ∧
  (∀ m o ψ, On (Few (fun _ => ∅) L m) ψ → On (Few (fun _ => ∅) L m) (actR a (κ o) *ᵥ ψ)) ∧
  (∀ m o ω, Thin m ω → Thin m (actI (κ o) *ᵥ ω)) ∧
  (∀ ψ, ∑ o, len (actR a (κ o) *ᵥ ψ) ^ 2 ≤ len ψ ^ 2) ∧ (∀ ω, ∑ o, len (actI (κ o) *ᵥ ω) ^ 2 ≤ len ω ^ 2) ∧
  ∀ β ψ ω, 0 ≤ β → ∑ o, weight a L β (actR a (κ o) *ᵥ ψ) (actI (κ o) *ᵥ ω) ≤ weight a L β ψ ω
def Turn : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (a : C → Y → A) (L : Finset C) (x : C) (r : Y × U) (Ψ : Joint B C Y U A), x ∉ L →
  real (insert x L) (actF a (probe x r) Ψ) = actR a (probe x r) *ᵥ openR x (real L Ψ)
def Shrinks : Prop := ∀ (C V : Type) [Fintype C] [Fintype V] [Nonempty V] (x : C) (w : DB C V → ℂ) (P : DB C V → Prop),
  (∀ D o, P (update D x o) ↔ P D) → ∑ D, ‖cut P (opened x w) D‖ ^ 2 ≤ ∑ D, ‖cut P w D‖ ^ 2
def Error : Prop := ∀ (B C Y U : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] (x : C)
  (m : ℕ) (ω : Ideal B C Y U → ℂ), Thin m ω → Thin (m + 1) (openI x ω) ∧ len (openI x ω) ≤ len ω ∧
  ∀ (A : Type) [Fintype A] (a : C → Y → A) (ψ : Real B C Y U A → ℂ), Addr a →
    len (openR x ψ - iota a *ᵥ openI x ω) ^ 2 ≤
      (len (ψ - iota a *ᵥ ω) + len ω / √(Fintype.card Y)) ^ 2 + size (Clash x) (openR x ψ) ^ 2
def Clashes : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (L : Finset C) (x : C) (m : ℕ) (ψ : Real B C Y U A → ℂ), x ∉ L → On (Few (fun _ => ∅) L m) ψ → let ψ' := openR x ψ
  On (Few (fun _ => ∅) (insert x L) m) ψ' ∧ len ψ' ≤ len ψ ∧
  size (Clash x) ψ' ^ 2 + 2 * size (One (insert x L)) ψ' ^ 2 + 6 * size (Both (insert x L)) ψ' ^ 2 ≤
    2 * size (One L) ψ ^ 2 + 6 * size (Both L) ψ ^ 2 + (12 * m + 4 * #L) / Fintype.card Y * len ψ ^ 2
def Enters : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (T : B → Finset C) (L : Finset C) (k m s : ℕ) (v : Real B C Y U A → ℂ), (∀ b, #(T b) ≤ k) → m + k + #L ≤ s →
  On (Few T L m) v → ∀ K : DB C Y → Prop, K = One L ∨ K = Both L →
    size K (genR T *ᵥ cut (fun i => ¬ K i.2.1) v) ≤ √(2 * k * s / Fintype.card Y) * len v
def Grows : Prop := ∀ (B C Y U A : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (T : B → Finset C) (L : Finset C) (k m s : ℕ) (v : Real B C Y U A → ℂ) (t : ℝ), (∀ b, #(T b) ≤ k) → m + k + #L ≤ s →
  On (Few T L m) v → On (Few T L m) (rot (genR T) t *ᵥ v) ∧ ∀ K : DB C Y → Prop, K = One L ∨ K = Both L →
    size K (rot (genR T) t *ᵥ v) ≤ size K v + |t| * √(2 * k * s / Fintype.card Y) * len v
def Layer : Prop := ∀ (B C Y U : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U]
  (T : B → Finset C) (L : Finset C) (κ : DB C (Y × U) → Matrix B B ℂ) (k m s : ℕ) (ω : Ideal B C Y U → ℂ),
  Local T (fun _ : Unit => κ) → (∀ b, #(T b) ≤ k) → m + k ≤ s → Thin m ω →
  ∃ ω' : Ideal B C Y U → ℂ, Thin (m + k) ω' ∧ len ω' ≤ len ω ∧
    ∀ (A : Type) [Fintype A] (a : C → Y → A) (Ψ : Joint B C Y U A) (m₀ : ℕ) (β : ℝ), Addr a → m₀ + k + #L ≤ s → 0 ≤ β →
      On (Few (fun _ => ∅) L m₀) (real L Ψ) → let ψ := real L Ψ; let ψ' := real L (actF a κ Ψ)
      On (Few (fun _ => ∅) L (m₀ + k)) ψ' ∧ len ψ' ≤ len ψ ∧ √(weight a L β ψ' ω') ≤ √(weight a L β ψ ω) +
        Real.pi * √(k * s / Fintype.card Y) * (√3 * len ω + 4 * len ψ)
def Core : Prop := ∀ (C Y U A A' α : Type) [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] [Fintype A]
  [Fintype A'] (a : C → Y → A) (a' : C → Y → A') (S : Regs) (t : Tree S C (fun _ => Y × U) α) enc (q d N : ℕ) ψ (E : α → Prop),
  Addr a → Addr a' → t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N → mass ψ = 1 →
  Near (chance a (t.shadow ψ) E) (chance a' (t.shadow ψ) E) (look q d N (Fintype.card Y)) 0
def Game : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)]
  (s : X → P) (S : Regs) (t : Tree S (Probe X) (fun c => Y × Z (s c.point)) Bool) (a : Probe X → Bool) (J q d N : ℕ) ψ b,
  t.Caps (fun _ => true) (Law.Plain a · J) q d N → mass ψ = 1 →
  Near (SmallRange.chance s b (t.shadow ψ)) (SmallRange.chance s (!b) (t.shadow ψ)) (look (2 * J * q) (2 * J * d) N (Fintype.card Y)) 0
end Quantum.Deep.Looks
