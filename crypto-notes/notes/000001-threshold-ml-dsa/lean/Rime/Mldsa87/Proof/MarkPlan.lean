import Rime.Mldsa87.Proof.MarkSpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Matrix Common Quantum
variable {E B O : Type} [Fintype E] [Fintype B] [Fintype O]

abbrev Turn := Matrix Bool Bool ℂ
def rot (α β : ℂ) : Turn := .of fun i j => if i = j then α else if i then β else -β
def tens (M : E → Turn) : Matrix (E → Bool) (E → Bool) ℂ := .of fun b b' => ∏ x, M x (b x) (b' x)
def turns (T : Finset E) (Θ : Turn) : Matrix (E → Bool) (E → Bool) ℂ := tens fun x => if x ∈ T then Θ else 1
def wt (Y : E → ℝ) (u : (E → Bool) → ℂ) : ℝ := ∑ b, (∏ x, if b x then Y x else 1) * ‖u b‖ ^ 2
def price (s : ℝ) : ℝ := 1 / s - 1
def Lifts (Θ : Turn) (y y' κ : ℝ) : Prop := ∀ u : Bool → ℂ,
  ‖(Θ *ᵥ u) false‖ ^ 2 + y' * ‖(Θ *ᵥ u) true‖ ^ 2 ≤ κ * (‖u false‖ ^ 2 + y * ‖u true‖ ^ 2)
def Mild (ε : ℝ) (Θ : Turn) : Prop := ∀ s s', 0 < s → s < s' → s' ≤ 1 → Lifts Θ (price s) (price s') (1 + ε / (s' - s))
def Cell : Prop := ∀ (α β : ℂ) (ε : ℝ), ‖α‖ ^ 2 ≤ 1 + ε → ‖β‖ ^ 2 ≤ ε → Mild ε (rot α β)
def Tens : Prop := ∀ (E : Type) [Fintype E] (M M' : E → Turn), tens M * tens M' = tens (fun x => M x * M' x) ∧
  (tens M)ᴴ = tens (fun x => (M x)ᴴ) ∧ ∀ u : (E → Bool) → ℂ, tens (fun _ => 1) *ᵥ u = u
def Weighted : Prop := ∀ (E : Type) [Fintype E] (T : Finset E) (Θ : Turn) (Y Y' : E → ℝ) (κ : ℝ) u, 0 ≤ κ →
  (∀ x, 0 ≤ Y x ∧ 0 ≤ Y' x) → (∀ x ∈ T, Lifts Θ (Y x) (Y' x) κ) → (∀ x ∉ T, Y' x ≤ Y x) →
  wt Y' (turns T Θ *ᵥ u) ≤ κ ^ #T * wt Y u

abbrev Joint (B E : Type) := B → (E → Bool) → ℂ
def lift (U : Finset E) (Θ : Turn) (Φ : Joint B E) : Joint B E := fun i => turns U Θ *ᵥ Φ i
def size (U : Finset E) (s : ℝ) (Φ : Joint B E) : ℝ := ∑ i, wt (fun x => if x ∈ U then price s else 1) (Φ i)
def act (κ : (E → Bool) → Matrix B B ℂ) (Ψ : Joint B E) : Joint B E := fun i b => (κ b *ᵥ fun i' => Ψ i' b) i
structure Local (T : B → Finset E) (κ : O → (E → Bool) → Matrix B B ℂ) : Prop where
  keeps : ∀ o b i i', κ o b i i' ≠ 0 → T i = T i'
  reads : ∀ o b b' i i', (∀ x ∈ T i, b x = b' x) → κ o b i i' = κ o b' i i'
  norm : ∀ b v, ∑ o, ∑ i, ‖(κ o b *ᵥ v) i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2
def Layer : Prop := ∀ (B E O : Type) [Fintype B] [Fintype E] [Fintype O] (T : B → Finset E)
  (κ : O → (E → Bool) → Matrix B B ℂ) (k : ℕ) (U : Finset E) (Θ Θ' : Turn) (ε s δ : ℝ) (Φ : Joint B E),
  0 ≤ ε → Mild ε Θ → Mild ε Θ' → Θ * Θ' = 1 → Local T κ → (∀ i, #(T i) ≤ k) → 0 < s → 0 < δ → s + 2 * δ ≤ 1 →
  ∃ Φ' : O → Joint B E, (∀ o, act (κ o) (lift U Θ Φ) = lift U Θ (Φ' o)) ∧
    ∑ o, size U (s + 2 * δ) (Φ' o) ≤ (1 + ε / δ) ^ (2 * k) * size U s Φ
def Quiet : Prop := ∀ (B E O : Type) [Fintype B] [Fintype E] [Fintype O] (T : B → Finset E)
  (κ : O → (E → Bool) → Matrix B B ℂ) (U : Finset E) (Θ : Turn) (s : ℝ) (Φ : Joint B E),
  Local T κ → (∀ i, Disjoint (T i) U) → 0 < s → s ≤ 1 →
  (∀ o, act (κ o) (lift U Θ Φ) = lift U Θ (act (κ o) Φ)) ∧ ∑ o, size U s (act (κ o) Φ) ≤ size U s Φ
def Read : Prop := ∀ (B E O : Type) [Fintype B] [Fintype E] [Fintype O] (x : E)
  (κ : O → (E → Bool) → Matrix B B ℂ) (U : Finset E) (Θ : Turn) (ε s : ℝ) (Φ : Joint B E),
  0 ≤ ε → Mild ε Θ → Local (fun _ => {x}) κ → x ∈ U → 0 < s → s < 1 / 2 →
  ∃ Φ' : O → Joint B E, (∀ o, act (κ o) (lift U Θ Φ) = lift (U.erase x) Θ (Φ' o)) ∧
    ∑ o, size (U.erase x) s (Φ' o) ≤ (1 + ε / (1 / 2 - s)) * size U s Φ
def Leaf : Prop := ∀ (B E : Type) [Fintype B] [Fintype E] (U : Finset E) (Θ Θ' : Turn) (s : ℝ) (Φ Φ' : Joint B E),
  Θ'ᴴ * Θ = 1 → 0 < s → s ≤ 1 / 2 →
  ‖∑ b, ∑ i, star (lift U Θ' Φ' i b) * lift U Θ Φ i b‖ ≤ √(size U s Φ') * √(size U s Φ)
def blank (ψ : B → ℂ) : Joint B E := fun i b => if b = fun _ => false then ψ i else 0
def Start : Prop := ∀ (B E : Type) [Fintype B] [Fintype E] (Θ : Turn) (ψ : B → ℂ),
  (∀ i b, lift (univ : Finset E) Θ (blank ψ) i b = (∏ x, Θ (b x) false) * ψ i) ∧
  ∀ s, size (univ : Finset E) s (blank ψ) = ∑ i, ‖ψ i‖ ^ 2

def TreeGrows : Prop := ∀ (E : Type) [Fintype E] (S : Regs) (t : _root_.Quantum.Tree S E (fun _ => Bool) Bool) (q d n : ℕ) ψ,
  t.Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) q d n → mass ψ = 1 →
  Grows (val (t.shadow ψ)) (8 * (√(d * q) + √n / 2) ^ 2)
end Rime.Lemmas.OneRound.Mark
