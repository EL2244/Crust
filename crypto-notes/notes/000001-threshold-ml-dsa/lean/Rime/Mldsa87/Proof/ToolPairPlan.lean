import Rime.Mldsa87.Proof.ToolLookPlan
noncomputable section
namespace Quantum.Deep.Pairs
open Classical Common Finset Function
variable {C Y T α : Type}

def Spread [Fintype Y] (mk : C → Y → T) (γ : ℝ) : Prop :=
  ∀ c c' u', c ≠ c' → (#{y | mk c y = mk c' u'} : ℝ) ≤ γ * Fintype.card Y
def Met (mk : C → Y → T) (D : C → Option Y) : Prop := ∃ c c' u u', c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ mk c u = mk c' u'
def Sound (mk : C → Y → T) (E : α → Prop) (p : Prog C (fun _ => Y × Unit) α) : Prop :=
  ∀ (w : C → Y), ∀ r ∈ (lawWith (fun x (D : C → Option Y) => .pure ((w x, ()), update D x (some (w x)))) p fun _ => none).support,
    E r.1 → Met mk r.2
def One (mk : C → Y → T) (L : Finset C) (D : DB C Y) : Prop :=
  ∃ c c' u u', c ∉ L ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ mk c u = mk c' u'
def Both (mk : C → Y → T) (L : Finset C) (D : DB C Y) : Prop :=
  ∃ c c' u u', c ∉ L ∧ c' ∉ L ∧ c ≠ c' ∧ D c = some u ∧ D c' = some u' ∧ mk c u = mk c' u'
def weight {B U A : Type} [Fintype B] [Fintype C] [Fintype Y] [Fintype U] [Fintype A] (mk : C → Y → T) (L : Finset C) (β : ℝ)
    (ψ : Real B C Y U A → ℂ) : ℝ :=
  Looks.size (Met mk) ψ ^ 2 + 2 * Looks.size (One mk L) ψ ^ 2 + 6 * Looks.size (Both mk L) ψ ^ 2 + β * len ψ ^ 2
def Calls : Prop := ∀ (B C Y U A T : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (mk : C → Y → T) (γ β : ℝ) (L : Finset C) (x : C) (m : ℕ) (ψ : Real B C Y U A → ℂ), 0 ≤ γ → 0 ≤ β → Spread mk γ → x ∉ L →
  On (Looks.Few (fun _ => ∅) L m) ψ →
  weight mk (insert x L) β (Looks.openR x ψ) ≤ weight mk L (β + (12 * m + 4 * #L) * γ) ψ
def Enters : Prop := ∀ (B C Y U A T : Type) [Fintype B] [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Fintype A]
  (mk : C → Y → T) (γ : ℝ) (S : B → Finset C) (L : Finset C) (k m s : ℕ) (v : Real B C Y U A → ℂ), 0 ≤ γ → Spread mk γ →
  (∀ b, #(S b) ≤ k) → m + k + #L ≤ s → On (Looks.Few S L m) v → ∀ K : DB C Y → Prop, K = Met mk ∨ K = One mk L ∨ K = Both mk L →
    Looks.size K (Matrix.mulVec (genR S) (Looks.cut (fun i => ¬ K i.2.1) v)) ≤ √(2 * k * s * γ) * len v
def pair (q d N γ : ℝ) : ℝ := (14 * √((q + N) * d * q) + 4 * √(q * N) + 2 * N) ^ 2 * γ
def Core : Prop := ∀ (C Y T α : Type) [Fintype C] [Fintype Y] [Nonempty Y] (mk : C → Y → T) (γ : ℝ) (S : Regs)
  (t : Tree S C (fun _ => Y × Unit) α) enc (q d N : ℕ) ψ (E : α → Prop), 0 ≤ γ → Spread mk γ →
  t.Caps (fun _ => true) (Once (fun _ => true) enc) q d N → mass ψ = 1 → Sound mk E t.skel →
  chance (A := Unit) (fun _ _ => ()) (t.shadow ψ) E ≤ pair q d N γ
end Quantum.Deep.Pairs
