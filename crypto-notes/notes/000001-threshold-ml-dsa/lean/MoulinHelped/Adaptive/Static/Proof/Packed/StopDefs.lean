-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopDefs`.
import MoulinHelped.Adaptive.Static.Proof.FlowBase
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G) (x : Bool → Party G → Vals)

def err (b : Bool) (j : Party G) : Vals := x b j - MoulinMajority.through G.point (core t b) (x b) (G.point j)
def weighs (b : Bool) : ℕ × ℕ := ((count t b).1 - 8 + (place t b 11 - (count t b).1), (count t b).2 - 32)
def ordered (b : Bool) (u : Vals) : Vals := let n := ((count t b).1 - 8, (count t b).2 - 32)
  cat n u (cat (place t b 11 - (count t b).1, 0) (skip (n.1 + 8, 0) u) (skip n u))
def fitVec (r : Kp × Kq) (b : Bool) (u : Vals) : Vals := fitSum (weighs t b) r (ordered t b u)
theorem fitOf_eq (i : Party G) (r : Kp × Kq) (b : Bool) (o : PartyState G) : fitOf t i r b o = fitVec t r b (points t i o b) := rfl
def FitP : Prop := ∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → ∀ n < place t b 11, (err t x b j n).1 = 0
def FitQ : Prop := ∀ j ∈ dealtTo t true, j ∉ G.corrupt → ∀ n < (count t true).2 - 16, (err t x true j n).2 = 0
def rootsP : Finset Kp := {r | ∀ b, ∀ j ∈ dealtTo t b, j ∉ G.corrupt → (wide (fitVec t (r, 0) b (err t x b j))).1 = 0}
def rootsQ : Finset Kq := {r | ∀ j ∈ dealtTo t true, j ∉ G.corrupt → (wide (fitVec t (0, r) true (err t x true j))).2 = 0}
def coinQ : Kq := (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (MoulinMajority.through G.point (core t true) (x true) 0))).2
variable (γ : ℕ → Broadcast G)
def upTo : ℕ → Course
  | 0 => ⟨checked t γ, spent t γ, 0, 0, 0, 0, 0, 0⟩
  | 1 => let y := course t γ; ⟨y.l, y.l', y.r₀, y.σ, y.τ₂, 0, 0, 0⟩
  | _ => let y := course t γ; ⟨y.l, y.l', y.r₀, y.σ, y.τ₂, y.r₁, y.τ₄, 0⟩
def bad0 : Finset (Kp × Kp) := if FitP t x then Bad0 t (upTo t γ 0) (values t x) else rootsP t x ×ˢ univ
def badQ : Finset Kq := if FitQ t x then ∅ else rootsQ t x
def Bad : ℕ → Prop
  | 0 => (ch t (values t x) true 0, ch t (values t x) true 8) ∈ bad0 t x γ
  | 1 => ch t (values t x) true 16 ∈ Bad1 t (upTo t γ 1) (values t x)
  | 2 => ch t (values t x) true 24 ∈ Bad2 t (upTo t γ 2) (values t x)
  | _ => coinQ t x ∈ badQ t x
def spikeP (n : ℕ) (u : Kp) : Vals := fun e => (if top t true + n ≤ e then (narrow (u, 0) (e - (top t true + n))).1 else 0, 0)
def spikeQ (u : Kq) : Vals := fun e => (0, if 2816 * t.candidates + t.macCount.2 + 16 ≤ e then (narrow (0, u) (e - (2816 * t.candidates + t.macCount.2 + 16))).2 else 0)
def Hidden (v : ℕ) (e : Vals) : Prop :=
  (∀ n, (e n).1 ≠ 0 → top t true + (if v = 1 then 16 else if v = 2 then 24 else 0) ≤ n ∧ n < top t true + 32) ∧
  ∀ n, (e n).2 ≠ 0 → v ≠ 1 ∧ v ≠ 2 ∧ 2816 * t.candidates + t.macCount.2 + 16 ≤ n ∧ n < 2816 * t.candidates + t.macCount.2 + 32
def moved (e : Vals) : Bool → Party G → Vals := fun b j => if b then x b j + vanishing t.committee j • e else x b j
end MoulinHelped.Adaptive.Packed.Halt
