import Graupel.Statement.Smudging
import Shared.Games.Gadget.SmGadgetGraupel
open Common.Hop
noncomputable section
namespace Graupel.Proof.Flood
open Classical Finset Common Real
open Common.Hop (moment val)
open Shared.FlRgSmGraupel.Gadget.Fresh (rmul)
open scoped ENNReal
variable {β E : Type}

def Div (a : ℝ) (P Q : PMF β) (x : ℝ) : Prop := moment a P Q 1 ≤ .ofReal (exp ((a - 1) * x))
def Within (th : ℝ) (P Q : PMF β) : Prop := ∀ b, .ofReal (1 - th) * Q b ≤ P b ∧ P b ≤ .ofReal (1 + th) * Q b
def ratio (a th : ℝ) : ℝ := a * th ^ 2 / 2 * (1 + th) ^ a
def Chain : Prop := ∀ (Q α σ : Type) (R : Q → Type) (h h' : (x : Q) → σ → PMF (R x × σ)) (a L : ℝ)
  (cost : Q → σ → ℝ) (F : σ → ℝ) (Inv : σ → Prop) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (s₀ : σ), 1 < a →
  (∀ x s, Inv s → Div a (h x s) (h' x s) (cost x s)) →
  (∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2 ∧ F s + cost x s ≤ F r.2) →
  (∀ s, Inv s → F s - F s₀ ≤ L) → (∀ b s, fin b s ≤ 1) → Inv s₀ →
  Hop.val h fin p s₀ ≤ (.ofReal (exp L) * Hop.val h' fin p s₀) ^ (1 - 1 / a)

def eps (s : ℝ) : ℝ := 2 * exp (-2 * π ^ 2 * s ^ 2)
def edge (a s : ℝ) : ℝ := 2 * eps s * (1 + 2 * eps s) * a / (a - 1)
def total {η : ℕ} (L : Fin η → PMF ℤ) : PMF ℤ := (each η L).map fun y => ∑ j, y j
def join (s : ℝ) : ℝ := 1.01 * eps (s / √2)
def split (N : ℕ) (rest V : ℝ) : PMF ℤ := (gauss (1.5 * N) 0).bind fun j => wireDraw rest (V + j / N / 769)

abbrev Lane (S : Type) := Fin 4 → Fin 256 → S
def Lane.real (v : Lane ℤ) : Lane ℝ := fun c i => v c i
def Lane.sq (v : Lane ℝ) : ℝ := ∑ c, ∑ i, v c i ^ 2
def Lane.dot (a v : Lane ℝ) : Fin 256 → ℝ := ∑ c, rmul (a c) (v c)
def noise (a D : Fin 5 → Lane ℤ) (El Eb : ℝ) (n : Fin 5 → Lane ℝ) (i : Fin 256) : ℝ :=
  (∑ k : Fin 4, 769 ^ k.val * (a k.castSucc).real.dot (El • (D k.castSucc).real + n k.castSucc) i) +
    (a 4).real.dot (Eb • (D 4).real + n 4) i
def added : ℝ := 523.3 * 2 ^ (-127.3 : ℝ) / 16

def fold : ℝ := 2 ^ (-58.9 : ℝ) + 2 ^ (-63 : ℝ) + 2 ^ (-121.9 : ℝ)
def three (a κ s x : ℝ) (η : ℕ) : ℝ := η * κ + ratio a (join s) + (a * x ^ 2 / (2 * s ^ 2) + edge a s)
def Value (s₀ : ℝ) (last : ℝ → ℕ → ℝ → PMF ℤ) (more : ℝ → ℝ) : Prop :=
  ∀ (E : Type) (U : PMF E) (φ : E → ℝ) (η : ℕ) (L : Fin η → PMF (E × ℤ)) (c : Fin η → ℝ) (a κ s C x : ℝ),
  4 ≤ a → s₀ ≤ s → 1 ≤ η → η ≤ 128 → ∑ j, c j = C + x →
  (∀ j, Div (4 * a) (L j) (coined U fun e => gauss s (c j + φ e)) κ) →
  Div a (shownSum L) (coined (each η fun _ => U) fun e => last s η (C + ∑ j, φ (e j)))
    ((1 + 1 / a) * (three (4 * a) κ s x η + more (4 * a)))
def Plain : Prop := Value 2 (fun s η X => gauss (s * √η) X) fun _ => 0
def Place : Prop := ∀ (N : ℕ) [NeZero N], 2 ^ 10 ≤ N →
  Value 4.25 (fun s η X => wrappedDraw N (restDeviation s η) (X / 2 ^ 11)) fun a => ratio a fold
end Graupel.Proof.Flood
