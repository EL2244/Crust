import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Proof.RealXKeyed
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (raise val)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem inner_core {Z₀ : Type} {V₀ : Z₀ → Type} {β : Type} (l0 : α → State G → Box.X Bool) (l1 : β → State G → Box.X Bool) :
    (core l0).inner V₀ = (core l1).inner V₀ := by
  funext y s; rcases y with (x | x) | z <;> rfl
theorem comp_host {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') : (L.comp L').host = Law.nest L.host (L'.inner L.V) := rfl
theorem low_host (l0 : α → State G → Box.X Bool) :
    ((vault (G := G) false (Party G → Bytes) α).comp (core l0)).host = ((vault false (Party G → Bytes) Bool).comp (core fun b _ => pure b)).host := by
  rw [comp_host, comp_host]; exact congrArg (Law.nest _) (inner_core l0 _)
theorem low_inner {Z₀ : Type} {V₀ : Z₀ → Type} (l0 : α → State G → Box.X Bool) :
    ((vault (G := G) false (Party G → Bytes) α).comp (core l0)).inner V₀ = ((vault false (Party G → Bytes) Bool).comp (core fun b _ => pure b)).inner V₀ := by
  funext y s; rcases y with x | z
  · show right (((vault (G := G) false (Party G → Bytes) α).comp (core l0)).host x s) = right (((vault false (Party G → Bytes) Bool).comp (core fun b _ => pure b)).host x s)
    rw [low_host]; rfl
  · rfl
variable (k : Kit G) in
theorem above_host (l0 : α → State G → Box.X Bool) : (above k l0).host = (aboveKeyed k α).host := by
  unfold above aboveKeyed; rw [comp_host, comp_host, low_inner]; rfl
variable (k : Kit G) in
theorem host_eq (l0 : α → State G → Box.X Bool) : (onBytes k l0).host = (probeGame k α).host := by
  unfold onBytes probeGame; rw [comp_host, comp_host, above_host k l0]; rfl

def probeData (k : Kit G) (α : Type) (a : α) (s : (probeGame k α).σ) :
    Prog (Empty ⊕ (probeGame k α).Z) (Two Nothing (probeGame k α).V) (Bool × Bool) :=
  (fun b => (decide (Unequal s.1.1 s.2.1), b)) <$> (probeGame k α).last a s
def pass (k : Kit G) (α : Type) : Game (Party G → Bytes) (Reply (G := G)) α :=
  { probeGame k α with last := fun a s => (fun r : Bool × Bool => r.1 && !r.2) <$> probeData k α a s }

theorem near_split {s p P x c : ℝ} (h : Near P 0 x c) (hs : s ≤ p + P) (hp : 0 ≤ p) (hc : 0 ≤ c) (hx : 0 ≤ x) : Near s p x c := by
  unfold Near at *
  rw [zero_add] at h
  have a0 := Real.sqrt_nonneg c
  have a1 := Real.sqrt_nonneg (p + c)
  have a2 : √c ≤ √(p + c) := Real.sqrt_le_sqrt (by linarith)
  have a3 : (√(p + c)) ^ 2 = p + c := Real.sq_sqrt (by linarith)
  have a4 : (√c) ^ 2 = c := Real.sq_sqrt hc
  have hP : P ≤ (√c + x) ^ 2 := by
    by_cases hP0 : 0 ≤ P
    · calc P = (√P) ^ 2 := (Real.sq_sqrt hP0).symm
        _ ≤ (√c + x) ^ 2 := by gcongr
    · nlinarith [sq_nonneg (√c + x)]
  have key : p + P ≤ (√(p + c) + x) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left a2 hx]
  calc √s ≤ √((√(p + c) + x) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = √(p + c) + x := Real.sqrt_sq (by positivity)

theorem near_box {p F T x e X E c : ℝ} (h : Near F T x e) (hp : p ≤ F) (hT : T ≤ c) (hx : x ≤ X) (he : e ≤ E) :
    Near p 0 X (E + c) := by
  unfold Near at *
  calc √p ≤ √F := Real.sqrt_le_sqrt hp
    _ ≤ √(T + e) + x := h
    _ ≤ √(0 + (E + c)) + X := add_le_add (Real.sqrt_le_sqrt (by linarith)) hx
end MoulinMajority.ByteMove
