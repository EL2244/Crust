import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Majority.Link.FullBase
import MoulinUnaided.Proof.Majority.Field
open Common.Hop
noncomputable section
namespace Moulin.Proof.Real.Wide
open Classical Function Common
open Moulin.Engine.Maj.Full (Can)
open Common.Hop (raise lower)
open Common (Nothing)
variable {Z Z' β γ ι L : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

theorem fixed_of_lazy (p : Prog Z V β) (T : Tab V) (r) (h : r ∈ (lazyT ν p T).support) :
    (∀ z v, T z = some v → r.2 z = some v) ∧ ∀ g : (z : Z) → V z, (∀ z v, r.2 z = some v → g z = v) → r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b => cases (PMF.mem_support_pure_iff _ _).1 h; exact ⟨fun _ _ h => h, fun _ _ => (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw q f ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact ⟨(ih b T h).1, fun g hg => (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, (ih b T h).2 g hg⟩⟩
  | ask z f ih =>
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some f e] at h
      exact ⟨(ih v T h).1, fun g hg => by rw [fixed, hg z v ((ih v T h).1 z v e)]; exact (ih v T h).2 g hg⟩
    | none =>
      rw [lazyT_ask_none f e] at h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      have i := ih v _ h
      refine ⟨fun y w hy => i.1 y w ?_, fun g hg => by rw [fixed, hg z v (i.1 z v (update_self ..))]; exact i.2 g hg⟩
      rw [update_of_ne (fun d => by subst d; rw [e] at hy; cases hy)]; exact hy
theorem lazyT_full (g : (z : Z) → V z) (p : Prog Z V β) : lazyT ν p (fun z => some (g z)) = (fixed g p).map (·, fun z => some (g z)) := by
  induction p with
  | ret b => exact (PMF.pure_map (·, fun z => some (g z)) b).symm
  | draw q f ih => rw [lazyT_draw, fixed, PMF.map_bind]; exact congrArg _ (funext ih)
  | ask z f ih => rw [lazyT_ask_some f rfl]; exact ih _
theorem fixed_via {τ : (z : Z) → Prog Z' V' (V z)} (hτ : ∀ z, NoDraw (τ z)) (g : (z : Z') → V' z) (p : Prog Z V β) :
    fixed g (p.via τ) = fixed (fun z => Hop.eval g (τ z)) p := by
  induction p with
  | ret b => rfl
  | draw q f ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z f ih => exact (fixed_bind ..).trans (by rw [fixed_eval g (hτ z), PMF.pure_bind]; exact ih _)
theorem can_via {τ : (z : Z) → Prog Z' V' (V z)} (hτ : ∀ z, NoDraw (τ z)) {p : Prog Z V β} {a} (h : Can ν' (p.via τ) a) : Can ν p a := by
  obtain ⟨T, T', h⟩ := h
  have := (fixed_of_lazy _ T _ h).2 (fun z => (T' z).getD (ν' z).support_nonempty.some) fun z v e => by rw [show T' z = _ from e]; rfl
  rw [fixed_via hτ] at this
  exact ⟨_, _, by rw [lazyT_full]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, this, rfl⟩⟩
theorem NoDraw.bind {p : Prog Z V β} {f : β → Prog Z V γ} (h : NoDraw p) (hf : ∀ b, NoDraw (f b)) : NoDraw (p >>= f) := by
  induction p with
  | ret b => exact hf b
  | draw q g ih => exact h
  | ask z g ih => exact fun v => ih v (h v)
theorem noDraw_each {n : ℕ} {p : Fin n → Prog Z V β} (h : ∀ i, NoDraw (p i)) : NoDraw (each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact NoDraw.bind (h 0) fun _ => NoDraw.bind (ih fun i => h i.succ) fun _ => trivial
end Moulin.Proof.Real.Wide
