import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Proof.Whole.Channels.KeyBridge
import MoulinUnaided.Whole.Digest.Layer
open Common.Hop MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Proof.Called.Net
open Classical Function Shared.Games Common Shared.Gauss.Tool
open Moulin.Engine
open _root_.Common (Game)
variable {Z Z' β I Q α : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

structure Exact (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (rd : (z : Z) → Prog Z' V' (V z)) (ψ : Tab V' → Tab V)
    (χ : Tab V' → Tab V → Tab V') : Prop where
  back : ∀ F, χ F (ψ F) = F
  cell : ∀ z F, (∃ v, rd z = .ret v ∧ ψ F z = some v) ∨ ∃ (y : Z') (m : V' y → V z), rd z = .ask y (fun v => .ret (m v)) ∧
    ψ F z = (F y).map m ∧ (ν' y).map m = ν z ∧
    ∀ F' v, F' y = some v → (∀ y' ≠ y, F' y' = F y') → ψ F' z = some (m v) ∧ (∀ z' ≠ z, ψ F' z' = ψ F z') ∧ χ F' = χ F
theorem Exact.law {ν ν' rd ψ χ} (h : Exact (V := V) (V' := V') ν ν' rd ψ χ) (p : Prog Z V β) (F) :
    lazyT ν' (p.via rd) F = (lazyT ν p (ψ F)).map fun r => (r.1, χ F r.2) := by
  induction p generalizing F with
  | ret a => rw [lazyT_ret, PMF.pure_map, h.back]; rfl
  | draw q k ih => exact (congrArg (PMF.bind q) (funext fun b => ih b F)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    show lazyT ν' ((rd z).bind fun v => (k v).via rd) F = _
    obtain ⟨v, e, e'⟩ | ⟨y, m, e, e', l, u⟩ := h.cell z F <;> rw [e]
    · rw [lazyT_ask_some k e']; exact ih v F
    show lazyT ν' (.ask y fun v => (k (m v)).via rd) F = _
    cases c : F y with
    | some v => rw [lazyT_ask_some _ c, lazyT_ask_some k (e'.trans (congrArg _ c))]; exact ih _ F
    | none =>
      rw [lazyT_ask_none _ c, lazyT_ask_none k (e'.trans (congrArg _ c)), ← l, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun v => (ih _ _).trans ?_)
      obtain ⟨a, b, c⟩ := u (update F y (some v)) v (update_self ..) fun _ h => update_of_ne h ..
      rw [c, (update_eq_iff.2 ⟨a.symm, fun z' h => (b z' h).symm⟩ : update (ψ F) z (some (m v)) = _).symm]; rfl
theorem quiet {ν : (z : Z) → PMF (V z)} {p : Prog Z V β} (h : Law.Calls (fun _ => true) p 0) {T r} (hr : r ∈ (lazyT ν p T).support)
    (T') : (r.1, T') ∈ (lazyT ν p T').support := by
  induction p with
  | ret a => cases (PMF.mem_support_pure_iff _ _).1 hr; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q k ih =>
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, ih b (h b hb) hr⟩
  | ask z k ih => exact absurd h.1 (Nat.not_succ_le_zero 0)

abbrev reread (Λ : Game I R α) (ν' : (z : Z') → PMF (V' z)) (rd : (z : Λ.Z) → Prog Z' V' (Λ.V z)) : Game I R α :=
  ⟨Λ.σ, Z', V', ν', fun _ => lower ((raise (Λ.first ())).via rd), fun x s => lower ((raise (Λ.host x s)).via rd),
    fun a s => lower ((raise (Λ.last a s)).via rd)⟩
variable {Λ : Game I R α} {ν' : (z : Z') → PMF (V' z)} {rd : (z : Λ.Z) → Prog Z' V' (Λ.V z)} {ψ χ} (h : Exact Λ.ν ν' rd ψ χ)
include h
theorem run_reread (p : Coin.Prog Q R β) (s : Λ.σ) (F) : run (reread Λ ν' rd) p (s, F) =
    (run Λ p (s, ψ F)).map fun r => (r.1, r.2.1, χ F r.2.2) := by
  have e : raise ((ofCoins p).serve (reread Λ ν' rd).host s) = (raise ((ofCoins p).serve Λ.host s)).via rd := by
    rw [raise_serve, raise_serve, Hop.via_serve]
    exact congrArg (Prog.serve · _ _) (funext₂ fun _ _ => raise_lower _)
  unfold run
  rw [law_below, law_below, e]
  refine (congrArg _ (h.law ..)).trans ?_
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem law_reread (x) (s : Λ.σ) (F) : (reread Λ ν' rd).law x (s, F) = (Λ.law x (s, ψ F)).map fun r => (r.1, r.2.1, χ F r.2.2) := by
  refine (congrArg (fun p => (lazyT ν' p F).map _) (raise_lower _)).trans ((congrArg _ (h.law ..)).trans ?_)
  rw [Game.law, PMF.map_comp, PMF.map_comp]; rfl
end Moulin.Proof.Called.Net
