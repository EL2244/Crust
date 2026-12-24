import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Gauss.Live.Base
open Quantum
noncomputable section
namespace Shared.Gauss.Top
open Classical Finset Common Shared.Gauss.Live Quantum
set_option maxRecDepth 100000

section
variable {Q α β : Type} {R : Q → Type} {S : Regs}
theorem after_shadow (p : Prog Q R α) (ψ : S.Basis → ℂ) : (after p .ret : Quantum.Tree S Q R α).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem map_map (f : α → β) {γ : Type} (g : β → γ) (p : Prog Q R α) : g <$> f <$> p = (fun a => g (f a)) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem script_calls (o : Q → Bool) (a : α) (l : Play R) : Law.Calls o ((fun _ => a) <$> script l) l.length := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    refine ⟨(Bool.toNat_le _).trans (Nat.le_add_left _ _), fun r => ?_⟩
    show Law.Calls o ((fun _ => a) <$> (⟨c.1, r⟩ :: ·) <$> script l) _
    rw [map_map]; exact Law.calls_mono ih (by have := Bool.toNat_le (o c.1); simp only [List.length_cons]; omega)
theorem after_caps (o : Q → Bool) (ok) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : (after p .ret : Quantum.Tree S Q R α).Caps o ok 0 0 n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
theorem wins_by {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l} (a : α)
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s)
    (h₁ : true ∈ (fixed (onGame g) (Γ.last a s)).support) : 0 < Γ.chance fun _ => (fun _ => a) <$> script l := by
  have key : ∀ (p : Prog Q R (Play R)) s, ((fun _ => a) <$> p).serve Γ.host s = (fun r => (a, r.2)) <$> p.serve Γ.host s := by
    intro p s
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      show (Γ.host x s >>= fun r => ((fun _ => a) <$> k r.1).serve Γ.host r.2) = _ <$> (Γ.host x s >>= fun r => (k r.1).serve Γ.host r.2)
      simp only [ih]
      generalize Γ.host x s = q
      induction q with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine mem_aside Γ.ν g hg _ _ (mem_bind h₀ (mem_bind (a := (a, s)) ?_ h₁))
  rw [key]; exact Gauss.Live.mem_map (fun r : Play R × Γ.σ => (a, r.2)) h.mem
abbrev one : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_one : mass (S := one) (fun _ => 1) = 1 := by
  simp only [mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def layered {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) : Quantum.Attacker I Q R α :=
  ⟨one, fun _ => 1, fun _ => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after p .ret)⟩
theorem layered_shadow {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) (i : I) : (layered x p).shadow i = .ask x fun _ => p :=
  congrArg (Prog.ask x) (funext fun _ => after_shadow p _)
end Shared.Gauss.Top
