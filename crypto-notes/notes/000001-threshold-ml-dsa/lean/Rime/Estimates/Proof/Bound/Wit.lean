import Common.Hops.Proof.Eval
import Rime.Estimates.Witness.Live.Spec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
open Quantum
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Quantum
open Rime.Estimates.Live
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
abbrev one : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_one : mass (S := one) (fun _ => 1) = 1 := by
  simp only [mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def layered {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) : Quantum.Attacker I Q R α :=
  ⟨one, fun _ => 1, fun _ => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after p .ret)⟩
theorem layered_shadow {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) (i : I) : (layered x p).shadow i = .ask x fun _ => p :=
  congrArg (Prog.ask x) (funext fun _ => after_shadow p _)
end Rime.Estimates.Bound
