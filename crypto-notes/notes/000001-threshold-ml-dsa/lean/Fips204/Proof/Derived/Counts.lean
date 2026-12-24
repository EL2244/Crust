import Fips204.Proof.Derived.Programs
import Common.Tools.Calls
/-! # How often the programs read H

If a public read makes at most a marked calls and a secret read at most c, the programs make the counts below. -/
noncomputable section
namespace Fips204.Derived
open Common
variable {Q : Type} {R : Q → Type} {G : Bytes → ℕ → Fin 256} {b : Bound} {o : Q → Bool} {a c : ℕ}

theorem calls_readAll {read : Bytes → Prog Q R Long} (h : ∀ y, (read y).Calls o a) (ys : List Bytes) :
    (readAll read ys).Calls o (ys.length * a) := by
  induction ys with
  | nil => exact .pure _ _
  | cons y ys ih =>
    exact (h y).bind_le (b := ys.length * a + 0) (fun _ => ih.bind fun _ => .pure _ _) (by rw [List.length_cons]; ring_nf; rfl)

variable {pub priv : Bytes → Prog Q R Long} (hpub : ∀ y, (pub y).Calls o a) (hpriv : ∀ y, (priv y).Calls o c)
include hpub hpriv

theorem calls_keyGenP (xi : Bytes) : (keyGenP G b pub priv xi).Calls o (a + 12 * c) := by
  refine (hpriv _).bind_le (b := 11 * c + a) (fun _ => ?_) (by omega)
  refine Prog.Calls.bind ((calls_readAll hpriv _).mono (by simp [expandSPoints])) fun L => ?_
  dsimp only
  split
  · exact .pure _ _
  · exact (hpub _).bind_le (b := 0) (fun _ => .pure _ _) le_rfl

theorem calls_attemptP (A s1 s2 t0 mu rho'' kappa L) :
    (attemptP G b pub priv A s1 s2 t0 mu rho'' kappa L).Calls o (2 * a + 5 * c) := by
  refine ((calls_readAll hpriv _).mono (b := 5 * c) (by simp [maskPoints])).bind_le (b := a + (a + 0)) (fun _ => ?_) (by omega)
  exact (hpub _).bind fun _ => (hpub _).bind fun _ => .pure _ _

theorem calls_attemptsP (A s1 s2 t0 mu rho'') (n kappa : ℕ) (L) :
    (attemptsP G b pub priv A s1 s2 t0 mu rho'' n kappa L).Calls o (n * (2 * a + 5 * c)) := by
  induction n generalizing kappa L with
  | zero => exact .pure _ _
  | succ n ih =>
    refine (calls_attemptP hpub hpriv A s1 s2 t0 mu rho'' kappa L).bind_le (b := n * (2 * a + 5 * c)) (fun r => ?_)
      (by ring_nf; rfl)
    obtain ⟨_ | _ | x, L'⟩ := r
    exacts [.pure _ _, ih _ _, .pure _ _]

theorem calls_signP (sk M rnd : Bytes) :
    (signP G b pub priv sk M rnd).Calls o (a + c + b.tries * (2 * a + 5 * c)) := by
  refine (hpub _).bind_le (b := c + (b.tries * (2 * a + 5 * c) + 0)) (fun _ => (hpriv _).bind fun _ => ?_) (by omega)
  dsimp only
  split
  · exact .pure _ _
  · exact (calls_attemptsP hpub hpriv _ _ _ _ _ _ _ _ _).bind fun _ => .pure _ _

omit hpriv in
theorem calls_verifyP (pk M sig : Bytes) : (verifyP G b pub pk M sig).Calls o (4 * a) :=
  (hpub _).bind_le (b := a + (a + (a + 0))) (fun _ => (hpub _).bind fun _ => (hpub _).bind fun _ => (hpub _).bind fun _ => .pure _ _)
    (by omega)

end Fips204.Derived
