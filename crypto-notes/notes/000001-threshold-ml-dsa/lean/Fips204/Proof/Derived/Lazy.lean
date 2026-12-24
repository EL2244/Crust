import Fips204.Proof.Derived.Reads
import Fips204.Proof.Derived.Games
import Common.OracleGames.Proof.Mean
import Common.Tools.Law
/-! # The standard's game on a table drawn whole is Game 0

At each table the standard's functions and the programs of Game 0 give the same game. The mean over tables of a program at
fixed oracles is its law under oracles that are drawn as they are read. -/
noncomputable section
namespace Fips204.Derived
open Classical Common Common.Threshold.Witness MeasureTheory
open scoped ENNReal

section Schemes
variable {Q Q' α σ : Type} {A : Q → Type} {A' : Q' → Type}

/-- Two hosts that answer alike at fixed oracles give one law. -/
theorem fixed_serve_congr (g : (x : Q') → A' x) {h h' : (x : Q) → σ → Prog Q' A' (A x × σ)}
    (e : ∀ x s, fixed g (h x s) = fixed g (h' x s)) (p : Prog Q A α) (s : σ) :
    fixed g (p.serve h s) = fixed g (p.serve h' s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw d k ih => simp only [Prog.serve, fixed_draw, ih]
  | ask x k ih => simp only [Prog.serve, fixed_bind', e, ih]

/-- The program of the existential or the strong game. -/
def forgeProg (strong : Bool) (Γ : SigScheme Q A) (B : Γ.Forger (Bytes × Γ.Sig)) : Prog Q A Prop := do
  let k ← Γ.keygen; let ((m, s), log) ← (B k.1).serve (Γ.oracle k.2) []
  pure ((← Γ.verify k.1 m s) ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
theorem forge_eq (strong : Bool) (Γ : SigScheme Q A) (E : Env Q A) (B : Γ.Forger (Bytes × Γ.Sig)) :
    forge strong Γ E B = E.Pr (forgeProg strong Γ B) := by
  cases strong <;> rfl
/-- Two schemes on the same types whose algorithms agree at fixed oracles give one game. -/
theorem fixed_forgeProg (g : (x : Q) → A x) (strong : Bool) {PK SK Sig : Type} {kg kg' : Prog Q A (PK × SK)}
    {sg sg' : SK → Bytes → Prog Q A (Option Sig)} {vf vf' : PK → Bytes → Sig → Prog Q A Prop}
    (h₁ : fixed g kg = fixed g kg') (h₂ : ∀ k m, fixed g (sg k m) = fixed g (sg' k m))
    (h₃ : ∀ k m s, fixed g (vf k m s) = fixed g (vf' k m s))
    (B : PK → Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Bytes × Sig)) :
    fixed g (forgeProg strong ⟨PK, SK, Sig, kg, sg, vf⟩ B) = fixed g (forgeProg strong ⟨PK, SK, Sig, kg', sg', vf'⟩ B) := by
  have o (k : SK) (p : Prog (Q ⊕ Bytes) (Two A fun _ => Option Sig) (Bytes × Sig)) :=
    fixed_serve_congr g (h := SigScheme.oracle ⟨PK, SK, Sig, kg, sg, vf⟩ k) (h' := SigScheme.oracle ⟨PK, SK, Sig, kg', sg', vf'⟩ k)
      (fun | .inl _, _ => rfl | .inr m, _ => (fixed_map ..).trans ((congrArg _ (h₂ k m)).trans (fixed_map ..).symm)) p []
  refine (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm)
  refine congrArg₂ PMF.bind h₁ (funext fun k => (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm))
  refine congrArg₂ PMF.bind (o k.2 (B k.1)) (funext fun ⟨⟨m, s⟩, log⟩ => (fixed_bind ..).trans (Eq.trans ?_ (fixed_bind ..).symm))
  exact congrArg₂ PMF.bind (h₃ k.1 m s) rfl
end Schemes

variable (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound)

theorem fixed_standard (T : Bytes → Long) (B : RealForger) :
    fixed T (forgeProg strong (standard full G b T) B) = fixed T (forgeProg strong (scheme0 full G b) B) := by
  have c (y : Bytes) : fixed (V := fun _ => Long) T (call y) = .pure (T y) := rfl
  refine fixed_forgeProg T strong ?_ (fun sk M => ?_) (fun pk M s => ?_) B
  · simp only [fixed_bind, keyGenP_val c c, PMF.pure_bind]
  · exact congrArg (PMF.bind _) (funext fun rnd => (signP_val c c sk M (List.ofFn rnd)).symm)
  · rw [fixed_map, verifyP_val c, PMF.pure_map]; rfl

/-- The mean over tables of a program's chance is its chance under a random oracle. -/
theorem lintegral_fixed (p : Prog Bytes (fun _ => Long) Prop) :
    ∫⁻ T, fixed T p True ∂tables = env0.law p True := by
  have one (q : PMF Prop) : avg q (fun a => if a then 1 else 0) = q True := by
    rw [avg, tsum_eq_single True fun a ha => by rw [if_neg fun h => ha (eq_true h), mul_zero]]; simp
  rw [env0, Env.law_random, ← one, lazy_eq_integral]
  exact lintegral_congr fun T => (one _).symm

/-- **The standard's game is Game 0.** -/
theorem realChance_eq (B : RealForger) : realChance strong full G b B = game0 strong full G b B := by
  have e (T : Bytes → Long) : ENNReal.ofReal (if strong then (standard full G b T).suf (Env.fixed T) B
      else (standard full G b T).euf (Env.fixed T) B) = fixed T (forgeProg strong (scheme0 full G b) B) True := by
    rw [← fixed_standard, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ True), ← Env.Pr_fixed]
    exact congrArg _ (forge_eq strong (standard full G b T) (Env.fixed T) B)
  rw [realChance, lintegral_congr e, lintegral_fixed]
  exact (forge_eq strong (scheme0 full G b) env0 B).symm

end Fips204.Derived
