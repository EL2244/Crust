import Quantum.Proof.ReprogramTieLaw
import Quantum.Proof.BaseForm
import Common.Oracle
import Common.Prog
/-! # The shadow of a tree on whole tables is the run on joint states -/
noncomputable section
namespace Quantum.Reset.Tie
open Classical Common Joint Function Matrix
open scoped ENNReal
variable {C D Y α β : Type} {S : Regs} [Fintype C] [Fintype Y] [Nonempty Y]
variable {b : Bool} {φ : α → ℝ≥0∞} {c : PMF (List C × D) → ℝ≥0∞}

omit [Nonempty Y] in
/-- A routine that only asks has its value on a whole table. -/
theorem whole_bind [Zero β] (f : ReprogramMany.Player C D Y β) {J} (hf : Law.Plain isAsk f J) (g : β → ReprogramMany.Player C D Y α) (h) :
    wholeVal b φ c (f.bind g) h = wholeVal b φ c (g (value (rd h) f)) h := by
  induction f generalizing J with
  | ret a => rfl
  | draw p k ih => exact hf.elim
  | ask x k ih =>
    cases x with
    | ask x => exact ih (h x) (hf.2.2 _)
    | set p => exact absurd hf.1 (by simp [isAsk])
theorem bind_bind {Q γ : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
omit [Nonempty Y] in
theorem whole_each [Zero β] (n : ℕ) (f : Fin n → ReprogramMany.Player C D Y β) {J} (hf : ∀ i, Law.Plain isAsk (f i) J)
    (g : (Fin n → β) → ReprogramMany.Player C D Y α) (h) :
    wholeVal b φ c ((each n f).bind g) h = wholeVal b φ c (g fun i => value (rd h) (f i)) h := by
  induction n with
  | zero => exact congrArg (fun v => wholeVal b φ c (g v) h) (Subsingleton.elim _ _)
  | succ n ih =>
    have e : (each (n + 1) f).bind g =
        (f 0).bind fun a => (each n fun i => f i.succ).bind fun v => g (Fin.cons a v) := by
      show ((f 0).bind fun a => (each n fun i => f i.succ).bind fun v => .ret (Fin.cons a v)).bind g = _
      simp only [bind_bind]; rfl
    rw [e, whole_bind _ (hf 0), ih _ fun i => hf i.succ]
    congr 2; funext i; refine Fin.cases rfl (fun _ => rfl) i
omit [Nonempty Y] in
theorem whole_every (f : S.X → ReprogramMany.Player C D Y S.V) {J} (hf : ∀ x, Law.Plain isAsk (f x) J)
    (g : (S.X → S.V) → ReprogramMany.Player C D Y α) (h) :
    wholeVal b φ c (every f >>= g) h = wholeVal b φ c (g fun x => value (rd h) (f x)) h := by
  show wholeVal b φ c (((each _ fun n => f ((Fintype.equivFin S.X).symm n)).bind fun v => .ret _).bind g) h = _
  rw [bind_bind, whole_each _ _ fun _ => hf _]
  simp only [Prog.bind, Equiv.symm_apply_apply]

variable (b φ c) in
/-- The mean on the whole table h, as a quadratic form in the vector. -/
def formAt : Tr S C D Y α → (S.Basis → ℂ) → (C → Y) → ℝ≥0∞
  | .ret a, ψ, _ => φ a * .ofReal (mass ψ)
  | .draw p k, ψ, h => ∑' x, p x * formAt (k x) ψ h
  | .ask (.ask x) k, ψ, h => formAt (k (h x)) ψ h
  | .ask (.set p) k, ψ, h => c p * .ofReal (mass ψ) + ∑' z, p z *
      if b then mid fun u => formAt (k z) ψ (reset z.1.toFinset u h) else formAt (k z) ψ h
  | .act _ op k, ψ, h => ∑ o, formAt (k o) (op o *ᵥ ψ) h
  | .layer l f k, ψ, h => formAt k (shift l (fun x => value (rd h) (f x)) ψ) h

theorem formAt_zero (T : Tr S C D Y α) (h) : formAt b φ c T 0 h = 0 := by
  induction T generalizing h with
  | ret a => simp [formAt]
  | draw p k ih => simp [formAt, ih]
  | ask x k ih => cases x <;> simp [formAt, ih, mid_const]
  | act m op k ih => simp [formAt, ih]
  | layer l f k ih => rw [formAt]; exact ih h

theorem whole_shadow (T : Tr S C D Y α) {J q d N} (hT : T.Caps isAsk (Law.Plain isAsk · J) q d N) (ψ h) :
    wholeVal b φ c (T.shadow ψ) h * .ofReal (mass ψ) = formAt b φ c T ψ h := by
  induction T generalizing q d N ψ h with
  | ret a => rfl
  | draw p k ih =>
    rw [Tree.shadow, wholeVal, formAt, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ p.support
    · rw [mul_assoc, ih x (hT x hx)]
    · simp [(p.apply_eq_zero_iff x).2 hx]
  | ask x k ih =>
    cases x with
    | ask x => exact ih _ (hT.2 _) ψ h
    | set p =>
      rw [Tree.shadow, wholeVal, formAt, add_mul, ← ENNReal.tsum_mul_right]
      congr 1; refine tsum_congr fun z => ?_
      rw [mul_assoc]; congr 1
      cases b with
      | false => exact ih z (hT.2 z) ψ h
      | true =>
        simp only [if_true]
        rw [mul_comm, ← mid_mul]
        exact congrArg mid (funext fun u => by rw [mul_comm]; exact ih z (hT.2 z) ψ _)
  | act m op k ih =>
    rw [Tree.shadow, wholeVal, formAt, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mul_right_comm, born_mul_mass hT.1, mul_comm, ih o (hT.2 o)]
  | layer l f k ih =>
    rw [Tree.shadow, whole_every f hT.1, formAt, ← ih hT.2.2.2, mass_shift]

theorem mid_mass (Ψ : State C Y S) : (mid fun h => ENNReal.ofReal (mass (Ψ h))) = .ofReal (nrm Ψ) := by
  rw [mid, nrm, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _, ENNReal.ofReal_natCast]

theorem mid_formAt (T : Tr S C D Y α) (Ψ : State C Y S) : (mid fun h => formAt b φ c T (Ψ h) h) =
    run (if b then .new else .keep) φ (fun p Ψ => c p * .ofReal (nrm Ψ)) T Ψ := by
  induction T generalizing Ψ with
  | ret a => simp only [formAt, run, mid_mul, mid_mass]
  | draw p k ih => simp only [formAt, run, mid_tsum, mid_mul, ih]
  | ask x k ih =>
    cases x with
    | ask x =>
      simp only [formAt, run, ← ih, ← mid_sum]
      refine congrArg mid (funext fun h => ?_)
      rw [Finset.sum_eq_single (h x)]
      · simp [cut]
      · intro y _ hy; simp [cut, hy.symm, formAt_zero]
      · simp
    | set p =>
      simp only [formAt, run, mid_add, mid_tsum, mid_mul, mid_mass]
      congr 1; refine tsum_congr fun z => ?_; congr 1
      cases b with
      | false => exact ih z Ψ
      | true =>
        simp only [if_true] at ih ⊢
        rw [mid_swap _ fun h v => formAt true φ c (k z) (Ψ h) v]
        simp only [← ih]; rfl
  | act m op k ih => simp only [formAt, run, mid_sum, ← ih]
  | layer l f k ih => simp only [formAt, run, ← ih]; rfl

theorem lazy_shadow (T : Tr S C D Y α) {J q d N} (hT : T.Caps isAsk (Law.Plain isAsk · J) q d N) {ψ} (hψ : mass ψ = 1) :
    lazyVal b φ c (T.shadow ψ) (fun _ => none) =
      run (if b then .new else .keep) φ (fun p Ψ => c p * .ofReal (nrm Ψ)) T fun _ => ψ := by
  rw [lazy_whole, ← mid_formAt]
  refine congrArg mid (funext fun u => ?_)
  rw [← whole_shadow T hT, hψ, ENNReal.ofReal_one, mul_one]; rfl
end Quantum.Reset.Tie

namespace Quantum.Reset
theorem tied : Tied := fun C D Y α _ _ _ S T ψ E J q d N hψ hT => by
  refine ⟨fun b => ?_, ?_⟩
  · rw [hit, Tie.law_eq, Tie.lazy_shadow T hT hψ, chance]; simp only [zero_mul]
  · rw [Tie.masses_eq, Tie.lazy_shadow T hT hψ]; rfl
end Quantum.Reset
