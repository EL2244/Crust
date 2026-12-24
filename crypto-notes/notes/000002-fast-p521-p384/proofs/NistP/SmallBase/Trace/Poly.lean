import NistP.SmallBase.Check.TraceSym
import NistP.SmallBase.Trace.Meaning
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! # Values of the unknowns -/
namespace NistP.SmallBase.Trace
variable {p : ℕ} (D : Ideal) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod p)

def Mono.eval : Mono → ZMod p
  | [] => 1
  | a :: m => ρ a.1 ^ a.2 * Mono.eval m
def Poly.eval : Poly → ZMod p
  | [] => 0
  | a :: q => a.1 * Mono.eval ρ a.2 + Poly.eval q

mutual
def DT.eval : DT → List ℕ
  | .inp h => ι h | .num n => [n] | .get i => [(ρ i).val]
  | .call f j a => (D.fn f (DT.evals a)).getD j []
  | _ => []
def DT.evals : DT → List (List ℕ)
  | .cons a r => DT.eval a :: DT.evals r
  | _ => []
end

def Atom.eval : Atom → ZMod p
  | .poly q => q.eval ρ
  | .cast d => (((d.eval D ι ρ).headD 0 : ℕ) : ZMod p)

theorem DT.evals_list (l : List DT) : (DT.list l).evals D ι ρ = l.map (·.eval D ι ρ) := by
  induction l <;> simp [DT.list, DT.evals, *]

theorem Mono.eval_mul (m n : Mono) : (m.mul n).eval ρ = m.eval ρ * n.eval ρ := by
  fun_induction Mono.mul m n <;> simp_all [Mono.eval, pow_add] <;> ring

theorem Poly.eval_add (a b : Poly) : (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  fun_induction Poly.add a b
  · simp [Poly.eval]
  · simp [Poly.eval]
  · rename_i a _ b _ h h0 ih
    have : ((a.1 : ZMod p) + b.1) = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h0
    simp only [Poly.eval, ih, ← h]
    linear_combination (-Mono.eval ρ a.2) * this
  all_goals simp_all [Poly.eval]; ring

theorem Poly.eval_sub (a b : Poly) : (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  have : ∀ b : Poly, Poly.eval ρ (b.map fun x => (-x.1, x.2)) = -b.eval ρ := by
    intro b; induction b <;> simp [Poly.eval, *]; ring
  rw [Poly.sub, Poly.eval_add, this]; ring

/-- The valuation agrees with the atoms. -/
def Agrees (A : Atoms) : Prop := ∀ i a, A.back i = some a → ρ i = a.eval D ι ρ

section
variable {ρ} {σ : ℕ → ZMod p} {k : ℕ} (h : ∀ i < k, ρ i = σ i)
include h
theorem Mono.eval_congr : ∀ m : Mono, m.all (·.1 < k) → m.eval ρ = m.eval σ
  | [], _ => rfl
  | a :: m, e => by simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at e; rw [Mono.eval, Mono.eval, h _ e.1, Mono.eval_congr m e.2]
theorem Poly.eval_congr : ∀ q : Poly, q.all (·.2.all (·.1 < k)) → q.eval ρ = q.eval σ
  | [], _ => rfl
  | a :: m, e => by
    simp only [List.all_cons, Bool.and_eq_true] at e; rw [Poly.eval, Poly.eval, Mono.eval_congr h _ e.1, Poly.eval_congr m e.2]
theorem DT.eval_congr (d : DT) : d.under k → d.eval D ι ρ = d.eval D ι σ ∧ d.evals D ι ρ = d.evals D ι σ := by
  induction d <;> simp_all [DT.under, DT.eval, DT.evals]
theorem Atom.eval_congr : ∀ a : Atom, a.under k → a.eval D ι ρ = a.eval D ι σ
  | .poly q, e => Poly.eval_congr h q e
  | .cast d, e => by rw [Atom.eval, Atom.eval, (DT.eval_congr D ι h d e).1]
end

theorem Atom.under_mono {k k' : ℕ} (h : k ≤ k') : ∀ a : Atom, a.under k → a.under k'
  | .poly q, e => by simp only [Atom.under, List.all_eq_true, decide_eq_true_eq] at e ⊢; exact fun x hx y hy => (e x hx y hy).trans_le h
  | .cast d, e => by
    simp only [Atom.under] at e ⊢
    induction d <;> simp_all [DT.under]; omega

theorem exists_agrees (A : Atoms) (h : A.ordered) : ∃ ρ : ℕ → ZMod p, Agrees D ι ρ A := by
  have lt : ∀ i a, A.back i = some a → i < A.size := fun i a e => by
    unfold Atoms.back at e; split at e
    · assumption
    · cases e
  have w : ∀ i (a : Atom), A.back i = some a → a.under i := fun i a e =>
    by simpa [e] using List.all_eq_true.1 h i (List.mem_range.2 (lt i a e))
  have : ∀ n, ∃ ρ : ℕ → ZMod p, ∀ i < n, ∀ a, A.back i = some a → ρ i = a.eval D ι ρ := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨ρ, hρ⟩ := ih
      let σ := Function.update ρ n (((A.back n).getD default).eval D ι ρ)
      have same : ∀ i < n, ρ i = σ i := fun i hi => by simp [σ, Function.update_of_ne hi.ne]
      refine ⟨σ, fun i hi a e => ?_⟩
      rw [← Atom.eval_congr D ι same a (Atom.under_mono (Nat.lt_succ_iff.1 hi) a (w i a e))]
      by_cases c : i = n
      · subst c; simp [σ, e]
      · rw [← same i (by omega)]; exact hρ i (by omega) a e
  obtain ⟨ρ, hρ⟩ := this A.size
  exact ⟨ρ, fun i a e => hρ i (lt i a e) a e⟩

/-- The two functions on data that the checker knows. -/
structure Ideal.Basic : Prop where
  set : ∀ n, D.fn "set" [[n]] = [[n]]
  table : ∀ l, D.fn "table" l = [l.flatten]

variable {D ι ρ} {A : Atoms} (H : Agrees D ι ρ A)
include H

theorem look_eval {a i} (e : A.look a = some i) : ρ i = a.eval D ι ρ := by
  exact H i a (by simpa using List.find?_some e)

omit H in
theorem Poly.eval_half : ∀ {q : Poly}, q.all (·.1 % 2 == 0) → 2 * Poly.eval ρ (q.map fun x => (x.1 / 2, x.2)) = q.eval ρ
  | [], _ => by simp [Poly.eval]
  | a :: q, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, Poly.eval, Poly.eval, mul_add, eval_half h.2, ← mul_assoc, ← Int.cast_two, ← Int.cast_mul, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h.1)]

theorem factor_eval {q x} (e : factor A.look q = some x) : x.1 * Mono.eval ρ x.2 = q.eval ρ := by
  unfold factor at e
  split at e
  · cases e; simp [Poly.eval]
  · cases e; simp [Poly.eval]
  · cases h : A.look (.poly q) <;> rw [h] at e
    · replace e : (match q.half with | some r => (A.look (.poly r)).bind fun i => some ((2 : ℤ), [(i, 1)]) | none => none) = some x := e
      unfold Poly.half at e
      split at e
      case h_2 => cases e
      rename_i r k
      split at k <;> cases k
      obtain ⟨i, h, e⟩ := Option.bind_eq_some_iff.1 e
      cases e
      simpa [Mono.eval, look_eval H h, Atom.eval] using Poly.eval_half ‹_›
    · cases e
      simp [Mono.eval, look_eval H h, Atom.eval]

theorem mul_eval {a b r} (e : Poly.mul A.look a b = some r) : r.eval ρ = a.eval ρ * b.eval ρ := by
  simp only [Poly.mul, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨x, hx, y, hy, rfl⟩ := e
  rw [← factor_eval H hx, ← factor_eval H hy]
  split
  · rename_i h0
    have : ((x.1 : ZMod p) * y.1) = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) h0
    simp only [Poly.eval]
    linear_combination (-(Mono.eval ρ x.2 * Mono.eval ρ y.2)) * this
  · simp [Poly.eval, Mono.eval_mul]; ring

theorem getOf_eval {q d} (e : getOf A.look q = some d) : d.eval D ι ρ = [(q.eval ρ).val] := by
  simp only [getOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨i, h, rfl⟩ := e
  simp [DT.eval, look_eval H h, Atom.eval]

theorem castOf_eval [NeZero p] (B : D.Basic) {d q} (e : castOf A.look A.back d = some q) :
    q.eval ρ = (((d.eval D ι ρ).headD 0 : ℕ) : ZMod p) := by
  unfold castOf at e
  split at e
  · cases e
    split <;> simp_all [Poly.eval, Mono.eval, DT.eval, DT.evals, B.set]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨a, h, e⟩ := e
    cases a with
    | poly r => cases e; simp [DT.eval, DT.evals, B.set, H _ _ h, Atom.eval]
    | cast _ => cases e
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨i, h, rfl⟩ := e
    simp [Poly.eval, Mono.eval, look_eval H h, Atom.eval]

end NistP.SmallBase.Trace
