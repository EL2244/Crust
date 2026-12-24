import Ml87.Fips204.ReadsOn.Statement
import Common.OracleGames.Proof.CountLaw
-- A copy of parts of `Common.Hops.Proof.Basic` and `Common.Tools.Law` in another namespace, so that all folders of `Ml87` can import it.
/-! # Counts of calls, and the law on random oracles -/
noncomputable section
namespace ReadsOn
open Common Classical Function
variable {Q Q' Z α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}

theorem calls_pure (a : α) : Law.Calls c (pure a : Prog Q R α) n := trivial
theorem calls_sample (p : PMF α) : Law.Calls c (sample p : Prog Q R α) n := fun _ _ => trivial
theorem calls_call (x : Q) (h : (c x).toNat ≤ n) : Law.Calls c (call x : Prog Q R (R x)) n := ⟨h, fun _ => trivial⟩
theorem calls_one (x : Q) : Law.Calls c (call x : Prog Q R (R x)) 1 := calls_call x (Bool.toNat_le _)
theorem calls_add {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m) :
    Law.Calls c (p >>= f) (n + m) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right _ _) fun a _ l => Law.calls_mono (h' a) (by omega))
theorem calls_le {p : Prog Q R α} {f : α → Prog Q R β} {k : ℕ} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m)
    (l : n + m ≤ k) : Law.Calls c (p >>= f) k := Law.calls_mono (calls_add h h') l
theorem calls_each {k : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact calls_le (h 0) (fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by ring_nf; omega)
theorem calls_via {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} {k : ℕ} (h : Law.Calls c p n)
    (hr : ∀ x, Law.Calls c' (r x) (k * (c x).toNat)) : Law.Calls c' (p.via r) (k * n) := by
  induction p generalizing n with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    refine calls_le (p := r x) (hr x) (fun y => ih y (h.2 y)) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' h.1]
theorem calls_ite {p p' : Prog Q R α} {b : Prop} [Decidable b] (h : Law.Calls c p n) (h' : Law.Calls c p' n) :
    Law.Calls c (if b then p else p') n := by split_ifs <;> assumption
/-- A count with no condition on the result gives Spends, with a condition that each result meets. -/
theorem spends_of {p : Prog Q R α} {P : α → Prop} (h : Law.Calls c p n) (l : Leaves P p) :
    Law.Spends c p n fun a _ => P a := by
  induction p generalizing n with
  | ret a => exact l
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem lazy_eq_lawWith (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    lazy ν p T = (lawWith (Env.random ν).answer p T).map Prod.fst := by
  induction p generalizing T with
  | ret a => simp [lawWith, lazy, PMF.pure_map]
  | draw p k ih => simp only [lawWith, lazy, PMF.map_bind, ih]
  | ask x k ih =>
    show _ = PMF.map _ (PMF.bind (match T x with | some v => .pure (v, T) | none => (ν x).map fun v => (v, update T x (some v)))
      fun r => lawWith (Env.random ν).answer (k r.1) r.2)
    rw [lazy, PMF.map_bind]; simp only [ih]
    cases T x <;> simp [PMF.bind_map, Function.comp_def]
theorem law_random (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) : (Env.random ν).law p = lazy ν p fun _ => none := by
  rw [lazy_eq_lawWith]; exact PMF.pure_bind _ _
end ReadsOn
