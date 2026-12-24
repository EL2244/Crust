import RobustTables.Proof.Passes.Foul.Plan
import RobustTables.Proof.Luck.FewRun

/-! # The books give at most `Q` attempts, and at most `β` in each step -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Blame (Count moveFee counting)
open MoulinCores (bits)
open scoped ENNReal
namespace Giving
section General
variable {Z Z' α β ε σ : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {P' : β → Prop}
theorem leaves_bind {c : Prog Z V α} {f : α → Prog Z V β} (h : Leaves P c) (k : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun r => ih r (h r)
theorem leaves_true (c : Prog Z V α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw l c ih => exact ih
  | ask x c ih => exact ih
theorem leaves_mono {P₁ : α → Prop} {c : Prog Z V α} (h : Leaves P c) (k : ∀ a, P a → P₁ a) : Leaves P₁ c := by
  induction c with
  | ret a => exact k a h
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact fun r => ih r (h r)
theorem leaves_map {c : Prog Z V α} {f : α → β} (h : Leaves P c) (k : ∀ a, P a → P' (f a)) : Leaves P' (f <$> c) := by
  rw [← bind_pure_comp]; exact leaves_bind h k
theorem leaves_serve {k : (x : Z) → σ → Prog Z' V' (V x × σ)} {c : Prog Z V α} (h : Leaves P c) (s : σ) : Leaves (fun r => P r.1) (c.serve k s) := by
  induction c generalizing s with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b) s
  | ask x c ih => exact leaves_bind (leaves_true (k x s)) fun r _ => ih r.1 (h r.1) r.2
theorem leaves_law {h : (x : Z) → σ → PMF (V x × σ)} {c : Prog Z V α} (k : Leaves P c) (s : σ) : ∀ r ∈ (lawWith h c s).support, P r.1 := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact k
  | draw l c ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (k b) s r hr
  | ask x c ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y.1 (k y.1) y.2 r hr
/-- Each result with no event meets `P`. -/
def Ends (P : α → Prop) (c : ExceptT ε (Prog Z V) α) : Prop := Leaves (fun r => ∀ a, r = .ok a → P a) c.run
theorem Ends.bind {c : ExceptT ε (Prog Z V) α} {f : α → ExceptT ε (Prog Z V) β} (h : Ends P c) (k : ∀ a, P a → Ends P' (f a)) : Ends P' (c >>= f) := by
  unfold Ends
  rw [ExceptT.run_bind]
  refine leaves_bind h fun r e => ?_
  cases r with
  | error x => exact fun _ => nofun
  | ok a => exact k a (e a rfl)
theorem Ends.any (c : ExceptT ε (Prog Z V) α) : Ends (fun _ => True) c := leaves_mono (leaves_true _) fun _ _ _ _ => trivial
theorem Ends.after {c : ExceptT ε (Prog Z V) α} {f : α → ExceptT ε (Prog Z V) β} (k : ∀ a, Ends P' (f a)) : Ends P' (c >>= f) := (Ends.any c).bind fun a _ => k a
theorem Ends.mapM (f : β → ExceptT ε (Prog Z V) α) (l : List β) : Ends (fun x => x.length = l.length) (l.mapM f) := by
  induction l with
  | nil => exact fun _ e => by cases e; rfl
  | cons b l ih => rw [List.mapM_cons]; exact .after fun _ => ih.bind fun x e => fun _ k => by cases k; simp [e]
end General

variable {p : Profile} {X : Firm p}
theorem prepare_short (A : Mat) (b : Name) (size : ℕ) : Ends (fun x => x.length ≤ (X.attempts b).length) (prepare (X := X) A b size) := by
  unfold prepare
  refine .after fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ => .after fun _ =>
    .after fun _ => .after fun _ => .after fun _ => ?_
  exact leaves_mono (Ends.mapM _ _) fun r e a k => (e a k).le.trans (List.length_filter_le ..)
/-- The count of given attempts, below the count of tries, the cap and a bound `c`. -/
def Few (Q c : ℕ) (B : Books p) : Prop := B.given.length ≤ B.tries ∧ B.tries ≤ Q ∧ B.tries ≤ c
variable {β : ℕ} {next : Books p → Turn p} (hβ : ∀ B b a, next B = .batch b a → (X.attempts b).length ≤ β)
include hβ
theorem few_turn (k : Public) (Q : ℕ) {c : ℕ} {B : Books p} (i : Few Q c B) : Leaves (Few Q (c + β)) (Luck.Whole.turn (X := X) k Q next B) := by
  have same : Few Q (c + β) B := ⟨i.1, i.2.1, i.2.2.trans (Nat.le_add_right ..)⟩
  unfold Luck.Whole.turn
  split
  · next a =>
    revert a
    have hb := hβ B
    cases e : next B with
    | batch b size =>
      have le : B.tries + (X.attempts b).length ≤ c + β := Nat.add_le_add i.2.2 (hb b size e)
      refine fun a => leaves_map (prepare_short k.1.2 b size) fun r e => ?_
      cases r with
      | error x => exact ⟨i.1.trans (Nat.le_add_right ..), a.2.2.2, le⟩
      | ok x =>
        refine ⟨?_, a.2.2.2, le⟩
        have := e x rfl; have := i.1
        show (x ++ B.given).length ≤ B.tries + _
        rw [List.length_append]; omega
    | list l plan => exact fun _ => leaves_map (leaves_true _) fun r _ => by cases r <;> exact same
    | rest => exact fun _ => same
  · exact same
theorem few_session (k : Public) (Q : ℕ) (n : ℕ) {c : ℕ} {B : Books p} (i : Few Q c B) : Leaves (Few Q (c + β * n)) (session (X := X) k Q next n B) := by
  induction n generalizing B c with
  | zero => exact i
  | succ n ih =>
    rw [Luck.Whole.session_succ, show c + β * (n + 1) = c + β + β * n by ring]
    exact leaves_bind (few_turn hβ k Q i) fun _ => ih
end Giving
open Giving

theorem givenFew : GivenFew := fun p X Q β next n hβ => by
  refine leaves_bind (leaves_true _) fun k _ => ?_
  cases k with
  | none => exact Nat.zero_le _
  | some k => exact leaves_mono (few_session hβ k Q n (c := 0) ⟨le_rfl, Nat.zero_le _, le_rfl⟩) fun _ e => e.1.trans (le_min e.2.1 (e.2.2.trans_eq (zero_add _)))

end RobustTables.Passes
