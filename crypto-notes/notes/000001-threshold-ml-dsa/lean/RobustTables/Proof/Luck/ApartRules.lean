import RobustTables.Proof.Luck.Plan

/-! # Rules for code whose orders all meet a test, and a batch in parts -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p} {α β : Type} {ok ok' : Bytes ⊕ X.Order → Prop}

theorem split : Split := fun p X A b size => by
  simp only [prepare, before, between, testing, closing, bind_assoc, pure_bind]

namespace Only
theorem pure (a : α) : Only ok (Pure.pure a : X.Office α) := trivial
theorem bind {c : X.Office α} {f : α → X.Office β} (h : Only ok c) (hf : ∀ a, Only ok (f a)) : Only ok (c >>= f) :=
  Prog.Calls.bind (a := 0) (b := 0) h hf
theorem map {c : X.Office α} {f : α → β} (h : Only ok c) : Only ok (f <$> c) := Prog.Calls.map h
theorem mono {c : X.Office α} (h : Only ok c) (i : ∀ x, ok x → ok' x) : Only ok' c :=
  Prog.Calls.of_le (fun x hx => by simp only [decide_eq_true_eq] at *; exact fun k => hx (i x k)) h
theorem sample (l : PMF α) : Only ok (Common.sample l : X.Office α) := fun _ => trivial
theorem order {x : X.Order} (h : ok (.inr x)) : Only ok (Firm.order x) := Prog.Calls.call_zero (by simpa using h) 0
theorem hashed {z : Bytes} (h : ok (.inl z)) : Only ok (Firm.hashed z : X.Office Out) := Prog.Calls.call_zero (by simpa using h) 0
theorem ite {t : Prop} [Decidable t] {c c' : X.Office α} (h : Only ok c) (h' : Only ok c') : Only ok (if t then c else c') := by split <;> assumption
theorem each {n : ℕ} {f : Fin n → X.Office α} (h : ∀ i, Only ok (f i)) : Only ok (Common.each n f) := by
  have := Prog.Calls.each (a := 0) h
  rwa [Nat.mul_zero] at this
theorem mapM {l : List β} {f : β → X.Office α} (h : ∀ x ∈ l, Only ok (f x)) : Only ok (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons x l ih =>
    rw [List.mapM_cons]
    exact bind (h x List.mem_cons_self) fun _ => bind (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ => pure _

/-! ## Code that may end with an event -/
theorem run_pure (a : α) : Only ok (Pure.pure a : X.Work α).run := trivial
theorem run_throw (e : Event p) : Only ok (throw e : X.Work α).run := trivial
theorem run_bind {c : X.Work α} {f : α → X.Work β} (h : Only ok c.run) (hf : ∀ a, Only ok (f a).run) : Only ok (c >>= f).run := by
  rw [ExceptT.run_bind]
  exact bind h fun a => by cases a; exacts [pure _, hf _]
theorem run_does {c : X.Office α} (h : Only ok c) : Only ok (does c).run := map h
theorem run_orders {x : X.Order} (h : ok (.inr x)) : Only ok (orders x).run := run_does (order h)
theorem run_ite {t : Prop} [Decidable t] {c c' : X.Work α} (h : Only ok c.run) (h' : Only ok c'.run) : Only ok (if t then c else c').run := by
  split <;> assumption
theorem run_raise (e : Event p) : Only ok (raise e : X.Work Unit).run := run_ite (run_throw _) (run_pure _)
theorem run_round {S : Finset p.Party} {r : X.Round} (h : ok (.inr (.round S r))) : Only ok (round S r).run :=
  run_bind (run_orders h) fun _ => run_bind (run_raise _) fun _ => run_pure _
theorem verdicts {S : Finset p.Party} {c} (h : ok (.inr (.account S c))) : Only ok (Firm.verdicts S c) := map (order h)
theorem run_accounts {S : Finset p.Party} {c} (h : ok (.inr (.account S c))) : Only ok (accounts S c).run :=
  run_bind (run_does (verdicts h)) fun _ => run_raise _
theorem run_settle {b K} (h : ok (.inr (.settle b K))) : Only ok (settle (X := X) b K).run :=
  run_bind (run_orders h) fun r => by cases r; exacts [run_pure _, run_throw _]
theorem run_mapM {l : List β} {f : β → X.Work α} (h : ∀ x ∈ l, Only ok (f x).run) : Only ok (l.mapM f).run := by
  induction l with
  | nil => exact run_pure _
  | cons x l ih =>
    rw [List.mapM_cons]
    exact run_bind (h x List.mem_cons_self) fun _ => run_bind (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ => run_pure _
theorem run_forM {l : List β} {f : β → X.Work Unit} (h : ∀ x ∈ l, Only ok (f x).run) : Only ok (l.forM f).run := by
  induction l with
  | nil => exact run_pure _
  | cons x l ih => exact run_bind (h x List.mem_cons_self) fun _ => ih fun y hy => h y (List.mem_cons_of_mem _ hy)
end Only

end RobustTables.Luck
