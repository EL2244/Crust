import KeyMoves.Proof.Base

/-! # Written courses

A script names acts one after the other, and it may look at the state to form the next message. On one table it gives a list of acts, and the environment
that makes these acts reaches the same state. -/
namespace KeyMoves.Witness
open Finset Function Common
variable {T : Sorts} {σ α β : Type}

inductive Script (T : Sorts) (α : Type) : Type
  | ret (a : α) | stop | peek (k : State T → Script T α) | act (x : Act T) (k : Option (List (Val T)) → Script T α)
namespace Script
def bind : Script T α → (α → Script T β) → Script T β
  | ret a, f => f a
  | stop, _ => stop
  | peek k, f => peek fun s => (k s).bind f
  | act x k, f => act x fun r => (k r).bind f
instance : Monad (Script T) := { pure := ret, bind := bind }
/-- The result and the last state, with the acts that were made. -/
def run (h : Act T → σ → Tab T (Reply T × σ)) (view : σ → State T) (t : Pos T → Val T) : Script T α → σ → Option (α × σ × List (Act T))
  | ret a, s => some (a, s, [])
  | stop, _ => none
  | peek k, s => run h view t (k (view s)) s
  | act x k, s => (tabVal t (h x s)).bind fun r => (run h view t (k (r.1.map (·.1))) r.2).map fun z => (z.1, z.2.1, x :: z.2.2)
end Script
/-- The state so far. -/
def look : Script T (State T) := .peek .ret
/-- The count of a place so far, as a numeral. -/
def countOf (p : Place) : Script T ℕ := .peek fun st => Nat.casesOn (Nat.add (st.place p).count 1) .stop .ret
/-- An act that must pass, with the values that it shows. -/
def pass (x : Act T) : Script T (List (Val T)) := .act x fun | some o => .ret o | none => .stop
/-- An act that must be refused. -/
def refuse (x : Act T) : Script T Unit := .act x fun | some _ => .stop | none => .ret ()
def each {X : Type} (l : List X) (x : X → Act T) : Script T Unit := l.forM fun a => do let _ ← pass (x a)
def need : Option α → Script T α | some a => .ret a | none => .stop

/-- The environment that makes these acts and then goes on. -/
def making (xs : List (Act T)) (A : Environment T α) : Environment T α := xs.foldr (fun x A => .ask x fun _ => A) A
theorem making_run {h : Act T → σ → Tab T (Reply T × σ)} {view t} {c : Script T β} {s r} (e : c.run h view t s = some r) (A : Environment T α) :
    tabVal t ((making r.2.2 A).serve h s) = tabVal t (A.serve h r.2.1) := by
  induction c generalizing s r with
  | ret a => cases e; rfl
  | stop => cases e
  | peek k ih => exact ih _ e
  | act x k ih =>
    obtain ⟨y, e₁, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, e₂, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (tabVal_bind ..).trans (by rw [e₁]; exact ih _ e₂)

/-- A world whose honest places take the steps `f`. -/
def world (f : (ℕ → T.V) → Act T → State T → Step T) := keyed fun k => host State.logs (f k)
/-- The property holds in each state that this world can reach. At the steps of the model this is `Always`. -/
def AlwaysIn (f : (ℕ → T.V) → Act T → State T → Step T) (P : (ℕ → T.V) → State T → Prop) : Prop :=
  ∀ A : Environment T Unit, Leaves (fun r => P r.2.2 r.2.1) (A.serve (world f) ({}, 0))
theorem alwaysIn_step (D : Design T) (C : Picks T) (P) : AlwaysIn (step D C) P = Always D C P := rfl
/-- The steps of honest places, for each design. -/
abbrev Steps := (T : Sorts) → Design T → Picks T → (ℕ → T.V) → Act T → State T → Step T
/-- A claim on all states, with the steps `f`. -/
def ClaimIn (f : Steps) (P : (T : Sorts) → Design T → State T → Prop) : Prop :=
  ∀ (T : Sorts) (D : Design T) (C : Picks T), Injective D.H → AlwaysIn (f T D C) fun _ st => P T D st
/-- The end of a script from the empty state: its result, the state and the keys. -/
def Script.ends (c : Script T α) (f : (ℕ → T.V) → Act T → State T → Step T) (t : Pos T → Val T) : Option (α × State T × (ℕ → T.V)) :=
  (c.run (world f) (·.1) t ({}, 0)).map fun r => (r.1, r.2.1)
/-- Some environment reaches the end of a script. -/
theorem AlwaysIn.at_end {f P} (h : AlwaysIn f P) {c : Script T α} {t r} (e : r ∈ c.ends f t) : P r.2.2 r.2.1 := by
  obtain ⟨z, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact (leaves_iff _ _).1 (h (making z.2.2 (.ret ()))) ((), z.2.1) (.of_val (making_run e' _))

/-- An event that holds on each table holds at each result of the lazy table. -/
theorem lazy_all {G : Tab T β} {P : β → Prop} {S : Pos T → Option (Val T)} (h : ∀ t, (∀ z v, S z = some v → t z = v) → ∃ b ∈ tabVal t G, P b) :
    ∀ b ∈ (lazy (fun _ => unif (Val T)) G S).support, P b := by
  have some_t : ∀ z v, S z = some v → (S z).getD 0 = v := fun z v e => by simp [e]
  induction G generalizing S with
  | ret a => obtain ⟨b, e, w⟩ := h _ some_t; cases e; simpa [lazy] using w
  | draw p k ih => obtain ⟨b, e, -⟩ := h _ some_t; cases e
  | ask c k ih =>
    rw [lazy]
    cases hS : S c with
    | some v => exact ih v (fun t ht => by simpa only [tabVal, ht c v hS] using h t ht) some_t
    | none =>
      intro b hb
      obtain ⟨v, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
      refine ih v (fun t ht => ?_) (fun z v e => by simp [e]) b hb
      have := h t fun z u e => ht z u (by simp [update_apply, show z ≠ c by rintro rfl; simp [hS] at e, e])
      simpa only [tabVal, ht c v (by simp)] using this
theorem chance_one {G : Tab T β} {P : β → Prop} (h : ∀ t, ∃ b ∈ tabVal t G, P b) : chance (lazy (fun _ => unif (Val T)) G fun _ => none) P = 1 := by
  rw [chance, (PMF.toOuterMeasure_apply_eq_one_iff _ {x | P x}).2 (lazy_all fun t _ => h t), ENNReal.toReal_one]
theorem chance_zero {G : Tab T β} {P : β → Prop} (h : ∀ t, ∃ b ∈ tabVal t G, ¬ P b) : chance (lazy (fun _ => unif (Val T)) G fun _ => none) P = 0 := by
  rw [chance, (PMF.toOuterMeasure_apply_eq_zero_iff _ {x | P x}).2 (Set.disjoint_left.2 (lazy_all fun t _ => h t)), ENNReal.toReal_zero]

/-- The ideal world whose simulator takes the steps `f` on keys of zeros. The functionality stays. -/
def idealIn (D : Design T) (C : Picks T) (f : (ℕ → T.V) → Act T → State T → Step T) :=
  keyed fun k => host (fun z : State T × Named T => z.1.logs) fun x z => match x with
    | .point .. | .piece .. | .stream .. | .link .. => idealStep D C k x z
    | x => (fun r => (r.1, r.2, z.2)) <$> f 0 x z.1
/-- `Realizes` with the steps `f` in both worlds. -/
def RealizesIn (f : Steps) : Prop :=
  ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (q₁ q₂ q₃ : ℕ) (A : Environment T Prop),
  D.Ok e₁ e₂ e₃ → C.Ok D → Law.Calls Act.opensCoin A q₁ → Law.Calls Act.weighs A q₂ → Law.Calls Act.tests A q₃ →
  |chance (play (world (f T D C)) ({}, 0) A) (·.1) - chance (play (idealIn D C (f T D C)) (({}, {}), 0) A) (·.1)| ≤
    q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃
theorem realizesIn_step : RealizesIn (fun _ => step) = Realizes := by
  have (T : Sorts) (D : Design T) (C : Picks T) : idealIn D C (step D C) = keyed (ideal D C) := by
    unfold idealIn ideal; congr; funext k; congr; funext x z; cases x <;> rfl
  simp only [RealizesIn, Realizes, this]; rfl
/-- An environment that tells the worlds apart on each table breaks the claim, if the bound is under 1. -/
theorem not_realizesIn {f} {D : Design T} {C : Picks T} {e₁ e₂ e₃ : ℝ} {q₁ q₂ q₃ : ℕ} (A : Environment T Prop) (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D)
    (h₁ : Law.Calls Act.opensCoin A q₁) (h₂ : Law.Calls Act.weighs A q₂) (h₃ : Law.Calls Act.tests A q₃)
    (he : q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃ < 1) (yes : ∀ t, ∃ r ∈ tabVal t (A.serve (world (f T D C)) ({}, 0)), r.1)
    (no : ∀ t, ∃ r ∈ tabVal t (A.serve (idealIn D C (f T D C)) (({}, {}), 0)), ¬ r.1) : ¬ RealizesIn f := fun h => by
  have := h T D C e₁ e₂ e₃ q₁ q₂ q₃ A hD hC h₁ h₂ h₃
  rw [play, play, chance_one yes, chance_zero no] at this
  simp at this; linarith
theorem making_calls (o : Act T → Bool) (xs : List (Act T)) {A : Environment T α} {q : ℕ} (h : Law.Calls o A q) :
    Law.Calls o (making xs A) (xs.countP o + q) := by
  induction xs with
  | nil => simpa [making] using h
  | cons x xs ih => refine ⟨?_, fun _ => ?_⟩ <;> cases e : o x <;> simp [e, Nat.add_right_comm] <;> exact ih

/-- An environment that gives a bit, read as one that gives a statement. -/
def stating (B : Environment T Bool) : Environment T Prop := B.bind fun b => .ret (b = true)
theorem stating_val (h : Act T → σ → Tab T (Reply T × σ)) (t : Pos T → Val T) (B : Environment T Bool) (s : σ) :
    tabVal t ((stating B).serve h s) = (tabVal t (B.serve h s)).map fun r => (r.1 = true, r.2) := by
  induction B generalizing s with
  | ret a => rfl
  | draw p k ih => rfl
  | ask x k ih => simp only [stating, Prog.bind, Prog.serve, tabVal_bind, Option.map_bind] at ih ⊢; congr; funext r; exact ih ..
theorem stating_calls {o : Act T → Bool} {B : Environment T Bool} {q : ℕ} (h : Law.Calls o B q) : Law.Calls o (stating B) q := by
  induction B generalizing q with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem not_realizesIn_bit {f} {D : Design T} {C : Picks T} {e₁ e₂ e₃ : ℝ} {q₁ q₂ q₃ : ℕ} (B : Environment T Bool) (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D)
    (h₁ : Law.Calls Act.opensCoin B q₁) (h₂ : Law.Calls Act.weighs B q₂) (h₃ : Law.Calls Act.tests B q₃)
    (he : q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃ < 1) (yes : ∀ t, ∃ r ∈ tabVal t (B.serve (world (f T D C)) ({}, 0)), r.1 = true)
    (no : ∀ t, ∃ r ∈ tabVal t (B.serve (idealIn D C (f T D C)) (({}, {}), 0)), ¬ r.1 = true) : ¬ RealizesIn f :=
  not_realizesIn (stating B) hD hC (stating_calls h₁) (stating_calls h₂) (stating_calls h₃) he
    (fun t => (yes t).elim fun r h => ⟨(r.1 = true, r.2), by rw [Option.mem_def, stating_val, h.1]; rfl, h.2⟩)
    fun t => (no t).elim fun r h => ⟨(r.1 = true, r.2), by rw [Option.mem_def, stating_val, h.1]; rfl, h.2⟩

/-- A claim on all tables may be checked on one table that is not known. -/
theorem all_tables {X : Type} [Nonempty X] {P : X → Prop} (h : P (Classical.epsilon fun x => ¬ P x)) (x : X) : P x :=
  Classical.byContradiction fun n => Classical.epsilon_spec (p := fun x => ¬ P x) ⟨x, n⟩ h

end KeyMoves.Witness
