import ExactSeeds.Joined.Statement.Whole
import ExactSeeds.Joined.Proof.GuessTools
/-! # Control: one set-up is admitted

The gate between set-up and engine is an ideal step that all honest parties share, and no party can run it alone. It takes one name,
and no name under which the environment has read keys. It hides the keys of the admitted name from looks at results, and reads
under pair keys are not covered here. It has one slot for the name. If it dropped the test of the name, a second admission would let a
look show all keys of the first set-up. No run that stores under two names is shown. `SeedEngine.Setup.Witness.Gate` plays the control
for the test on keys that were read. No variant is played to a forgery here, and the test of `proofs/seed-engine.md` that a request names the set-up of
its key has no control. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common
open SeedEngine.Setup.Setting (Serves Top Down Look Joint gate)
open Proof.Guess (leaves_seq leaves_all leaves_any leaves_map leaves_mono)

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : SeedEngine.Setup.Setting} (T : Serves E K P) {B Q : Type}
  {RB : B → Type} {R : Q → Type} (lower : (c : B ⊕ P.Look) → Prog Q R (Two RB Look.Ans c))
  (down : (c : Down K P) → Prog Q R c.Ans)

/-- **A second name is refused,** and so is a first name under which keys were shown. On each lower level an admission looks at the run,
and on such a result nothing changes and nothing goes to the engine. -/
theorem second_name_refused (t : SeedEngine.Setup.Setting.Gate E P) (i : E.H) (m : P.Id) :
    ∃ k : Option P.Result → Prog Q R (Unit × SeedEngine.Setup.Setting.Gate E P),
      gate T lower down (.inr (.admit i m)) t = (lower (.inr (.result m)) : Prog Q R (Option P.Result)) >>= k ∧
      ∀ a, ((∃ n, t.name = some n ∧ n ≠ a.name) ∨ (t.name = none ∧ t.shown a.name)) → k (some a) = pure ((), t) := by
  refine ⟨_, rfl, fun a other => if_neg ?_⟩
  rintro ⟨-, -, e | ⟨e, k⟩⟩
  · obtain ⟨n, e', ne⟩ | ⟨e', -⟩ := other
    · exact ne (Option.some.inj (e'.symm.trans e))
    · cases e'.symm.trans e
  · obtain ⟨n, e', -⟩ | ⟨-, k'⟩ := other
    · cases e'.symm.trans e
    · exact k k'
/-- A result without the keys of the engine. -/
def hidden (a : P.Result) : P.Result := { a with keys := fun U => if U ∈ Set.range T.set then none else a.keys U }
/-- **Looks.** On each lower level, a look at the result of a run under the admitted name shows no key of the engine. A look at a run under another
name shows all its keys, and this name is marked as shown. -/
theorem look_hides (t : SeedEngine.Setup.Setting.Gate E P) (m : P.Id) :
    ∃ k : Option P.Result → Option P.Result × SeedEngine.Setup.Setting.Gate E P,
      gate T lower down (.inl (.inr (.result m))) t = k <$> (lower (.inr (.result m)) : Prog Q R (Option P.Result)) ∧ ∀ a,
      (t.name = some a.name → k (some a) = (some (hidden T a), t)) ∧
      (t.name ≠ some a.name → (k (some a)).1 = some a ∧ (k (some a)).2.shown a.name) :=
  ⟨_, rfl, fun a => ⟨fun e => if_pos e, fun e => by dsimp only; rw [if_neg e]; exact ⟨rfl, .inr rfl⟩⟩⟩

/-! ## In play -/

variable (K P B RB) in
/-- The calls below the gate, as in the game and in both reductions. -/
abbrev Levels := Prog ((B ⊕ P.Look) ⊕ Down K P) (Two (Two RB Look.Ans) Down.Ans)
abbrev toLower (c : B ⊕ P.Look) : Levels K P B RB (Two RB Look.Ans c) := .ask (.inl c) .ret
abbrev toEngine (c : Down K P) : Levels K P B RB c.Ans := .ask (.inr c) .ret
namespace Admitted
/-- Passes each call on, and keeps the results of looks. -/
def logs : (c : (B ⊕ P.Look) ⊕ Down K P) → List (P.Id × P.Result) →
    Levels K P B RB (Two (Two RB Look.Ans) Down.Ans c × List (P.Id × P.Result))
  | .inl (.inr (.result m)), L => .ask (.inl (.inr (.result m))) fun a => .ret (a, a.toList.map (m, ·) ++ L)
  | c, L => .ask c fun a => .ret (a, L)
/-- Each admitted run gave a result for its party, on terms that fit and under the admitted name. -/
def Shared (t : SeedEngine.Setup.Setting.Gate E P) (L : List (P.Id × P.Result)) : Prop :=
  ∀ i m, t.runs i = some m → ∃ a, (m, a) ∈ L ∧ a.party = T.same i ∧ T.fits a.terms ∧ t.name = some a.name
theorem seq {α β : Type} (p : Levels K P B RB α) (f : α → Levels K P B RB β) (L) {post}
    (h : Leaves (fun r => Leaves post ((f r.1).serve logs r.2)) (p.serve logs L)) : Leaves post ((p >>= f).serve logs L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b L (h b)
  | ask x k ih => rcases x with (c | m | _) | c <;> exact fun a => ih a _ (h a)
variable {T}
theorem Shared.more {t t' : SeedEngine.Setup.Setting.Gate E P} {L} (h : Shared T t L) (l) (r : t'.runs = t.runs) (n : t'.name = t.name) :
    Shared T t' (l ++ L) := fun i m e => (h i m (r ▸ e)).imp fun _ q => ⟨List.mem_append_right _ q.1, q.2.1, q.2.2.1, n ▸ q.2.2.2⟩
theorem step (c) (t : SeedEngine.Setup.Setting.Gate E P) (L) (h : Shared T t L) :
    Leaves (fun r => Shared T r.1.2 r.2) ((gate T (RB := RB) toLower toEngine c t).serve logs L) := by
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | ⟨i, a, x⟩
  · exact fun _ => h
  · intro a
    rcases a with _ | a
    · exact h
    · show Shared T (ite _ _ _ : Option P.Result × SeedEngine.Setup.Setting.Gate E P).2 _
      split <;> exact h.more _ rfl rfl
  · simp only [gate]
    split
    · intro a
      rcases a with _ | a
      · exact h
      · show Leaves _ (Prog.serve logs (ite _ _ _) _)
        split
        exacts [h.more _ rfl rfl, fun _ => h.more _ rfl rfl]
    · exact fun _ => h
  · cases c
    case draw i =>
      simp only [gate]; split
      exacts [fun _ => h, h]
    all_goals exact fun _ => h
  · intro a
    rcases a with _ | a
    · exact h
    · show Leaves _ (Prog.serve logs (ite _ _ _) _)
      split
      · rename_i k
        refine fun _ j m' (e : update t.runs i (some m) j = _) => ?_
        by_cases hj : j = i
        · subst hj
          rw [update_self] at e
          cases e
          exact ⟨a, List.mem_cons_self, k.1, k.2.1, rfl⟩
        · rw [update_of_ne hj] at e
          obtain ⟨a', q₁, q₂, q₃, q₄⟩ := h j m' e
          obtain n | ⟨n, -⟩ := k.2.2
          · exact ⟨a', List.mem_cons_of_mem _ q₁, q₂, q₃, n.symm.trans q₄⟩
          · cases n.symm.trans q₄
      · exact h.more _ rfl rfl
  · simp only [gate]
    split
    · split
      exacts [fun _ => h, h]
    · exact h
end Admitted
open Admitted in
/-- **All admitted runs share one name.** In play and on all answers, each run that a party has admitted gave a result for this party,
on terms that fit and under the one admitted name. -/
theorem admitted_share {α : Type} (A : Joint K P B RB α) : Leaves (fun r => Shared T r.1.2 r.2)
    ((A.serve (gate T toLower toEngine) ⟨none, fun _ => none, fun _ => False⟩).serve logs []) := by
  have run (A : Joint K P B RB α) : ∀ t L, Shared T t L →
      Leaves (fun r => Shared T r.1.2 r.2) ((A.serve (gate T toLower toEngine) t).serve logs L) := by
    induction A with
    | ret a => exact fun _ _ h => h
    | draw p k ih => exact fun t L h b => ih b t L h
    | ask x k ih => exact fun t L h => seq _ _ L (leaves_mono (Admitted.step x t L h) fun r e => ih r.1.1 r.1.2 r.2 e)
  exact run A _ _ fun _ _ e => by cases e

/-- A variant that drops the test of the name alone, and keeps the test on keys that were shown. -/
def swap : (c : (B ⊕ P.Look) ⊕ Top K P) → SeedEngine.Setup.Setting.Gate E P →
    Prog Q R (Two (Two RB Look.Ans) Top.Ans c × SeedEngine.Setup.Setting.Gate E P)
  | .inr (.admit i m), t => do
    let some a : Option P.Result ← lower (.inr (.result m)) | pure ((), t)
    if a.party = T.same i ∧ T.fits a.terms ∧ ¬ t.shown a.name then
      (·, { t with name := some a.name, runs := update t.runs i (some m) }) <$> down (.fix a.name)
    else pure ((), t)
  | c, t => gate T lower down c t
/-- An admission of the run `m'` for party `i`, and then a look at the run `m`. -/
def admitThenLook (i : E.H) (m m' : P.Id) : Joint K P B RB (Option P.Result) :=
  .ask (.inr (.admit i m')) fun _ => .ask (.inl (.inr (.result m))) .ret
/-- **With one slot for the name, the test keeps keys hidden.** Let the name of the run `m` be admitted, and let `m'` have stored under another name. For
all answers below that give these two results, the gate shows no key of the engine, and the variant shows all keys of `m`. The two
answers differ if `m` holds a key of the engine. The harm comes from the one slot for a name, so no need for the test is shown. -/
theorem second_name_shows (ans : (c : (B ⊕ P.Look) ⊕ Down K P) → Two (Two RB Look.Ans) Down.Ans c)
    (t : SeedEngine.Setup.Setting.Gate E P) (i : E.H) (m m' : P.Id) (a a' : P.Result) (e : ans (.inl (.inr (.result m))) = some a)
    (e' : ans (.inl (.inr (.result m'))) = some a') (first : t.name = some a.name) (ne : a'.name ≠ a.name)
    (ok : a'.party = T.same i ∧ T.fits a'.terms ∧ ¬ t.shown a'.name) :
    let answered (p : Levels K P B RB (Option P.Result × SeedEngine.Setup.Setting.Gate E P)) : Prog Q R (Option P.Result) :=
      Prod.fst <$> p.via fun c => pure (ans c)
    answered ((admitThenLook i m m').serve (gate T toLower toEngine) t) = pure (some (hidden T a)) ∧
    answered ((admitThenLook i m m').serve (swap T toLower toEngine) t) = pure (some a) := by
  have no : ¬ (a'.party = T.same i ∧ T.fits a'.terms ∧ (t.name = some a'.name ∨ t.name = none ∧ ¬ t.shown a'.name)) := by
    rintro ⟨-, -, k | ⟨k, -⟩⟩
    · exact ne (Option.some.inj (k.symm.trans first))
    · cases k.symm.trans first
  have other : ¬ some a'.name = some a.name := fun k => ne (Option.some.inj k)
  constructor
  · simp only [admitThenLook, Prog.serve, gate, Prog.via, Prog.bind, bind, pure, Functor.map, Function.comp, e', no, if_false]
    simp only [e, first, if_true]
    rfl
  · simp only [admitThenLook, Prog.serve, gate, swap, Prog.via, Prog.bind, bind, pure, Functor.map, Function.comp, e, e', ok, other,
      if_true, if_false, and_self, not_false_eq_true]
end ExactSeeds.Joined.Witness
