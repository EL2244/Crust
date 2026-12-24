import Gyre.Circuit.Proof.Finish
/-! # The answers of the box game as a kernel, and its symmetries

The kernel is stated for any map G from tapes to openings and results. A permutation of tapes that keeps openings and
voids acts on the attempt at one place of the state. -/
noncomputable section
namespace Gyre.Circuit.Reduce
open Common Classical
open scoped ENNReal
variable {σ α ρ : Type} {len : ℕ}

/-- A tape of len values. -/
abbrev Tp (len : ℕ) := Fin len → Fq
abbrev Runs (len : ℕ) (ρ : Type) := Tp len → List (List Fq) × Option ρ
abbrev St (len : ℕ) (σ : Type) := List (Attempt len) × σ
/-- The prepared attempt that a tape gives after n steps, if all its openings are out. -/
def ready (G : Runs len ρ) (τ : Tp len) (n : ℕ) : Option ρ := if (G τ).1.length ≤ n then (G τ).2 else none
/-- The same for the attempt at place i. -/
def readyAt (G : Runs len ρ) (as : List (Attempt len)) (i : ℕ) : Option ρ :=
  match as[i]? with | some (.before τ n) => ready G τ n | _ => none
def step (G : Runs len ρ) (sign : ρ → Bytes → σ → PMF (List (List Fq) × σ)) : Call → St len σ → PMF (List Fq × St len σ)
  | .start, s => (unif (Tp len)).map fun τ => ([], s.1 ++ [.before τ 0], s.2)
  | .step i, s => .pure <| match s.1[i]? with
    | some (.before τ n) => ((G τ).1.getD n [], s.1.set i (.before τ (n + 1)), s.2)
    | some (.after (o :: rest)) => (o, s.1.set i (.after rest), s.2)
    | _ => ([], s)
  | .message i m, s => (readyAt G s.1 i).elim (.pure ([], s)) fun r =>
      (sign r m s.2).map fun x => ([], s.1.set i (.after x.1), x.2)
  | .disclose i, s => .pure <| match s.1[i]? with
    | some (.before τ _) => (List.ofFn τ, s.1.set i .over, s.2)
    | _ => ([], s)

/-- Two tapes with the same openings, both void or both not. -/
def Alike (G : Runs len ρ) (τ τ' : Tp len) : Prop := (G τ).1 = (G τ').1 ∧ (G τ).2.isSome = (G τ').2.isSome
def turn (π : Tp len → Tp len) : Attempt len → Attempt len | .before τ n => .before (π τ) n | a => a
/-- The map π on the tape at place j. -/
def act (j : ℕ) (π : Tp len → Tp len) (s : St len σ) : St len σ := (s.1.modify j (turn π), s.2)
theorem turn_turn {π π' : Tp len → Tp len} (h : ∀ τ, π' (π τ) = τ) (a : Attempt len) : turn π' (turn π a) = a := by
  cases a <;> simp [turn, h]
theorem act_act {j : ℕ} {π π' : Tp len → Tp len} (h : ∀ τ, π' (π τ) = τ) (s : St len σ) : act j π' (act j π s) = s := by
  refine Prod.ext (List.ext_getElem? fun i => ?_) rfl
  simp only [act, List.getElem?_modify]
  cases s.1[i]? with
  | none => rfl
  | some a => by_cases e : j = i <;> simp [e, turn_turn h]
theorem act_get (j : ℕ) (π : Tp len → Tp len) (s : St len σ) (i : ℕ) :
    (act j π s).1[i]? = if j = i then (s.1[i]?).map (turn π) else s.1[i]? := by
  simp only [act, List.getElem?_modify]
  split_ifs <;> cases s.1[i]? <;> simp
theorem modify_set (j i : ℕ) (f : Attempt len → Attempt len) (as : List (Attempt len)) (a : Attempt len) :
    (as.set i a).modify j f = (as.modify j f).set i (if j = i then f a else a) := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  by_cases h1 : i = k <;> by_cases h2 : j = k <;> by_cases h3 : k < as.length <;> simp_all
theorem modify_set_self (j : ℕ) (f : Attempt len → Attempt len) (as : List (Attempt len)) (a : Attempt len) :
    (as.modify j f).set j a = as.set j a := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  by_cases h1 : j = k <;> simp_all
theorem modify_fixed {j : ℕ} {f : Attempt len → Attempt len} {as : List (Attempt len)} (h : ∀ a, as[j]? = some a → f a = a) :
    as.modify j f = as := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify]
  by_cases e : j = k
  · subst e
    cases h' : as[j]? with
    | none => rfl
    | some a => simp [h a h']
  · cases as[k]? <;> simp [e]
theorem modify_append {j : ℕ} (f : Attempt len → Attempt len) (as : List (Attempt len)) (a : Attempt len) :
    (as ++ [a]).modify j f = as.modify j f ++ [if j = as.length then f a else a] := by
  refine List.ext_getElem? fun k => ?_
  simp only [List.getElem?_modify, List.getElem?_append, List.length_modify]
  by_cases h1 : k < as.length
  · simp [h1]
  · by_cases h2 : k = as.length
    · subst h2; by_cases h3 : j = as.length <;> simp [h3]
    · rw [if_neg h1, if_neg h1, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl

variable {G : Runs len ρ} {π : Tp len → Tp len}
theorem ready_alike {τ τ' : Tp len} (h : Alike G τ τ') (n : ℕ) : (ready G τ n).isSome = (ready G τ' n).isSome := by
  unfold ready; rw [h.1]; split_ifs; exacts [h.2, rfl]
theorem readyAt_ne {j i : ℕ} (h : j ≠ i) (s : St len σ) : readyAt G (act j π s).1 i = readyAt G s.1 i := by
  unfold readyAt; rw [act_get, if_neg h]
theorem readyAt_act (hπ : ∀ τ, Alike G (π τ) τ) (j i : ℕ) (s : St len σ) :
    (readyAt G (act j π s).1 i).isSome = (readyAt G s.1 i).isSome := by
  by_cases h : j = i
  · unfold readyAt
    rw [act_get, if_pos h]
    rcases s.1[i]? with _ | _ | _ | _
    exacts [rfl, ready_alike (hπ _) _, rfl, rfl]
  · rw [readyAt_ne h]
/-- The calls after which place j holds no earlier tape. -/
def Ends (G : Runs len ρ) (j : ℕ) (s : St len σ) : Call → Prop
  | .start => j = s.1.length
  | .step _ => False
  | .message i _ => j = i ∧ (readyAt G s.1 i).isSome
  | .disclose i => j = i
theorem ends_act (hπ : ∀ τ, Alike G (π τ) τ) (j : ℕ) (s : St len σ) (x : Call) : Ends G j (act j π s) x ↔ Ends G j s x := by
  cases x with
  | start => simp [Ends, act]
  | step => rfl
  | message i m => simp only [Ends, readyAt_act hπ]
  | disclose => rfl
end Gyre.Circuit.Reduce
