import Rime.Mldsa87.Proof.EndStopSame
open Common.Hop Rime.Keygen
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {α β : Type}

section
variable {Z : Type} {V : Z → Type} {c : Z → Prop}
theorem asks_pure (a : α) : Asks c (pure a : Prog Z V α) := trivial
theorem asks_sample (p : PMF α) : Asks c (sample p : Prog Z V α) := fun _ => trivial
theorem asks_call {z : Z} (h : c z) : Asks c (call z : Prog Z V (V z)) := ⟨h, fun _ => trivial⟩
theorem asks_map {p : Prog Z V α} (h : Asks c p) (f : α → β) : Asks c (f <$> p) := asks_bind h fun _ => trivial
theorem asks_ite {b : Prop} [Decidable b] {p q : Prog Z V α} (h : b → Asks c p) (h' : ¬ b → Asks c q) :
    Asks c (if b then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem asks_dite {b : Prop} [Decidable b] {p : b → Prog Z V α} {q : ¬ b → Prog Z V α} (h : ∀ e, Asks c (p e))
    (h' : ∀ e, Asks c (q e)) : Asks c (if e : b then p e else q e) := by split_ifs with e; exacts [h e, h' e]
theorem asks_elim {o : Option β} {p : Prog Z V α} {f : β → Prog Z V α} (h : o = none → Asks c p) (h' : ∀ b, o = some b → Asks c (f b)) :
    Asks c (o.elim p f) := by cases o with
  | none => exact h rfl
  | some b => exact h' b rfl
end

variable (T) (O : Opener ρ Cn)
def start : X ρ T Cn ((Key × Mat) × State ρ T) := do
  let i ← sample (unif (Key × Mat)); let t ← sample (if true then ρ.dist.exact.map (image i.2) else unif _)
  pure (i, blank i.1 i.2 (fun _ => t) (true && decide (¬ Lemmas.OneRound.Lat.Good ρ.V i.2)))
theorem world_eq (m : Mode) (w : Win) : world T O true true m w = Game.on Cell.law (start T) (answer O m) (ending O m w) := rfl
variable {T} {O}
omit [Fintype Cn] [Nonempty Cn] in
theorem start_asks : Asks (fun _ => False) (start (ρ := ρ) (Cn := Cn) T) := fun _ _ => trivial
omit [Fintype Cn] [Nonempty Cn] in
theorem start_slots : Leaves (fun r : (Key × Mat) × State ρ T => r.2.slots = fun _ => none) (start (Cn := Cn) T) :=
  fun _ _ => rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem hidden_first (d : Data ρ) (tk : Fin T) (mu : Dig) : hidden (Cn := Cn) .first d tk mu = pure none := by
  simp [hidden]
omit [Fintype Cn] [Nonempty Cn] in
theorem opened_none (d : Data ρ) (k : Fin ρ.K) : opened (T := T) O d none k = pure none := rfl
omit [Fintype Cn] [Nonempty Cn] in
theorem read_first (σ : Slots ρ T) (y : Bytes) : read O .first σ y = cell (.f y) := by simp [read]
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_asks (x : Call ρ T) (s : State ρ T) : Asks (Allowed s.slots) (answer O .first x s) := by
  cases x with
  | f y => exact asks_map (by simp only [reading, read_first]; exact asks_call trivial) _
  | gm h => exact asks_map (asks_call trivial) _
  | digits tk mu k =>
    refine asks_map ?_ _
    show Asks _ ((s.slots tk).elim _ _)
    refine asks_elim (fun _ => trivial) fun d e => asks_bind (asks_call ⟨by simp [addr], by simp [addr, e]⟩) fun u => ?_
    rw [hidden_first]
    exact trivial
  | offset tk mu k =>
    refine asks_map ?_ _
    show Asks _ ((s.slots tk).elim _ _)
    exact asks_elim (fun _ => trivial) fun d e => asks_map (asks_call ⟨by simp [addr], by simp [addr, e]⟩) _
  | deal rest => simp only [answer]; exact trivial
  | plant tk a => simp only [answer]; exact trivial
  | peek tk mu i =>
    simp only [answer]
    split
    · rename_i d e
      repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
      all_goals first | contradiction | exact ⟨by simp [addr], by simp [addr, e]⟩
    · exact trivial
section
variable {Z : Type} {V : Z → Type} {P : α → Prop}
theorem leaves_bind' {p : Prog Z V β} {f : β → Prog Z V α} (h : Leaves (fun _ => True) p) (h' : ∀ b, Leaves P (f b)) :
    Leaves P (p >>= f) := leaves_bind h fun b _ => h' b
theorem leaves_ite {b : Prop} [Decidable b] {p q : Prog Z V α} (h : b → Leaves P p) (h' : ¬ b → Leaves P q) :
    Leaves P (if b then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem leaves_dite {b : Prop} [Decidable b] {p : b → Prog Z V α} {q : ¬ b → Prog Z V α} (h : ∀ e, Leaves P (p e))
    (h' : ∀ e, Leaves P (q e)) : Leaves P (if e : b then p e else q e) := by split_ifs with e; exacts [h e, h' e]
theorem leaves_elim' {o : Option β} {p : Prog Z V α} {f : β → Prog Z V α} (h : o = none → Leaves P p)
    (h' : ∀ b, o = some b → Leaves P (f b)) : Leaves P (o.elim p f) := by
  cases o with
  | none => exact h rfl
  | some b => exact h' b rfl
theorem leaves_each' {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, Leaves (fun _ => True) (f i)) :
    Leaves (fun _ => True) (each n f) := Keygen.leaves_mono (leaves_true _) fun _ _ => trivial
end
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_grows (x : Call ρ T) (s : State ρ T) : Leaves (fun r => Grows s.slots r.2.slots) (answer O .first x s) := by
  have keep : Grows s.slots s.slots := fun _ _ => rfl
  cases x with
  | f _ | gm _ | digits _ _ _ | offset _ _ _ => exact leaves_bind' (leaves_true _) fun _ => keep
  | deal rest => simp only [answer]; split_ifs <;> exact keep
  | plant tk a =>
    simp only [answer]
    split
    · split_ifs with h
      · intro tk' e'
        by_cases c : tk' = tk
        · subst c; exact absurd h.1 e'
        · exact update_of_ne c _ _
      · exact keep
    · exact keep
  | peek tk mu i =>
    simp only [answer]
    split
    · repeat' (first | refine leaves_ite (fun _ => ?_) (fun _ => ?_) | refine leaves_dite (fun _ => ?_) (fun _ => ?_) | refine leaves_elim' (fun _ => ?_) (fun _ _ => ?_) | refine leaves_each' fun _ => ?_ | refine leaves_bind' ?_ fun _ => ?_)
      all_goals first | exact keep | exact trivial | exact leaves_true _
    · exact keep
omit [Fintype Cn] [Nonempty Cn] in
theorem ending_asks (o : Dig × Bytes) (s : State ρ T) : Asks (Allowed s.slots) (ending O .first .given o s) := by
  simp only [ending, read_first, accepted]
  repeat' (first | exact trivial | exact asks_pure _ | exact asks_sample _ | refine asks_ite (fun _ => ?_) (fun _ => ?_) | refine asks_dite (fun _ => ?_) (fun _ => ?_) | refine asks_elim (fun _ => ?_) (fun _ _ => ?_) | refine asks_each fun _ => ?_ | refine asks_map ?_ _ | refine asks_call ?_ | refine asks_bind ?_ fun _ => ?_)
  all_goals first | contradiction | exact trivial

variable (T) (O) in
def mid : Game (Key × Mat) (Call.Reply (ρ := ρ) (T := T)) (Dig × Bytes) :=
  Game.on Cell.law (start (Cn := Cn) T) (fun x s => (answer O .first x s).via (route s.slots))
    fun a s => (ending O .first .given a s).via (route s.slots)
theorem first_mid (B : Caller ρ T) : (world T O true true .first .given).chance B = (mid T O).chance B := by
  rw [world_eq]
  exact on_route State.slots (start T) (answer O .first) (ending O .first .given) start_asks start_slots
    (fun x s => ⟨answer_asks x s, answer_grows x s⟩) ending_asks B
end Rime.Mldsa87.Ideal.Stopping
