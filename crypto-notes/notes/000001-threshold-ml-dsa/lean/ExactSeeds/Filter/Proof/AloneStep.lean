import ExactSeeds.Filter.Statement.Alone
import ExactSeeds.Filter.Proof.Step
/-! # One step of the game with lies on the low part -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical
open Filter.Proof (Hand made lines)
open Common hiding law
open Online (Setting Log)
open ExactSeeds.Proof.Detach (val val_ret val_draw val_ask val_le_one law_serve)
open LowerBounds.Exact (law Plain law_bind law_pure law_map law_sample)
open scoped ENNReal
variable {α : Type} {S : Setting}

abbrev Answer (S : Setting) := Two (fun _ : Empty => Unit) (Ask.Reply (f := S.f))
abbrev Driver (S : Setting) := Prog (Empty ⊕ Ask S.f) (Answer S)
/-- How an attempt shows its view, and its leak after a lie. -/
structure See (S : Setting) where
  view : Vec 5 ℤ → Bytes → Named S.f → PMF Sight
  fib : Vec 5 ℤ → Tops → Chal → Vec 6 ℤ → PMF (Leak 6)
/-- The attempt that a call names. -/
def named {f : ℕ} : Ask f → Option ℕ
  | .attempt a => a
  | .spoil a | .top a .. | .low a | .lie a .. | .next a => some a
def isAttempt {f : ℕ} : Empty ⊕ Ask f → Bool | .inr (.attempt _) => true | _ => false
def isTop {f : ℕ} : Empty ⊕ Ask f → Bool | .inr (.top ..) => true | _ => false
/-- The state with the record `r` at `a` and more lines in the log. -/
def put (st : State) (a : ℕ) (r : Vec 5 ℤ × Stage) (more : Log := []) : State := ⟨st.attempts.set a r, more ++ st.log⟩
def add (st : State) (r : Vec 5 ℤ × Stage) : State := ⟨st.attempts ++ [r], st.log⟩
section Puts
variable (st : State) {k a : ℕ} (r r' : Vec 5 ℤ × Stage)
@[simp] theorem put_length (more : Log) : (put st k r more).attempts.length = st.attempts.length := List.length_set
@[simp] theorem add_length : (add st r).attempts.length = st.attempts.length + 1 := by simp [add]
theorem put_get (hk : k < st.attempts.length) (more : Log) : (put st k r more).attempts[k]? = some r := List.getElem?_set_self hk
theorem put_get_ne (h : a ≠ k) (more : Log) : (put st k r more).attempts[a]? = st.attempts[a]? := List.getElem?_set_ne h.symm
theorem put_put (more : Log) : put (put st k r) k r' more = put ⟨st.attempts, more ++ st.log⟩ k r' := by simp [put]
theorem put_comm (h : a ≠ k) (more : Log) : put (put st k r) a r' more = put (put st a r' more) k r := by simp [put, List.set_comm _ _ h]
theorem add_put (hk : k < st.attempts.length) : add (put st k r) r' = put (add st r') k r := by simp [put, add, List.set_append_left _ _ hk]
theorem put_self (h : st.attempts[k]? = some r) : put st k r = st := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp [put]
theorem add_eq_put : add st r = put (add st r') st.attempts.length r := by simp [put, add]
theorem lt_of_get (h : st.attempts[k]? = some r) : k < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
end Puts

variable (S) (ρ : Row) (hand : Hand) (see : See S)
/-- The distribution of the answer and the next state. -/
def step (x : Empty ⊕ Ask S.f) (st : State) : PMF (Answer S x × State) :=
  law (host S ρ (fun y => call y) hand (fun y m n => sample (see.view y m n)) see.fib x st)
theorem step_new (st : State) : step S ρ hand see (.inr (.attempt none)) st =
    (made ρ (short ρ.r 3)).map fun y => (some (), add st (y, .ready)) := by
  simp only [step, host, law_bind, law_sample, law_pure, made, PMF.map_bind, PMF.map_comp]; rfl
theorem step_carry {st : State} {a : ℕ} {y g} (hr : st.attempts[a]? = some (y, g)) (hf : S.carry ∧ g.Free) :
    step S ρ hand see (.inr (.attempt (some a))) st =
      (made ρ (hand y)).map fun z => (some (), add (put st a (y, .closed)) (z, .ready)) := by
  simp only [step, host, hr, if_pos hf, law_bind, law_sample, law_pure, made, PMF.map_bind, PMF.map_comp]; rfl
theorem step_carry_none {st : State} {a : ℕ} (hr : ∀ y g, st.attempts[a]? = some (y, g) → ¬ (S.carry ∧ g.Free)) :
    step S ρ hand see (.inr (.attempt (some a))) st = .pure (none, st) := by
  rcases h : st.attempts[a]? with _ | ⟨y, g⟩
  · simp only [step, host, h]; exact law_pure _
  · simp only [step, host, h, if_neg (hr y g h)]; exact law_pure _
def refusal {f : ℕ} : (x : Ask f) → x.Reply | .attempt _ | .spoil _ | .top .. | .low _ | .lie .. | .next _ => none
variable {S} in
/-- A step on the record of an attempt: its answer, the new stage and the new lines of the log. -/
def act (y : Vec 5 ℤ) : (x : Ask S.f) → Stage → PMF (x.Reply × Stage × Log)
  | .spoil _, .ready => .pure (some y, .closed, [])
  | .top _ msg n, .ready => (see.view y msg n).map fun v => (some v.1.1, .topped msg v, [(msg, none)])
  | .low _, .topped msg v => .pure (some v.2, .shown msg v.1.2 1, [])
  | .lie _ c e, .topped _ v => (see.fib y v.1.1 c e).map fun l => (some l, .lied, [])
  | .next _, .shown msg o n => .pure ((o.piece n).elim (none, .shown msg o n, []) fun p => (some p, .shown msg o (n + 1), lines msg p))
  | x, g => .pure (refusal x, g, [])
theorem step_act {x : Ask S.f} (hx : isAttempt (.inr x) = false) {a : ℕ} (ha : named x = some a) {st : State} {y g}
    (hr : st.attempts[a]? = some (y, g)) : step S ρ hand see (.inr x) st = (act see y x g).map fun o => (o.1, put st a (y, o.2.1) o.2.2) := by
  have e := put_self st _ hr
  cases x <;> cases ha <;> (try cases hx) <;> simp only [step, host, hr] <;> cases g <;>
    simp only [act, law_pure, law_map, law_sample, PMF.pure_map, PMF.map_comp, e, refusal] <;> try rfl
  rename_i msg o n
  rcases o.piece n with _ | p
  · simp only [Option.elim, e]
  · rcases p with _ | _ | _ | _ <;> rfl
theorem step_absent {x : Ask S.f} {a : ℕ} (ha : named x = some a) {st : State} (hr : st.attempts[a]? = none) :
    step S ρ hand see (.inr x) st = .pure (refusal x, st) := by
  cases x <;> cases ha <;> simp only [step, host, hr] <;> exact law_pure _
theorem ask_cases (x : Ask S.f) : x = .attempt none ∨ (∃ a, x = .attempt (some a)) ∨ (isAttempt (.inr x) = false ∧ ∃ a, named x = some a) := by
  rcases x with (_ | a) | _ | _ | _ | _ | _ <;> simp [isAttempt, named]
/-- **The frame.** A step that does not name the attempt `k` neither reads nor changes its record. -/
theorem step_frame {x : Ask S.f} {k : ℕ} (hx : named x ≠ some k) {st : State} (hk : k < st.attempts.length) (r : Vec 5 ℤ × Stage) :
    step S ρ hand see (.inr x) (put st k r) = (step S ρ hand see (.inr x) st).map fun o => (o.1, put o.2 k r) := by
  rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · simp only [step_new, PMF.map_comp, add_put _ _ _ hk]; rfl
  · have ha : a ≠ k := fun e => hx (congrArg some e)
    by_cases hf : ∃ y g, st.attempts[a]? = some (y, g) ∧ S.carry ∧ g.Free
    · obtain ⟨y, g, h1, h2⟩ := hf
      rw [step_carry S ρ hand see h1 h2, step_carry S ρ hand see ((put_get_ne st r ha _).trans h1) h2, PMF.map_comp]
      simp only [put_comm st r _ ha, add_put _ r _ ((put_length st _ _).symm ▸ hk)]; rfl
    · rw [step_carry_none S ρ hand see fun y g h1 h2 => hf ⟨y, g, h1, h2⟩,
        step_carry_none S ρ hand see fun y g h1 h2 => hf ⟨y, g, (put_get_ne st r ha _).symm.trans h1, h2⟩, PMF.pure_map]
  · have ha : a ≠ k := fun e => hx (h2.trans (congrArg some e))
    rcases h : st.attempts[a]? with _ | ⟨y, g⟩
    · rw [step_absent S ρ hand see h2 h, step_absent S ρ hand see h2 ((put_get_ne st r ha _).trans h), PMF.pure_map]
    · rw [step_act S ρ hand see h1 h2 h, step_act S ρ hand see h1 h2 ((put_get_ne st r ha _).trans h), PMF.map_comp]
      simp only [put_comm st r _ ha]; rfl
/-- Only a call for an attempt adds one, and the log only grows. -/
theorem step_length {x : Ask S.f} {st : State} : ∀ o ∈ (step S ρ hand see (.inr x) st).support,
    st.attempts.length ≤ o.2.attempts.length ∧ o.2.attempts.length ≤ st.attempts.length + (isAttempt (.inr x)).toNat ∧ ∀ e ∈ st.log, e ∈ o.2.log := by
  intro o ho
  rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · rw [step_new] at ho
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    simp [isAttempt, add]
  · by_cases hf : ∃ y g, st.attempts[a]? = some (y, g) ∧ S.carry ∧ g.Free
    · obtain ⟨y, g, h1, h2⟩ := hf
      rw [step_carry S ρ hand see h1 h2] at ho
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      simp [isAttempt, add, put]
    · rw [step_carry_none S ρ hand see fun y g h1 h2 => hf ⟨y, g, h1, h2⟩, PMF.mem_support_pure_iff] at ho
      simp [ho]
  · rcases h : st.attempts[a]? with _ | ⟨y, g⟩
    · rw [step_absent S ρ hand see h2 h, PMF.mem_support_pure_iff] at ho
      simp [ho]
    · rw [step_act S ρ hand see h1 h2 h] at ho
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      simp +contextual [put]
/-- A property of stages that steps on a record keep, and that a closed record has, stays true of the record. -/
theorem step_keeps {P : Stage → Prop} (hc : P .closed) (ha : ∀ y x g, P g → ∀ o ∈ (act see y x g).support, P o.2.1) {k : ℕ} {x : Ask S.f} {st : State}
    (h : ∃ y g, st.attempts[k]? = some (y, g) ∧ P g) : ∀ o ∈ (step S ρ hand see (.inr x) st).support, ∃ y g, o.2.attempts[k]? = some (y, g) ∧ P g := by
  intro o ho
  obtain ⟨y, g, h1, h2⟩ := id h
  have hk := lt_of_get st _ h1
  by_cases hx : named x = some k
  · rcases ask_cases S x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
    · cases hx
    · cases hx
      by_cases hf : S.carry ∧ g.Free
      · rw [step_carry S ρ hand see h1 hf] at ho
        obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
        exact ⟨y, .closed, by rw [add_put _ _ _ hk]; exact put_get _ _ (by simp; omega) _, hc⟩
      · rw [step_carry_none S ρ hand see fun y' g' e => by cases h1.symm.trans e; exact hf, PMF.mem_support_pure_iff] at ho
        exact ho ▸ h
    · rw [step_act S ρ hand see e hx h1] at ho
      obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact ⟨y, _, put_get _ _ hk _, ha y x g h2 o' ho'⟩
  · rw [← put_self st _ h1, step_frame S ρ hand see hx hk] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact ⟨y, g, put_get _ _ (hk.trans_le (step_length S ρ hand see o' ho').1) _, h2⟩
variable {S} in
theorem act_spent (y) (x : Ask S.f) (g : Stage) (h : ¬ g.Free) : ∀ o ∈ (act see y x g).support, ¬ o.2.1.Free := by
  intro o ho
  cases x <;> cases g <;> (try exact absurd trivial h) <;> simp only [act, PMF.mem_support_pure_iff] at ho <;> subst ho <;> try exact h
  rename_i o n
  cases o.piece n
  · exact h
  · exact fun c => h (Nat.le_of_succ_le c)
variable {S} in
/-- A step leads to a view or back to the start only from the start, or changes nothing. -/
theorem act_stage (y) (x : Ask S.f) (g : Stage) (h : g ≠ .ready) : ∀ o ∈ (act see y x g).support, o.2.1 ≠ .ready ∧ ∀ msg v, o.2.1 = .topped msg v → o.2.1 = g := by
  intro o ho
  cases x <;> cases g <;> (try exact absurd rfl h) <;> simp only [act, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at ho
  all_goals first
    | (subst ho; exact ⟨Stage.noConfusion, fun _ _ c => by first | rfl | cases c⟩)
    | (obtain ⟨_, -, rfl⟩ := ho; exact ⟨Stage.noConfusion, fun _ _ c => by cases c⟩)
    | (subst ho; rename_i o n; cases o.piece n <;> exact ⟨Stage.noConfusion, fun _ _ c => by cases c⟩)
end ExactSeeds.Filter.Alone.Proof
