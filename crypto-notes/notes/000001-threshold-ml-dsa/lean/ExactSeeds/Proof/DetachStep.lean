import ExactSeeds.Proof.Plan
import ExactSeeds.Proof.DetachTools
import LowerBounds.Exact.Proof.Law
/-! # One step of the online game, and the record of one attempt

A step that does not name the attempt `k` neither reads nor changes its record. A step that names a closed attempt is refused,
and a kept part that is spent stays spent. -/
noncomputable section
namespace ExactSeeds.Proof.Detach
open Classical Common Online
open LowerBounds.Exact (law Plain law_bind law_pure law_map law_ret law_draw law_sample)
open scoped ENNReal
variable {α δ : Type}

theorem law_serve {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Plain (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve h s) = lawWith (fun x s => law (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw l k ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (law_bind _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))

/-- The answers to a driver's calls. -/
abbrev Answer := Two (fun _ : Empty => Unit) Ask.Reply
/-- The distribution of the answer and the next state. -/
def step (S : Setting) (c : Core Empty (fun _ => Unit) δ) (x : Empty ⊕ Ask) (st : State δ) : PMF (Answer x × State δ) :=
  law (host S (fun y => call y) c x st)
/-- A test on the result and the log, read on the result and the state. -/
abbrev onLog (g : α → Log → ℝ≥0∞) : α × State δ → ℝ≥0∞ := fun r => g r.1 r.2.log
theorem run_eq (S : Setting) (c : Core Empty (fun _ => Unit) δ) (P : Driver α) : run S c P = lawWith (step S c) P ⟨[], []⟩ :=
  law_serve _ _ _
theorem value_eq (S : Setting) (c : Core Empty (fun _ => Unit) δ) (P : Driver α) (g : α → Log → ℝ≥0∞) :
    value S c P g = val (step S c) (onLog g) P ⟨[], []⟩ := by rw [value, run_eq]; rfl

/-- The attempt that a call names. -/
def named : Ask → Option ℕ
  | .attempt a => a
  | .spoil a | .top a _ | .low a _ | .nonce a _ | .window a _ | .release a => some a
/-- The state with one more attempt. -/
def add (st : State δ) (h : δ) : State δ := ⟨st.attempts ++ [⟨h, .ready, []⟩], st.log⟩

section Puts
variable (st : State δ) {k a : ℕ} (r r' : Rec δ)
@[simp] theorem put_length (more : Log) : (st.put k r more).attempts.length = st.attempts.length := List.length_set
@[simp] theorem add_length (h : δ) : (add st h).attempts.length = st.attempts.length + 1 := by simp [add]
theorem put_get (hk : k < st.attempts.length) (more : Log) : (st.put k r more).attempts[k]? = some r :=
  List.getElem?_set_self hk
theorem put_get_ne (h : a ≠ k) (more : Log) : (st.put k r more).attempts[a]? = st.attempts[a]? :=
  List.getElem?_set_ne h.symm
theorem put_put (more : Log) : (st.put k r).put k r' more = (st.put k r more).put k r' := by
  simp [State.put]
theorem put_put' (more : Log) : (st.put k r).put k r' more = (⟨st.attempts, more ++ st.log⟩ : State δ).put k r' := by
  simp [State.put]
theorem put_comm (h : a ≠ k) (more : Log) : (st.put k r).put a r' more = (st.put a r' more).put k r := by
  simp [State.put, List.set_comm _ _ h]
theorem add_put (hk : k < st.attempts.length) (h : δ) : add (st.put k r) h = (add st h).put k r := by
  simp [State.put, add, List.set_append_left _ _ hk]
theorem put_self (h : st.attempts[k]? = some r) : st.put k r = st := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp [State.put]
theorem add_eq_put (h h' : δ) : add st h = (add st h').put st.attempts.length ⟨h, .ready, []⟩ := by
  simp [State.put, add]
end Puts

variable (S : Setting) (c : Core Empty (fun _ => Unit) δ)

theorem step_new (st : State δ) : step S c (.inr (.attempt none)) st =
    (law (c.make st.attempts.length none)).map fun h => (some (), add st h) := law_map _ _
theorem step_carry {st : State δ} {a : ℕ} {r : Rec δ} (hr : st.attempts[a]? = some r) (hf : S.carry ∧ r.stage.Free) :
    step S c (.inr (.attempt (some a))) st = (law (c.make st.attempts.length (some r.hidden))).map fun h =>
      (some (), add (st.put a { r with stage := .closed }) h) := by
  simp only [step, host, hr, if_pos hf]; exact law_map _ _
theorem step_carry_none {st : State δ} {a : ℕ} (hr : ∀ r, st.attempts[a]? = some r → ¬ (S.carry ∧ r.stage.Free)) :
    step S c (.inr (.attempt (some a))) st = .pure (none, st) := by
  rcases h : st.attempts[a]? with _ | r
  · simp only [step, host, h]; exact law_pure _
  · simp only [step, host, h, if_neg (hr r h)]; exact law_pure _

/-- A step that names an attempt with the record `r` and makes no new attempt: its answer, the new record and the new lines
of the log. -/
def act : (x : Ask) → Rec δ → PMF (x.Reply × Rec δ × Log)
  | .attempt _, r => .pure (none, r, [])
  | .spoil _, ⟨h, .ready, m⟩ => (law (c.spoil h)).map fun y => (some y, ⟨h, .closed, m⟩, [])
  | .top _ msg, ⟨h, .ready, _⟩ => (law (c.top h msg)).map fun o => (some o.1, ⟨o.2, .topped, msg⟩, [(msg, none)])
  | .low _ lie, ⟨h, .topped, m⟩ => (law (c.low h lie)).map fun o => (some o, ⟨h, .low o.isNone, m⟩, [])
  | .nonce _ lie, ⟨h, .low clear, m⟩ => (law (c.nonce h clear lie)).map fun o => (some o, ⟨h, .nonce clear o.isNone, m⟩, [])
  | .window _ nm, ⟨h, .nonce true clear, m⟩ => if ∀ k, 0 ≤ nm k ∧ nm k ≤ S.f * 1023 then
      (law (c.window h clear nm)).map fun o => (some o, ⟨h, .opened clear, m⟩, [])
    else .pure (none, ⟨h, .nonce true clear, m⟩, [])
  | .release _, ⟨h, .opened true, m⟩ =>
    .pure (some (c.release h), ⟨h, .closed, m⟩, (c.release h).elim [] fun σ => [(m, some σ)])
  | .spoil _, r | .top .., r | .low .., r | .nonce .., r | .window .., r | .release _, r => .pure (none, r, [])
/-- The refusal. -/
def refusal : (x : Ask) → x.Reply
  | .attempt _ | .spoil _ | .top .. | .low .. | .nonce .. | .window .. | .release _ => none

theorem step_act {x : Ask} (hx : x.isAttempt = false) {a : ℕ} (ha : named x = some a) {st : State δ} {r : Rec δ}
    (hr : st.attempts[a]? = some r) : step S c (.inr x) st = (act S c x r).map fun o => (o.1, st.put a o.2.1 o.2.2) := by
  obtain ⟨h, sg, m⟩ := r
  have e := put_self st _ hr
  cases x <;> cases ha <;> (try cases hx) <;> simp only [step, host, hr] <;>
    rcases sg with _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _⟩ | _ <;> simp only [act] <;> (try split_ifs) <;>
    simp only [law_pure, law_bind, PMF.pure_map, PMF.map_comp, e] <;> rfl
theorem step_absent {x : Ask} {a : ℕ} (ha : named x = some a) {st : State δ} (hr : st.attempts[a]? = none) :
    step S c (.inr x) st = .pure (refusal x, st) := by
  cases x <;> cases ha <;> simp only [step, host, hr] <;> exact law_pure _
theorem act_closed (x : Ask) (h : δ) (m : Bytes) : act S c x ⟨h, .closed, m⟩ = .pure (refusal x, ⟨h, .closed, m⟩, []) := by
  cases x <;> rfl
/-- A kept part that is spent stays spent. -/
theorem act_spent (x : Ask) {r : Rec δ} (hr : ¬ r.stage.Free) : ∀ o ∈ (act S c x r).support, ¬ o.2.1.stage.Free := by
  obtain ⟨h, sg, m⟩ := r
  intro o ho
  cases x <;> rcases sg with _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _⟩ | _ <;> (try exact absurd trivial hr) <;>
    simp only [act] at ho <;> (try split_ifs at ho) <;>
    simp only [PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at ho <;>
    first | (subst ho; exact id) | (obtain ⟨_, -, rfl⟩ := ho; exact id)

/-- The three kinds of call. -/
theorem ask_cases (x : Ask) : x = .attempt none ∨ (∃ a, x = .attempt (some a)) ∨ (x.isAttempt = false ∧ ∃ a, named x = some a) := by
  rcases x with (_ | a) | _ | _ | _ | _ | _ | _ <;> simp [Ask.isAttempt, named]

/-- **The frame.** A step that does not name the attempt `k` neither reads nor changes its record. -/
theorem step_frame {x : Ask} {k : ℕ} (hx : named x ≠ some k) {st : State δ} (hk : k < st.attempts.length) (r : Rec δ) :
    step S c (.inr x) (st.put k r) = (step S c (.inr x) st).map fun o => (o.1, o.2.put k r) := by
  rcases ask_cases x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · simp only [step_new, put_length, PMF.map_comp, add_put _ _ hk]; rfl
  · have ha : a ≠ k := fun e => hx (congrArg some e)
    by_cases hf : ∃ r', st.attempts[a]? = some r' ∧ S.carry ∧ r'.stage.Free
    · obtain ⟨r', h1, h2⟩ := hf
      rw [step_carry S c h1 h2, step_carry S c ((put_get_ne st r ha _).trans h1) h2, PMF.map_comp, put_length]
      simp only [put_comm st r _ ha, add_put _ r ((put_length st _ _).symm ▸ hk)]; rfl
    · rw [step_carry_none S c fun r' h1 h2 => hf ⟨r', h1, h2⟩,
        step_carry_none S c fun r' h1 h2 => hf ⟨r', (put_get_ne st r ha _).symm.trans h1, h2⟩, PMF.pure_map]
  · have ha : a ≠ k := fun e => hx (h2.trans (congrArg some e))
    rcases h : st.attempts[a]? with _ | r'
    · rw [step_absent S c h2 h, step_absent S c h2 ((put_get_ne st r ha _).trans h), PMF.pure_map]
    · rw [step_act S c h1 h2 h, step_act S c h1 h2 ((put_get_ne st r ha _).trans h), PMF.map_comp]
      simp only [put_comm st r _ ha]; rfl

/-- Only a call for an attempt adds one. -/
theorem step_length {x : Ask} {st : State δ} : ∀ o ∈ (step S c (.inr x) st).support,
    st.attempts.length ≤ o.2.attempts.length ∧ o.2.attempts.length ≤ st.attempts.length + x.isAttempt.toNat := by
  intro o ho
  rcases ask_cases x with rfl | ⟨a, rfl⟩ | ⟨h1, a, h2⟩
  · rw [step_new] at ho
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    simp [Ask.isAttempt]
  · by_cases hf : ∃ r', st.attempts[a]? = some r' ∧ S.carry ∧ r'.stage.Free
    · obtain ⟨r', h1, h2⟩ := hf
      rw [step_carry S c h1 h2] at ho
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      simp [Ask.isAttempt]
    · rw [step_carry_none S c fun r' h1 h2 => hf ⟨r', h1, h2⟩, PMF.mem_support_pure_iff] at ho
      simp [ho]
  · rcases h : st.attempts[a]? with _ | r'
    · rw [step_absent S c h2 h, PMF.mem_support_pure_iff] at ho
      simp [ho]
    · rw [step_act S c h1 h2 h] at ho
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      simp

/-- The attempt `k` exists, and its kept part is spent. -/
def Spent (k : ℕ) (st : State δ) : Prop := ∃ r, st.attempts[k]? = some r ∧ ¬ r.stage.Free
theorem Spent.put {k : ℕ} {st : State δ} (hk : k < st.attempts.length) {r : Rec δ} (hr : ¬ r.stage.Free) (more : Log) :
    Spent k (st.put k r more) := ⟨r, put_get st r hk more, hr⟩
theorem Spent.refuses {k : ℕ} {st : State δ} (h : Spent k st) :
    step S c (.inr (.attempt (some k))) st = .pure (none, st) := by
  obtain ⟨r, h1, h2⟩ := h
  exact step_carry_none S c fun r' e f => h2 (Option.some.inj (h1.symm.trans e) ▸ f.2)
theorem Spent.keeps {k : ℕ} {x : Ask} {st : State δ} (h : Spent k st) : ∀ o ∈ (step S c (.inr x) st).support, Spent k o.2 := by
  intro o ho
  obtain ⟨r, h1, h2⟩ := id h
  have hk := (List.getElem?_eq_some_iff.1 h1).1
  by_cases hx : named x = some k
  · rcases ask_cases x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
    · cases hx
    · cases hx
      rw [h.refuses, PMF.mem_support_pure_iff] at ho
      exact ho ▸ h
    · rw [step_act S c e hx h1] at ho
      obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
      exact .put hk (act_spent S c x h2 o' ho') _
  · rw [← put_self st r h1, step_frame S c hx hk] at ho
    obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact .put (hk.trans_le (step_length S c o' ho').1) h2 _
/-- A step that names a closed attempt is refused. -/
theorem step_closed {k : ℕ} {x : Ask} (hx : named x = some k) {st : State δ} (hk : k < st.attempts.length) (h : δ) (m : Bytes) :
    step S c (.inr x) (st.put k ⟨h, .closed, m⟩) = .pure (refusal x, st.put k ⟨h, .closed, m⟩) := by
  rcases ask_cases x with rfl | ⟨a, rfl⟩ | ⟨e, -⟩
  · cases hx
  · cases hx; exact (Spent.put hk id _).refuses S c
  · rw [step_act S c e hx (put_get st _ hk _), act_closed, PMF.pure_map, put_self _ _ (put_get st _ hk _)]
end ExactSeeds.Proof.Detach
