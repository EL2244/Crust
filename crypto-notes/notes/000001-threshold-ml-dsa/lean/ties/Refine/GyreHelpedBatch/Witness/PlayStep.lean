import Refine.GyreHelpedBatch.Witness.PlayWon
/-! # Lists of requests that the parties answer -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (Goes Must Prg Own KeyDone KeyEnd DrawsKey Off relayKey)
open Refine.GyreHelped.Witness (Can)
variable {c : Scene} {O : Oracles} {key : Keys c} {α β : Type}

variable {F : Fixed c} {ω : Table c.p lock}
theorem all_of_has {q : Run' c α} {a} (h : Has (full F) q a) : All F q (· = a) := by
  induction q with
  | ret b => exact (Prod.mk.inj (Prog.ret.inj h)).1
  | draw l k ih => cases h
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h]
theorem goes_true (q : Host c α) : Goes (cooked F) q fun _ => True := by
  induction q with
  | ret b => trivial
  | draw l k ih => exact fun x _ => ih x
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]

/-- Every path of the moves ends in a value and a record that meet `Φ`. -/
def Does (F : Fixed c) (ω : Table c.p lock) (g : F11) (q : Moves c α) (s : Rec c) (Φ : α → Rec c → Prop) : Prop :=
  Goes (cooked F) (q.serve (answerAt g ω) s) fun y => Φ y.1 y.2
variable {g : F11} {s : Rec c}
theorem does_pure {a : α} {Φ} (h : Φ a s) : Does F ω g (pure a) s Φ := h
theorem Does.bind {q : Moves c α} {f : α → Moves c β} {Φ Ψ} (h : Does F ω g q s Φ) (h' : ∀ a s', Φ a s' → Does F ω g (f a) s' Ψ) :
    Does F ω g (q >>= f) s Ψ := by
  have b {γ δ : Type} {u : Host c γ} {v : γ → Host c δ} {w : Host c δ} {Ψ} (e : w = u >>= v)
      (h : Goes (cooked F) u fun a => Goes (cooked F) (v a) Ψ) : Goes (cooked F) w Ψ := by subst e; exact Engine.Witness.goes_bind.2 h
  exact b (serve_bind' _ q f s) (Engine.Witness.Goes.mono h fun y hy => h' _ _ hy)
theorem Does.mono {q : Moves c α} {Φ Ψ} (h : Does F ω g q s Φ) (i : ∀ a s', Φ a s' → Ψ a s') : Does F ω g q s Ψ :=
  Engine.Witness.Goes.mono h fun _ hy => i _ _ hy
theorem does_move {mv : Move c.p lock} {Φ} (h : Goes (cooked F) (answerAt g ω mv s) fun y => Φ y.1 y.2) : Does F ω g (move mv) s Φ :=
  (Engine.Witness.goes_bind (q := answerAt g ω mv s) (f := fun r => pure (r.1, r.2))).2 h
/-- A move whose answer the program does not read. -/
theorem does_any (mv : Move c.p lock) {f : mv.Reply → Moves c β} {Ψ} (h : ∀ v s', Does F ω g (f v) s' Ψ) : Does F ω g (move mv >>= f) s Ψ :=
  (does_move (Φ := fun _ _ => True) (goes_true _)).bind fun v s' _ => h v s'

/-- A request is answered. -/
def answered : (a : Ask c) → a.Reply → Prop
  | .model _, _ => True
  | .start .., v => v.isSome
  | .enrol .., v => v = true
  | .round .., v | .handOff .., v | .nonce .., v | .take .., v | .round1 .., v | .round2 .., v | .round3 .., v => v.isOk
/-- The forger makes the requests in turn, and says whether all were answered. -/
def asks : List (Ask c) → Prog (Ask c) Ask.Reply Prop
  | [] => pure True
  | a :: l => do let v ← request a; let r ← asks l; pure (answered a v ∧ r)
/-- Some list of requests, all answered, leads from each state in `A` to one in `B`. -/
def Leads (O : Oracles) (key : Keys c) (F : Fixed c) (ω : Table c.p lock) (A B : State c → Prop) : Prop :=
  ∃ l, ∀ st, A st → Plays O key F ω (asks l) st fun ok st' => ok ∧ B st'
variable {A B C : State c → Prop}
theorem Leads.of_le (h : ∀ st, A st → B st) : Leads O key F ω A B := ⟨[], fun st a => ⟨trivial, h st a⟩⟩
theorem Leads.trans (h : Leads O key F ω A B) (h' : Leads O key F ω B C) : Leads O key F ω A C := by
  obtain ⟨l, h⟩ := h
  obtain ⟨l', h'⟩ := h'
  refine ⟨l ++ l', ?_⟩
  induction l generalizing A with
  | nil => exact fun st a => h' st (h st a).2
  | cons x l ih =>
    intro st a
    have := h st a
    unfold Plays asks at this
    rw [serve_bind', all_bind] at this
    refine Plays.bind (Φ := fun v s₁ => answered x v ∧ Plays O key F ω (asks l) s₁ fun ok s₂ => ok ∧ B s₂) (All.mono this fun y hy => ?_)
      fun v s₁ hv => (ih (A := (· = s₁)) (fun _ e => e ▸ hv.2) s₁ rfl).bind fun r s₂ hr => plays_pure ⟨⟨hv.1, hr.1⟩, hr.2⟩
    rw [serve_bind', all_bind] at hy
    obtain ⟨_, _, h1, -⟩ := All.can hy (full F) fun _ _ e => (Option.some.inj e).symm
    exact ⟨h1.1.1, All.mono hy fun z hz => ⟨hz.1.2, hz.2⟩⟩
theorem Leads.each {n : ℕ} (I : ℕ → State c → Prop) (h : ∀ i : Fin n, Leads O key F ω (I i) (I (i + 1))) : Leads O key F ω (I 0) (I n) := by
  induction n with
  | zero => exact .of_le fun _ h => h
  | succ n ih => exact (ih fun i => h i.castSucc).trans (h (Fin.last n))
theorem Leads.some {ι : Type} {A : ι → State c → Prop} {x} (h : Leads O key F ω (A x) B) (e : ∀ st, C st → A x st) : Leads O key F ω C B :=
  (Leads.of_le e).trans h

/-- The invariant holds and no call has failed. -/
def Fine (O : Oracles) (key : Keys c) (F : Fixed c) (ω : Table c.p lock) (st : State c) : Prop :=
  Good O key ω (full F) st.book st.record st.code ∧ ¬ st.failed
/-- The parties of the crate stay. -/
def Stay (x x' : Code c) : Prop := (∀ n, (x.procs n).isSome → (x'.procs n).isSome) ∧ ∀ i r, (x.signers i r).isSome → (x'.signers i r).isSome
theorem Stay.refl (x : Code c) : Stay x x := ⟨fun _ h => h, fun _ _ h => h⟩
theorem bind_ok {γ δ : Type} {r : Result γ} {f : γ → Result δ} {y} (h : r >>= f = ok y) : ∃ a, r = ok a ∧ f a = ok y := by
  cases r with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | _ => simp at h
theorem ok_inj {γ : Type} {a b : γ} (h : (ok a : Result γ) = ok b) : a = b := by simpa using h
theorem stay_proc (x : Code c) (n y) : Stay x { x with procs := update x.procs n (some y) } :=
  ⟨fun m h => by by_cases e : m = n <;> simp [e, h], fun _ _ h => h⟩
theorem stay_signer (x : Code c) (i r y) : Stay x { x with signers := update x.signers i (update (x.signers i) r (some y)) } :=
  ⟨fun _ h => h, fun i' r' h => by
    by_cases e : i' = i
    · subst e; by_cases e' : r' = r <;> simp [e', h]
    · simp [e, h]⟩
theorem act_stay [X : Streams] {s h a} {x : Code c} {y} (e : act key ω s h a x = ok y) : Stay x y.2 := by
  cases a <;> simp only [act] at e
  case model => obtain rfl := ok_inj e; exact .refl _
  case start =>
    split at e
    · split at e
      · obtain ⟨_, -, e⟩ := bind_ok e; obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_proc ..
      · obtain rfl := ok_inj e; exact .refl _
    · simp at e
  case round =>
    split at e
    · obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_proc ..
    · obtain rfl := ok_inj e; exact .refl _
  case handOff =>
    split at e
    · obtain ⟨z, -, e⟩ := bind_ok e
      cases z with
      | none => obtain rfl := ok_inj e; exact .refl _
      | some z => obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_proc ..
    · obtain rfl := ok_inj e; exact .refl _
  case enrol =>
    obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
    simp only [Std.uncurry] at e
    split at e
    · obtain ⟨_, -, e⟩ := bind_ok e; obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_signer ..
    · obtain rfl := ok_inj e; exact .refl _
  case nonce =>
    split at e
    · split at e
      · obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_signer ..
      · obtain rfl := ok_inj e; exact .refl _
    · simp at e
  all_goals
    split at e
    · obtain ⟨_, -, e⟩ := bind_ok e; obtain rfl := ok_inj e; exact stay_signer ..
    · obtain rfl := ok_inj e; exact .refl _

/-- The request is answered, and leads from each state in `A` to one in `B`. -/
def Answers (O : Oracles) (key : Keys c) (F : Fixed c) (ω : Table c.p lock) (a : Ask c) (A B : State c → Prop) : Prop :=
  ∀ st, A st → Plays O key F ω (request a) st fun v st' => answered a v ∧ B st'
theorem Answers.leads {a : Ask c} (h : Answers O key F ω a A B) : Leads O key F ω A B :=
  ⟨[a], fun st ha => (h st ha).bind fun _ _ hv => ⟨⟨hv.1, trivial⟩, hv.2⟩⟩
/-- **One request**, from what its moves give. -/
theorem Answers.one {a : Ask c} (step : Step O key a) (h : ∀ st g, A st → Fine O key F ω st ∧
    Does F ω g (shim O key a st.book) st.record fun y s' => answered a y.1 ∧ ∀ st' : State c, st'.book = y.2.2 → st'.record = s' →
      Fine O key F ω st' → Stay st.code st'.code → Extends st.record s' →
      (y.2.1 ≠ .skip → ∃ X v, @act c key X ω s' y.2.1 a st.code = ok (v, st'.code)) → B st') : Answers O key F ω a A B := by
  refine fun st ha => plays_request (all_host fun g => ?_)
  obtain ⟨⟨good, fine⟩, d⟩ := h st g ha
  refine (Engine.Witness.Goes.can d).mono ?_
  rintro ⟨⟨v, hint, k'⟩, s'⟩ ⟨⟨ans, next⟩, can⟩
  have ex := (Did.reach (under_of_can can) good.reach).2
  rcases step ω _ _ _ _ g v hint k' s' good (under_of_can can) with ⟨rfl, good'⟩ | ⟨ne, O', has, v', x', e, same, good'⟩
  · exact ⟨ans, next ⟨k', s', st.code, st.failed⟩ rfl rfl ⟨good', fine⟩ (.refl _) ex fun n => absurd rfl n⟩
  · unfold rest
    rw [if_neg (by cases hint <;> first | exact absurd rfl ne | simp), all_bind]
    refine (all_of_has has).mono ?_
    rintro _ rfl
    rw [all_pure, some?_ok e]
    have stay := act_stay (X := calls _) e
    cases v' with
    | none => exact ⟨ans, next ⟨k', s', x', st.failed⟩ rfl rfl ⟨good', fine⟩ stay ex fun _ => ⟨_, _, e⟩⟩
    | some u =>
      obtain rfl := same u rfl
      exact ⟨ans, next ⟨k', s', x', _⟩ rfl rfl ⟨good', fun f => f.elim fine fun n => n rfl⟩ stay ex fun _ => ⟨_, _, e⟩⟩
end Refine.GyreHelpedBatch.Play.Witness
