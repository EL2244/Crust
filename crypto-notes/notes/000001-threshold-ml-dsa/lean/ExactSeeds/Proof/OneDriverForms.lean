import ExactSeeds.Proof.OneDriver
import Common.Tools.Calls
/-! # A driver that draws nothing is a strategy

A refused call changes nothing, so a driver that draws nothing either returns or makes the one kind of call that its stage
allows. The form of a run follows stage by stage, from the last stage back to the first. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Online
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_ret)
open scoped BigOperators ENNReal

variable {α δ : Type} {S : Setting}

/-- The host of a driver. -/
abbrev hostOf (S : Setting) (core : PlainCore δ) :=
  host (Q₀ := Empty) (R₀ := fun _ => Unit) (R := fun _ => Unit) S (fun y => call y) core
/-- The result and the last state of a driver that starts in the state `st`. -/
def runFrom (S : Setting) (core : PlainCore δ) (P : Driver α) (st : State δ) : PMF (α × State δ) :=
  law (P.serve (hostOf S core) st)
theorem runFrom_ret (core : PlainCore δ) (a : α) (st : State δ) : runFrom S core (.ret a) st = PMF.pure (a, st) := law_ret _
theorem runFrom_ask (core : PlainCore δ) (x : Ask) (k : Ask.Reply x → Driver α) (st : State δ) :
    runFrom S core (.ask (.inr x) k) st = (law (hostOf S core (.inr x) st)).bind fun r => runFrom S core (k r.1) r.2 :=
  law_bind (hostOf S core (.inr x) st) fun r => (k r.1).serve (hostOf S core) r.2

/-- The answer to a refused call. -/
def refusal : (x : Ask) → Ask.Reply x
  | .attempt _ => none | .spoil _ => none | .top .. => none | .low .. => none | .nonce .. => none
  | .window .. => none | .release _ => none

/-- A driver that draws nothing returns, or makes a call of the class `T`, in each state that refuses all other calls. -/
theorem skip (S : Setting) (T : Ask → Prop) (n : ℕ) (P : Driver α) (hd : NoDraw P) (hn : P.Starts n) :
    ∃ P' : Driver α, NoDraw P' ∧ P'.Starts n ∧ ((∃ a, P' = .ret a) ∨ ∃ x k, T x ∧ P' = .ask (.inr x) k) ∧
      ∀ (δ : Type) (core : PlainCore δ) (st : State δ), (∀ x, ¬ T x → hostOf S core (.inr x) st = pure (refusal x, st)) →
        runFrom S core P st = runFrom S core P' st := by
  induction P generalizing n with
  | ret a => exact ⟨_, hd, hn, .inl ⟨a, rfl⟩, fun _ _ _ _ => rfl⟩
  | draw p k _ => exact hd.elim
  | ask x k ih =>
    rcases x with x | x
    · exact x.elim
    by_cases hx : T x
    · exact ⟨_, hd, hn, .inr ⟨x, k, hx, rfl⟩, fun _ _ _ _ => rfl⟩
    obtain ⟨P', h1, h2, h3, h4⟩ := ih (refusal x) n (hd _) (Prog.Calls.mono (hn.2 _) (Nat.sub_le _ _))
    refine ⟨P', h1, h2, h3, fun δ core st h => ?_⟩
    rw [runFrom_ask, h x hx, law_pure, PMF.pure_bind]
    exact h4 δ core st h

/-- The calls that are not refused when the only attempt is at the stage `t`. -/
def Acts (f : ℕ) (t : Stage) (x : Ask) : Prop :=
  x.isAttempt = true ∨ (t = .ready ∧ x = .spoil 0) ∨ (t = .ready ∧ ∃ m, x = .top 0 m) ∨ (t = .topped ∧ ∃ l, x = .low 0 l) ∨
    (∃ c l, t = .low c ∧ x = .nonce 0 l) ∨
    (∃ c, ∃ n : Vec 6 ℤ, t = .nonce true c ∧ (∀ k, 0 ≤ n k ∧ n k ≤ f * 1023) ∧ x = .window 0 n) ∨ (t = .opened true ∧ x = .release 0)

theorem refused_of (core : PlainCore δ) (h : δ) (t : Stage) (m : Bytes) (log : Log) (x : Ask) (hx : ¬ Acts S.f t x) :
    hostOf S core (.inr x) ⟨[⟨h, t, m⟩], log⟩ = pure (refusal x, ⟨[⟨h, t, m⟩], log⟩) := by
  simp only [Acts, not_or, not_and, not_exists] at hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hx
  rcases x with c | a | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, n⟩ | a
  · exact (h0 rfl).elim
  all_goals rcases a with _ | a
  any_goals rfl
  · cases t <;> first | rfl | exact (h1 rfl rfl).elim
  · cases t <;> first | rfl | exact (h2 rfl _ rfl).elim
  · cases t <;> first | rfl | exact (h3 rfl _ rfl).elim
  · cases t <;> first | rfl | exact (h4 _ _ rfl rfl).elim
  · rcases t with _ | _ | _ | ⟨_ | _, c⟩ | _ | _
    case nonce.true =>
      simp only [hostOf, host, List.getElem?_cons_zero]
      rw [if_neg fun hn => h5 c n rfl hn rfl]
      rfl
    all_goals rfl
  · rcases t with _ | _ | _ | _ | (_ | _) | _
    any_goals rfl
    exact (h6 rfl rfl).elim

/-- One step of a driver that starts no further attempt. -/
theorem step (S : Setting) (t : Stage) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    (∃ a, ∀ (δ : Type) (core : PlainCore δ) h m log, runFrom S core P ⟨[⟨h, t, m⟩], log⟩ = PMF.pure (a, ⟨[⟨h, t, m⟩], log⟩)) ∨
    ∃ (x : Ask) (k : Ask.Reply x → Driver α), Acts S.f t x ∧ x.isAttempt = false ∧ (∀ r, NoDraw (k r) ∧ (k r).Starts 0) ∧
      ∀ (δ : Type) (core : PlainCore δ) h m log, runFrom S core P ⟨[⟨h, t, m⟩], log⟩ =
        (law (hostOf S core (.inr x) ⟨[⟨h, t, m⟩], log⟩)).bind fun r => runFrom S core (k r.1) r.2 := by
  obtain ⟨P', h1, h2, h3, h4⟩ := skip S (Acts S.f t) 0 P hd hn
  rcases h3 with ⟨a, rfl⟩ | ⟨x, k, hx, rfl⟩
  · exact .inl ⟨a, fun δ core h m log => (h4 δ core _ (refused_of core h t m log)).trans (runFrom_ret ..)⟩
  · refine .inr ⟨x, k, hx, ?_, fun r => ⟨h1 r, Prog.Calls.mono (h2.2 r) (Nat.sub_le _ _)⟩,
      fun δ core h m log => (h4 δ core _ (refused_of core h t m log)).trans (runFrom_ask ..)⟩
    have : x.isAttempt.toNat ≤ 0 := h2.1
    cases e : x.isAttempt
    · rfl
    · rw [e] at this; cases this

/-- How a driver ends from a given point on. -/
structure Last (α : Type) where (takes : Prop) (stage : Stage) (out : Option Sig → α)
/-- The result and the last state. -/
def Last.state (E : Last α) (release : δ → Option Sig) (h : δ) (m : Bytes) (log : Log) : α × State δ :=
  let sig := if E.takes then release h else none
  (E.out sig, ⟨[⟨h, E.stage, m⟩], (sig.elim [] fun σ => [(m, some σ)]) ++ log⟩)
/-- A stop at the stage `t` with the result `a`. -/
def Last.stop (t : Stage) (a : α) : Last α := ⟨False, t, fun _ => a⟩
theorem Last.stop_state (t : Stage) (a : α) (release : δ → Option Sig) (h : δ) (m : Bytes) (log : Log) :
    (Last.stop t a).state release h m log = (a, ⟨[⟨h, t, m⟩], log⟩) := by
  simp [Last.state, Last.stop]

theorem at_closed (S : Setting) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    ∃ a, ∀ (δ : Type) (core : PlainCore δ) h m log,
      runFrom S core P ⟨[⟨h, .closed, m⟩], log⟩ = PMF.pure (a, ⟨[⟨h, .closed, m⟩], log⟩) := by
  rcases step S .closed P hd hn with h | ⟨x, k, hx, ha, -, -⟩
  · exact h
  · simp [Acts, ha] at hx

theorem at_opened (S : Setting) (c : Bool) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    ∃ E : Last α, (E.takes → c = true) ∧ ∀ (δ : Type) (core : PlainCore δ) h m log,
      runFrom S core P ⟨[⟨h, .opened c, m⟩], log⟩ = PMF.pure (E.state core.release h m log) := by
  rcases step S (.opened c) P hd hn with ⟨a, h⟩ | ⟨x, k, hx, ha, hk, h⟩
  · exact ⟨.stop _ a, False.elim, fun δ core h' m log => by rw [h, Last.stop_state]⟩
  · obtain ⟨rfl, rfl⟩ : c = true ∧ x = .release 0 := by simpa [Acts, ha] using hx
    choose out hout using fun o : Option Sig => at_closed S (k (some o)) (hk _).1 (hk _).2
    refine ⟨⟨True, .closed, out⟩, fun _ => rfl, fun δ core h' m log => ?_⟩
    rw [h]
    show (LowerBounds.Exact.law (pure _)).bind _ = _
    rw [law_pure, PMF.pure_bind]
    simp only [Last.state, if_true]
    exact hout _ δ core h' m _

theorem at_nonce (S : Setting) (c c' : Bool) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    ∃ (n : Vec 6 ℤ) (E : Vec 6 ℤ × Option Band → Last α), (∀ k, 0 ≤ n k ∧ n k ≤ S.f * 1023) ∧
      (∀ v, (E v).takes → c = true ∧ c' = true) ∧ ∀ (δ : Type) (core : PlainCore δ) h m log,
      runFrom S core P ⟨[⟨h, .nonce c c', m⟩], log⟩ = (law (if c then core.window h c' n else pure (0, none))).bind fun v =>
        PMF.pure ((E v).state core.release h m log) := by
  rcases step S (.nonce c c') P hd hn with ⟨a, h⟩ | ⟨x, k, hx, ha, hk, h⟩
  · refine ⟨0, fun _ => .stop (.nonce c c') a, fun _ => ⟨le_rfl, by positivity⟩, fun _ => False.elim,
      fun δ core h' m log => ?_⟩
    simp only [h, Last.stop_state, PMF.bind_const]
  · obtain ⟨rfl, n, hr, rfl⟩ : c = true ∧ ∃ n : Vec 6 ℤ, (∀ k, 0 ≤ n k ∧ n k ≤ S.f * 1023) ∧ x = .window 0 n := by
      rcases hx with e | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, n, e, hr, hx⟩ | ⟨e, -⟩
      · rw [ha] at e; cases e
      any_goals cases e
      exact ⟨rfl, n, hr, hx⟩
    choose E hE hrun using fun v => at_opened S c' (k (some v)) (hk _).1 (hk _).2
    refine ⟨n, E, hr, fun v hv => ⟨rfl, hE v hv⟩, fun δ core h' m log => ?_⟩
    have e : hostOf S core (.inr (.window 0 n)) ⟨[⟨h', .nonce true c', m⟩], log⟩ =
        core.window h' c' n >>= fun v => pure (some v, ⟨[⟨h', .opened c', m⟩], log⟩) := by
      simp only [hostOf, host, List.getElem?_cons_zero]
      rw [if_pos hr]
      rfl
    rw [h, e, law_bind, PMF.bind_bind, if_pos rfl]
    refine congrArg _ (funext fun v => ?_)
    rw [law_pure, PMF.pure_bind]
    exact hrun v δ core h' m log

theorem at_low (S : Setting) (c : Bool) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    ∃ (l : Option Chal) (n : Option (Leak 5) → Vec 6 ℤ) (E : Option (Leak 5) → Vec 6 ℤ × Option Band → Last α),
      (∀ o k, 0 ≤ n o k ∧ n o k ≤ S.f * 1023) ∧ (∀ o v, (E o v).takes → c = true ∧ o = none) ∧
      ∀ (δ : Type) (core : PlainCore δ) h m log, runFrom S core P ⟨[⟨h, .low c, m⟩], log⟩ =
        (law (core.nonce h c l)).bind fun o => (law (if c then core.window h o.isNone (n o) else pure (0, none))).bind fun v =>
          PMF.pure ((E o v).state core.release h m log) := by
  rcases step S (.low c) P hd hn with ⟨a, h⟩ | ⟨x, k, hx, ha, hk, h⟩
  · refine ⟨none, 0, fun _ _ => .stop (.low c) a, fun _ _ => ⟨le_rfl, by positivity⟩, fun _ _ => False.elim,
      fun δ core h' m log => ?_⟩
    simp only [h, Last.stop_state, PMF.bind_const]
  · obtain ⟨l, rfl⟩ : ∃ l, x = .nonce 0 l := by simpa [Acts, ha] using hx
    choose n E hr hE hrun using fun o : Option (Leak 5) => at_nonce S c o.isNone (k (some o)) (hk _).1 (hk _).2
    refine ⟨l, n, E, hr, fun o v hv => ⟨(hE o v hv).1, Option.isNone_iff_eq_none.1 (hE o v hv).2⟩,
      fun δ core h' m log => ?_⟩
    have e : hostOf S core (.inr (.nonce 0 l)) ⟨[⟨h', .low c, m⟩], log⟩ =
        core.nonce h' c l >>= fun o => pure (some o, ⟨[⟨h', .nonce c o.isNone, m⟩], log⟩) := rfl
    rw [h, e, law_bind, PMF.bind_bind]
    refine congrArg _ (funext fun o => ?_)
    rw [law_pure, PMF.pure_bind]
    exact hrun o δ core h' m log

theorem at_topped (S : Setting) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    ∃ (l : Option Chal) (l' : Option (Leak 6) → Option Chal) (n : Option (Leak 5) → Vec 6 ℤ)
      (E : Option (Leak 6) → Option (Leak 5) → Vec 6 ℤ × Option Band → Last α),
      (∀ o k, 0 ≤ n o k ∧ n o k ≤ S.f * 1023) ∧ (∀ o o' v, (E o o' v).takes → o = none ∧ o' = none) ∧
      ∀ (δ : Type) (core : PlainCore δ) h m log, runFrom S core P ⟨[⟨h, .topped, m⟩], log⟩ =
        (law (core.low h l)).bind fun o => (law (core.nonce h o.isNone (l' o))).bind fun o' =>
          (law (if o = none then core.window h o'.isNone (n o') else pure (0, none))).bind fun v =>
            PMF.pure ((E o o' v).state core.release h m log) := by
  rcases step S .topped P hd hn with ⟨a, h⟩ | ⟨x, k, hx, ha, hk, h⟩
  · refine ⟨none, fun _ => none, 0, fun _ _ _ => .stop .topped a, fun _ _ => ⟨le_rfl, by positivity⟩,
      fun _ _ _ => False.elim, fun δ core h' m log => ?_⟩
    simp only [h, Last.stop_state, PMF.bind_const]
  · obtain ⟨l, rfl⟩ : ∃ l, x = .low 0 l := by simpa [Acts, ha] using hx
    choose l' n E hr hE hrun using fun o : Option (Leak 6) => at_low S o.isNone (k (some o)) (hk _).1 (hk _).2
    refine ⟨l, l', n none, E, hr none, fun o o' v hv => ⟨Option.isNone_iff_eq_none.1 (hE o o' v hv).1, (hE o o' v hv).2⟩,
      fun δ core h' m log => ?_⟩
    have e : hostOf S core (.inr (.low 0 l)) ⟨[⟨h', .topped, m⟩], log⟩ =
        core.low h' l >>= fun o => pure (some o, ⟨[⟨h', .low o.isNone, m⟩], log⟩) := rfl
    rw [h, e, law_bind, PMF.bind_bind]
    refine congrArg _ (funext fun o => ?_)
    rw [law_pure, PMF.pure_bind]
    refine (hrun o δ core h' m log).trans ?_
    cases o
    · simp only [Option.isNone_none, if_true]
    · simp only [Option.isNone_some, Bool.false_eq_true, if_false, reduceCtorEq]

theorem at_ready (S : Setting) (P : Driver α) (hd : NoDraw P) (hn : P.Starts 0) :
    (∃ a, ∀ (δ : Type) (core : PlainCore δ) h,
      runFrom S core P ⟨[⟨h, .ready, []⟩], []⟩ = PMF.pure (a, ⟨[⟨h, .ready, []⟩], []⟩)) ∨
    (∃ k : Vec 5 ℤ → α, ∀ (δ : Type) (core : PlainCore δ) h, runFrom S core P ⟨[⟨h, .ready, []⟩], []⟩ =
      (law (core.spoil h)).map fun y => (k y, ⟨[⟨h, .closed, []⟩], []⟩)) ∨
    ∃ (σ : Strategy S.f) (E : Ending α), ∀ (δ : Type) (core : PlainCore δ) h, runFrom S core P ⟨[⟨h, .ready, []⟩], []⟩ =
      (law (core.top h σ.msg)).bind fun x => (law (σ.after core x.1 x.2)).bind fun v =>
        PMF.pure (E.last σ.msg core.release (v, x.2)) := by
  rcases step S .ready P hd hn with ⟨a, h⟩ | ⟨x, k, hx, ha, hk, h⟩
  · exact .inl ⟨a, fun δ core h' => h δ core h' [] []⟩
  obtain rfl | ⟨msg, rfl⟩ : x = .spoil 0 ∨ ∃ m, x = .top 0 m := by simpa [Acts, ha] using hx
  · choose out hout using fun y : Vec 5 ℤ => at_closed S (k (some y)) (hk _).1 (hk _).2
    refine .inr (.inl ⟨out, fun δ core h' => ?_⟩)
    have e : hostOf S core (.inr (.spoil 0)) ⟨[⟨h', .ready, []⟩], []⟩ =
        core.spoil h' >>= fun y => pure (some y, ⟨[⟨h', .closed, []⟩], []⟩) := rfl
    rw [h, e, law_bind, PMF.bind_bind, ← LowerBounds.Exact.bind_pure']
    refine congrArg _ (funext fun y => ?_)
    rw [law_pure, PMF.pure_bind]
    exact hout y δ core h' [] []
  · choose l l' n E hr hE hrun using fun w1 : Tops => at_topped S (k (some w1)) (hk _).1 (hk _).2
    refine .inr (.inr ⟨⟨msg, l, l', n, hr⟩, ⟨fun v => (E v.1 v.2.1 v.2.2.1 v.2.2.2).takes, fun v hv => hE _ _ _ _ hv,
      fun v => (E v.1 v.2.1 v.2.2.1 v.2.2.2).stage, fun v => (E v.1 v.2.1 v.2.2.1 v.2.2.2).out⟩, fun δ core h' => ?_⟩)
    have e : hostOf S core (.inr (.top 0 msg)) ⟨[⟨h', .ready, []⟩], []⟩ =
        core.top h' msg >>= fun x => pure (some x.1, ⟨[⟨x.2, .topped, msg⟩], [(msg, none)]⟩) := rfl
    rw [h, e, law_bind, PMF.bind_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [law_pure, PMF.pure_bind]
    refine (hrun x.1 δ core x.2 msg _).trans ?_
    simp only [Strategy.after, law_bind, PMF.bind_bind]
    refine congrArg _ (funext fun o => congrArg _ (funext fun o' => ?_))
    split_ifs <;> simp only [law_bind, law_pure, PMF.bind_bind, PMF.pure_bind] <;> rfl

theorem refused_at_start (core : PlainCore δ) (x : Ask) (hx : x ≠ .attempt none) :
    hostOf S core (.inr x) ⟨[], []⟩ = pure (refusal x, ⟨[], []⟩) := by
  rcases x with (_ | a) | a | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, n⟩ | a
  · exact (hx rfl).elim
  all_goals rfl

theorem forms : Forms := by
  intro S α P hd hn
  obtain ⟨P', h1, h2, h3, h4⟩ := skip S (· = .attempt none) 1 P hd hn
  have h5 (δ : Type) (core : PlainCore δ) : run S core P = runFrom S core P' ⟨[], []⟩ := h4 δ core _ (refused_at_start core)
  rcases h3 with ⟨a, rfl⟩ | ⟨x, k, rfl, rfl⟩
  · exact .inl ⟨a, fun δ core => (h5 δ core).trans (runFrom_ret ..)⟩
  have h6 (δ : Type) (core : PlainCore δ) : run S core P =
      (law (core.make 0 none)).bind fun h => runFrom S core (k (some ())) ⟨[⟨h, .ready, []⟩], []⟩ := by
    have e : hostOf S core (.inr (.attempt none)) ⟨[], []⟩ =
        core.make 0 none >>= fun h => pure (some (), ⟨[⟨h, .ready, []⟩], []⟩) := rfl
    rw [h5, runFrom_ask, e, law_bind, PMF.bind_bind]
    refine congrArg _ (funext fun h => ?_)
    rw [law_pure, PMF.pure_bind]
  rcases at_ready S (k (some ())) (h1 _) (h2.2 _) with ⟨a, h⟩ | ⟨out, h⟩ | ⟨σ, E, h⟩
  · refine .inr (.inl ⟨a, fun δ core => ?_⟩)
    rw [h6, ← LowerBounds.Exact.bind_pure']
    exact congrArg _ (funext fun h' => h δ core h')
  · refine .inr (.inr (.inl ⟨out, fun δ core => ?_⟩))
    rw [h6]
    exact congrArg _ (funext fun h' => h δ core h')
  · refine .inr (.inr (.inr ⟨σ, E, fun δ core => ?_⟩))
    rw [h6, ← LowerBounds.Exact.bind_pure']
    simp only [h, Strategy.play, law_bind, law_pure, PMF.bind_bind, PMF.pure_bind]
end ExactSeeds.Proof.One
