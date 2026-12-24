import Sylvanite.Proof.Impl.Tokens.IndRealStep
import Sylvanite.Proof.Impl.Tokens.Engine
/-! One call of engine.rs, seen from the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Client Impl Impl.Tok Impl.Tok.Cl Hide Shade Tok.Engine Impl.Tok.Engine

variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E}

/-- What holds of an object with the settings `c` and the wallet `cur`. -/
structure Upright (c : accept.Config) (cur : Bytes) (x : engine.Client K St) (todo : Option machine.Action) : Prop where
  cfg : x.config = c
  live : ∀ a ∈ todo, (atV x.at).Inv (cfgV c) ∧ ∃ a', actionV a = a'.bytes ∧ a'.ends = false ∧
    Sane (cfgV c) cur (atV x.at) a' ∧ Open (memV x.memory, atV x.at, a')

def rest' (a : machine.Action) : Option machine.Action := if ended a then none else some a

theorem ended_eq {r : machine.Action} {a : Act} (h : actionV r = a.bytes) : ended r = a.ends := by
  cases r <;> cases a <;> first | rfl | cases h
theorem ended_redact (a) : ended (redact a) = ended a := by
  cases a <;> first | rfl | (simp only [redact]; split <;> rfl)
/-- The result of a call whose model is `y`. -/
structure Went (c : accept.Config) (cur : Bytes) (y : BNext) (began : U64) (r : machine.Action) (x : engine.Client K St) : Prop where
  fine : Upright c cur x (rest' r)
  shows : Shows y (redact r)
  mem : memV x.memory = y.1
  began : x.began = began
  pos : ended r = false → atV x.at = y.2.1 ∧ actionV r = y.2.2.bytes
  swap : ended r = false → swapOf r = writes (erA y.2.2)

variable {c : accept.Config} {cur : Bytes} {x : engine.Client K St}

theorem went_enter {y : BNext} {pos a m} (h : x.config = c)
    (s : Cl.Sim c (pos, a) m y) (sane : Sane (cfgV c) cur y.2.1 y.2.2) (o : Open y) (hm : x.memory = m) :
    ∃ x', engine.enter x pos a = .ok (a, x') ∧ Went c cur y x.began a x' ∧ x'.engine.drawn = x.engine.drawn := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := s
  dsimp only at s₁ s₂ s₃
  refine ⟨_, val_enter .., ⟨⟨h, fun b hb => ?_⟩, ⟨a, s₃, .inl rfl⟩, hm ▸ s₁, rfl,
    fun _ => ⟨s₂, s₃⟩, fun _ => swap_view s₃ sane⟩, by dsimp only; split <;> rfl⟩
  simp only [rest', Option.mem_def, Option.ite_none_left_eq_some, Option.some.injEq] at hb
  obtain ⟨e, rfl⟩ := hb
  refine ⟨s₂ ▸ s₄, y.2.2, s₃, by simpa [ended_eq s₃] using e, s₂ ▸ sane, ?_⟩
  dsimp only; rw [hm, s₁, s₂]; exact o

theorem went_begin (hc : ConfigOk (cfgV c)) {t} (h : Upright c cur x t) (op f o now) : ∃ r x', engine.begin x op f o now = .ok (r, x') ∧
    Went c cur (start (cfgV c) (memV x.memory) op.val (bytesV f.val) (bytesV o.val) now.val) now r x' := by
  obtain ⟨⟨⟨pos, a⟩, m⟩, e, s⟩ := WP.spec_imp_exists (start_spec c hc x.memory op f o now)
  obtain ⟨x', e', w, -⟩ := went_enter (cur := cur) (x := { x with
    memory := m, began := now, engine := { x.engine with states := .new St, next := 0#usize, drawn := false } })
    h.cfg s (sane_start hc ..) (open_start ..) rfl
  obtain rfl := h.cfg
  exact ⟨a, x', by simp [engine.begin, engine.clear, e, e'], w⟩

theorem went_resume (hc : ConfigOk (cfgV c)) {a} (h : Upright c cur x (some a)) (ev now)
    (d : ∀ a', actionV a = a'.bytes → Sane (cfgV c) cur (atV x.at) a' → Open (memV x.memory, atV x.at, a') →
      a'.ends = false → ∀ next, Shows (step (cfgV c) (memV x.memory) (atV x.at) ((eventV ev).typed (atV x.at))) next →
        Due (cfgV c) cur a' ((eventV ev).typed (atV x.at))) :
    ∃ r x', engine.resume x ev now = .ok (r, x') ∧
      Went c cur (step (cfgV c) (memV x.memory) (atV x.at) ((eventV ev).typed (atV x.at))) x.began r x' := by
  obtain ⟨inv, a', e₁, e₂, sane, op⟩ := h.live a rfl
  obtain ⟨⟨⟨pos, r⟩, m⟩, e, s⟩ := WP.spec_imp_exists (step_spec c hc x.memory x.at ev inv)
  obtain ⟨x', e', w, dr⟩ := went_enter (cur := cur) (x := { x with memory := m, «at» := .Idle }) h.cfg s
    (sane_step hc sane (d _ e₁ sane op e₂ _ ⟨r, s.2.2.1, .inl rfl⟩)) (open_step ..) rfl
  obtain rfl := h.cfg
  rw [resume_eq, step_eq, e]
  simp only [bind_tc_ok, e']
  split
  · rename_i z
    exact ⟨_, _, val_enter .., ⟨w.fine.cfg, nofun⟩, ⟨r, s.2.2.1, .inr ⟨rfl, _, z.2⟩⟩, w.mem, w.began, nofun, nofun⟩
  · exact ⟨r, x', rfl, w⟩

variable [sylvanite_core.Hasher]

/-- `inner` panics, or goes on with an event of the form that the action has. -/
theorem inner_gave {a} (h : Upright c cur x (some a)) {n} (hn : val (engine.coins I x a) = some (some n)) (r ev fault now)
    (z : Option Cl.V) (hz : if fault.isSome ∧ draws a then z = none else ∃ v ∈ z, v.length = n.val) :
    val (engine.inner I x a z now) = none ∨ ∃ e ev', engine.inner I x a z now = engine.resume { x with engine := e } ev' now ∧
      e.secret = x.engine.secret ∧ Gave r ev fault ev' a := by
  split at hz
  · subst hz
    rename_i fl
    have := fl.2
    cases a <;> first | cases this | skip
    · exact .inr ⟨{ x.engine with drawn := true, error := .Rng }, failed,
        by simp [engine.inner, engine.failed, failed], rfl, by simp [Gave, fl.1]⟩
    · exact .inr ⟨{ x.engine with error := .Rng }, failed, by simp [engine.inner, engine.failed, failed], rfl, .inl rfl⟩
  obtain ⟨v, rfl, hv⟩ := hz
  rename_i fl
  let e0 := { x.engine with drawn := x.engine.drawn || asks a }
  have inn : engine.inner I x a (some v) now = engine.perform I e0 a v >>= fun y =>
      engine.resume { x with engine := y.2 } y.1 now := by
    cases a <;> simp [engine.inner, e0, asks] <;> exact congrArg _ (funext fun _ => by simp [uncurry])
  suffices Shape.Post (engine.perform I e0 a v) fun y => y.2.secret = x.engine.secret ∧ Gave r ev fault y.1 a by
    rw [inn, val_bind]
    rcases e : val (engine.perform I e0 a v) with _ | y
    · exact .inl rfl
    · rw [val_some] at e; exact .inr ⟨y.2, y.1, by rw [e, bind_tc_ok], this _ e⟩
  cases a <;> simp only [engine.coins, val_ok, reduceCtorEq, Option.some.injEq] at hn
  case Random => subst hn; exact .ok ⟨rfl, (if_neg fun z => fl ⟨z, rfl⟩).mpr ⟨v, hv, rfl⟩⟩
  case Blind xs tag =>
    have : Shape.Post (engine.blind I e0 xs tag.deref v.deref) fun y =>
        y.2.secret = x.engine.secret ∧ Gave r ev fault y.1 (.Blind xs tag) := by
      simp only [engine.blind, engine.failed, Gave, failed]
      repeat' first
        | exact .ok ⟨rfl, .inl rfl⟩ | exact .ok ⟨rfl, .inr ⟨fun z => fl ⟨z, rfl⟩, _, rfl⟩⟩
        | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]
    simp only [engine.perform]
    refine .bind fun y hy => ?_
    have := this _ hy
    repeat' first | exact .ok this | refine .bind fun _ _ => ?_ | dsimp only | simp only [uncurry] | split
  all_goals
    simp only [engine.perform, engine.validate, engine.load, engine.blind, engine.finalize, engine.failed, Gave, failed]
    repeat' first
      | exact .ok ⟨rfl, _, rfl⟩ | exact .ok ⟨rfl, .inr rfl⟩ | exact .ok ⟨rfl, .inl rfl⟩ | exact .ok ⟨rfl, .inr ⟨_, rfl⟩⟩
      | exact .ok ⟨rfl, .inr ⟨fun z => fl ⟨z, rfl⟩, _, rfl⟩⟩ | exact .fail
      | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

omit [sylvanite_core.Hasher] in
theorem outer_gave {a} (hn : val (engine.coins I x a) = some none) (r ev fault) : Gave r ev fault (outer r ev fault a).1 a := by
  cases a <;> first | rfl | (simp only [engine.coins, val_ok, reduceCtorEq, Option.some.injEq] at hn; done) | skip
  simp only [engine.coins] at hn
  split at hn <;> simp [val_ok, val_bind, Option.bind_eq_some_iff] at hn

end Sylvanite.Tok.Ind
