import Sylvanite.Proof.Impl.Tokens.EngineRel
import Sylvanite.Proof.Defs.Tokens.DeskCoarse
/-! What desk.rs needs of machine.rs and engine.rs, in any state. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Tok.Desk
open Impl.Tok.Shape Engine

theorem recs : DONE = 0#u8 ∧ KEY = 1#u8 ∧ WALLET = 2#u8 ∧ FAILURES = 3#u8 ∧ SHOW = 0#u8 ∧ REFILL = 1#u8 ∧ FORGET = 3#u8 := by
  unfold DONE KEY WALLET FAILURES SHOW REFILL FORGET; simp

def small : Action → Prop | .Read r | .Swap r .. => r.val < 4 | _ => True
def keyed : At → Action → Prop
  | .KeySwap .., .Swap r .. => r = 1#u8 | .DueSwap _, .Swap .. => True | .KeySwap .., _ | .DueSwap _, _ => False | _, _ => True

/-- Position and action belong together. -/
def Pair (p : At) (a : Action) : Prop := (ended a → p = .Idle) ∧ small a ∧ keyed p a

theorem keep_mem {x : Result (At × Action)} {m : Memory} (h : Post x fun r => Pair r.1 r.2) :
    Post (x >>= fun p => .ok (p, m)) fun r => Pair r.1.1 r.1.2 ∧ r.2.shown = m.shown := .bind fun a e => .ok ⟨h a e, rfl⟩
theorem keep_mem' {x : Result (At × Action)} {m m' : Memory} (e : m'.shown = m.shown) (h : Post x fun r => Pair r.1 r.2) :
    Post (x >>= fun p => .ok (p, m')) fun r => Pair r.1.1 r.1.2 ∧ r.2.shown = m.shown := .bind fun a e' => .ok ⟨h a e', e⟩

theorem step_pair (c m pos ev) : Post (step c m pos ev) fun r => Pair r.1.1 r.1.2 ∧ r.2.shown = m.shown := by
  cases pos <;> unfold step <;> dsimp only
  all_goals repeat' first
    | exact .fail | (refine Post.ok ?_; simp [Pair, small, keyed, ended, recs]; done) | refine keep_mem ?_ | refine keep_mem' rfl ?_
    | unfold machine.fail | unfold machine.finish | unfold machine.due_read | unfold machine.listed | unfold machine.due_swap | unfold machine.take_read | unfold machine.take_swap | unfold machine.forget_read | unfold machine.forget_swap | unfold machine.need_key | unfold machine.have_key | unfold machine.key_get | unfold machine.key_read | unfold machine.key_check | unfold machine.key_old | unfold machine.key_fetched | unfold machine.key_new | unfold machine.key_seal | unfold machine.key_swap | unfold machine.begin_read | unfold machine.begin_swap | unfold machine.refund | unfold machine.refund_read | unfold machine.refund_swap | unfold machine.drawn | unfold machine.blinded | unfold machine.posted | unfold machine.finalized | unfold machine.add_read | unfold machine.add_swap
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

/-- A start: no inner action and no key yet; a visit looks once; forgetting reads the wallet. -/
theorem start_pair (c m op f o t) : Post (start c m op f o t) fun r => Pair r.1.1 r.1.2 ∧ inward r.1.2 = false ∧
    (∀ p, r.1.1 ≠ .DueSwap p) ∧ (op = 0#u8 → (r.2.shown ∨ r.2 = m ∧ ended r.1.2) ∧ (m.shown → r.2.shown ∧ ended r.1.2)) ∧
    (op = 3#u8 → r.1.2 = .Read 2#u8) := by
  unfold start
  simp only [recs]
  repeat' first
    | exact .fail | (refine Post.ok ?_; simp_all [Pair, small, keyed, ended, recs, inward]; done)
    | unfold machine.show | unfold machine.fail | simp only [bind_tc_ok]
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

variable {K St : Type}

/-- What a step of the engine keeps. -/
structure Kept (c : engine.Client K St) (d : Bool) (r : Action × engine.Client K St) : Prop where
  pair : Pair r.2.at r.1
  cfg : r.2.config = c.config
  shown : r.2.memory.shown = c.memory.shown
  drawn : r.2.engine.drawn = d

theorem resume_kept (c : engine.Client K St) (ev now) : Post (engine.resume c ev now) (Kept c c.engine.drawn) := by
  have a : Post (engine.step c ev) (Kept c c.engine.drawn) := by
    unfold engine.step
    refine .bind fun ⟨⟨p, a⟩, m⟩ e => ?_
    have := step_pair _ _ _ _ _ e
    simp only [uncurry, Impl.Tok.Engine.val_enter]
    exact .ok ⟨this.1, rfl, this.2, by dsimp only; split <;> rfl⟩
  unfold engine.resume
  refine .bind fun ⟨x, c'⟩ e => .bind fun b _ => ?_
  have := a _ e
  split
  · refine .bind fun b _ => ?_
    split
    · rw [Impl.Tok.Engine.val_enter]
      exact .ok ⟨by simp [Pair, small, keyed], this.cfg, this.shown, this.drawn⟩
    · exact .ok this
  · exact .ok this

variable {T Sk E : Type} (I : sylvanite_core.scheme.Scheme T K St Sk E) [sylvanite_core.Hasher]

omit [sylvanite_core.Hasher] in
theorem blind_drawn (e a b x) : Post (engine.blind I e a b x) fun r => r.2.drawn = e.drawn := by
  unfold engine.blind
  repeat' first
    | exact .fail | exact .ok rfl | unfold engine.failed | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem perform_drawn (e a x) : Post (engine.perform I e a x) fun r => r.2.drawn = e.drawn := by
  cases a <;> unfold engine.perform <;> dsimp only
  case Blind => exact .bind fun _ h => .bind fun _ _ => .bind fun _ _ => .ok (blind_drawn I _ _ _ _ _ h)
  all_goals repeat' first
    | exact .fail | exact .ok rfl | unfold engine.validate | unfold engine.load | unfold engine.finalize | unfold engine.failed
    | refine .bind fun _ _ => ?_ | split | dsimp only | simp only [uncurry]

theorem inner_kept (c : engine.Client K St) (a x now) : Post (engine.inner I c a x now) (Kept c (c.engine.drawn || asks a)) := by
  unfold engine.inner
  refine .bind fun c' e => .bind fun ⟨g, ev⟩ e' => ?_
  have h : c'.config = c.config ∧ c'.memory = c.memory ∧ c'.engine.drawn = (c.engine.drawn || asks a) := by
    cases a <;> (obtain rfl := Result.ok_injective e; simp [asks])
  have d : g.drawn = c'.engine.drawn := by
    revert e'
    refine (?_ : Post _ fun r : _ × Event => r.1.drawn = c'.engine.drawn) (g, ev)
    cases x
    · exact .bind fun _ h => by cases Result.ok_injective h; exact .ok rfl
    · exact .bind fun _ h => .ok (perform_drawn I _ _ _ _ h)
  exact (resume_kept { c' with engine := g } ev now).mono fun r k => ⟨k.pair, k.cfg.trans h.1, h.2.1 ▸ k.shown, k.drawn.trans (d.trans h.2.2)⟩

/-- The object acts at a start as a new one. -/
def Base (c₀ c : engine.Client K St) : Prop := c.config = c₀.config ∧ c.memory = c₀.memory ∧ c.engine = c₀.engine

omit [sylvanite_core.Hasher] in
theorem Base.begin {c₀ c : engine.Client K St} (h : Base c₀ c) (op f o t) : engine.begin c op f o t = engine.begin c₀ op f o t := by
  simp only [engine.begin, Impl.Tok.Engine.val_enter, h.1, h.2.1, h.2.2]

/-- As made by engine::new. -/
def New (c : engine.Client K St) : Prop := c.memory.shown = false ∧ c.at = .Idle ∧
  c.engine = { c.engine with states := .new _, next := 0#usize, drawn := false }

omit [sylvanite_core.Hasher] in
theorem begin_facts (c : engine.Client K St) (op f o t) : Post (engine.begin c op f o t) fun r =>
    Pair r.2.at r.1 ∧ r.2.config = c.config ∧ r.2.engine.drawn = false ∧ inward r.1 = false ∧ (∀ p, r.2.at ≠ .DueSwap p) ∧
    (op = 0#u8 → (New c → r.2.memory.shown ∨ Base c r.2 ∧ ended r.1) ∧ (c.memory.shown → r.2.memory.shown ∧ ended r.1)) ∧
    (op = 3#u8 → r.1 = .Read 2#u8) := by
  unfold engine.begin engine.clear
  simp only [bind_tc_ok]
  refine .bind fun ⟨⟨p, a⟩, m⟩ e => ?_
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := start_pair _ _ _ _ _ _ _ e
  simp only [uncurry, Impl.Tok.Engine.val_enter]
  refine .ok ⟨h₁, rfl, by dsimp only; split <;> rfl, h₂, h₃, fun x => ⟨fun n => (h₄ x).1.imp_right fun y => ⟨⟨rfl, y.1, ?_⟩, y.2⟩, (h₄ x).2⟩, h₅⟩
  dsimp only
  rw [n.2.2]; split <;> rfl

end Sylvanite.Tok.Desk
