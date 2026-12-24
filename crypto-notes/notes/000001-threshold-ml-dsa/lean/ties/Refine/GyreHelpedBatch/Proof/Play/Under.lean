import Refine.GyreHelpedBatch.Statement.Play.Game
import GyreHelped.Engine.Proof.Basic
/-! # Runs under a table of the private oracles -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

/-- A table of the private oracles. -/
abbrev Tab (c : Scene) := (x : Oracle c.p lock) → Option (Raw x)
abbrev Rec (c : Scene) := Engine.State c.p lock
abbrev Host (c : Scene) := Act c.p lock W.Q W.R
def Tab.Le (T T' : Tab c) : Prop := ∀ x v, T x = some v → T' x = some v
/-- The model's program can give `a` when its oracles answer from the table `T`. -/
def Under {α : Type} (T : Tab c) : Host c α → α → Prop
  | .ret b, a => b = a
  | .draw _ k, a => ∃ b, Under T (k b) a
  | .ask (.inl _) _, _ => False
  | .ask (.inr x) k, a => ∃ v, T x = some v ∧ Under T (k (cook x v)) a
/-- The program finds all that it asks in `T`, and gives `a`. -/
def Has {α : Type} (T : Tab c) (p : Run' c α) (a : α) : Prop := p.serve (keeps Raw.law) T = pure (a, T)
/-- The moves can give `a` and lead from `s` to `s'`. -/
def Did {α : Type} (g : F11) (ω : Table c.p lock) (T : Tab c) (p : Moves c α) (s : Rec c) (a : α) (s' : Rec c) : Prop :=
  Under T (p.serve (answerAt g ω) s) (a, s')
/-- The states that the model's game reaches. -/
abbrev Reach (ω : Table c.p lock) (s : Rec c) : Prop := Reached H GyreHelped.expand slots ω s

variable {α β : Type} {T T' : Tab c} {g : F11} {ω : Table c.p lock} {s s' : Rec c}
theorem under_pure {a b : α} : Under T (pure a : Host c α) b ↔ a = b := Iff.rfl
theorem under_bind {p : Host c α} {f : α → Host c β} {b} : Under T (p >>= f) b ↔ ∃ a, Under T p a ∧ Under T (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | draw l k ih => exact ⟨fun ⟨v, h⟩ => let ⟨a, h1, h2⟩ := (ih v).1 h; ⟨a, ⟨v, h1⟩, h2⟩, fun ⟨a, ⟨v, h1⟩, h2⟩ => ⟨v, (ih v).2 ⟨a, h1, h2⟩⟩⟩
  | ask x k ih => cases x with
    | inl y => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
    | inr x => exact ⟨fun ⟨v, e, h⟩ => let ⟨a, h1, h2⟩ := (ih _).1 h; ⟨a, ⟨v, e, h1⟩, h2⟩,
        fun ⟨a, ⟨v, e, h1⟩, h2⟩ => ⟨v, e, (ih _).2 ⟨a, h1, h2⟩⟩⟩
theorem under_map {p : Host c α} {f : α → β} {b} : Under T (f <$> p) b ↔ ∃ a, Under T p a ∧ f a = b := under_bind (f := fun a => pure (f a))
theorem under_ask {x : Oracle c.p lock} {a} : Under T (ask x : Host c _) a ↔ ∃ v, T x = some v ∧ cook x v = a := Iff.rfl
theorem Under.mono (h : T.Le T') {p : Host c α} {a} (u : Under T p a) : Under T' p a := by
  induction p with
  | ret a => exact u
  | draw l k ih => exact let ⟨v, u⟩ := u; ⟨v, ih v u⟩
  | ask x k ih => cases x with
    | inl y => exact u.elim
    | inr x => exact let ⟨v, e, u⟩ := u; ⟨v, h _ _ e, ih _ u⟩
theorem serve_bind' {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α)
    (k : α → Prog Q R β) (s : σ) : (p >>= k).serve h s = p.serve h s >>= fun r => (k r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b s)
  | ask x f ih =>
    show (h x s).bind _ = ((h x s).bind _).bind _
    have assoc {γ δ ε : Type} (p : Prog Q' R' γ) (f : γ → Prog Q' R' δ) (g : δ → Prog Q' R' ε) :
        (p.bind f).bind g = p.bind fun a => (f a).bind g := by
      induction p with
      | ret a => rfl
      | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
      | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
    rw [assoc]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem did_pure {a b : α} : Did g ω T (pure a) s b s' ↔ a = b ∧ s = s' := by
  show (a, s) = (b, s') ↔ _; simp
theorem did_bind {p : Moves c α} {f : α → Moves c β} {b} :
    Did g ω T (p >>= f) s b s' ↔ ∃ a s₁, Did g ω T p s a s₁ ∧ Did g ω T (f a) s₁ b s' := by
  unfold Did; rw [serve_bind', under_bind]; exact ⟨fun ⟨⟨a, s₁⟩, h⟩ => ⟨a, s₁, h⟩, fun ⟨a, s₁, h⟩ => ⟨(a, s₁), h⟩⟩
theorem did_map {p : Moves c α} {f : α → β} {b} : Did g ω T (f <$> p) s b s' ↔ ∃ a, Did g ω T p s a s' ∧ f a = b :=
  (did_bind (f := fun a => pure (f a))).trans ⟨fun ⟨a, _, h, e⟩ => let ⟨e1, e2⟩ := did_pure.1 e; ⟨a, e2 ▸ h, e1⟩,
    fun ⟨a, h, e⟩ => ⟨a, _, h, did_pure.2 ⟨e, rfl⟩⟩⟩
theorem did_move {mv : Move c.p lock} {v} : Did g ω T (move mv) s v s' ↔ Under T (answerAt g ω mv s) (v, s') := by
  show Under T ((answerAt g ω mv s).bind fun r => .ret (r.1, r.2)) _ ↔ _
  exact under_bind.trans ⟨fun ⟨_, h, e⟩ => (show _ = (v, s') from e) ▸ h, fun h => ⟨_, h, rfl⟩⟩
theorem has_pure {a : α} : Has T (pure a) a := rfl
theorem Has.bind {p : Run' c α} {f : α → Run' c β} {a b} (h : Has T p a) (h' : Has T (f a) b) : Has T (p >>= f) b := by
  unfold Has at *; rw [serve_bind', h]; exact h'
theorem Has.map {p : Run' c α} (f : α → β) {a} (h : Has T p a) : Has T (f <$> p) (f a) := h.bind (f := fun a => pure (f a)) has_pure
theorem has_raw {x : Oracle c.p lock} {v} (h : T x = some v) : Has T (raw x) v := by
  show (keeps Raw.law (.inr x) T).bind _ = _
  simp only [keeps, h]; rfl
theorem Under.possible {p : Host c α} {a} (u : Under T p a) : ¬ Leaves (· ≠ a) p := by
  induction p with
  | ret b => exact fun h => h u
  | draw l k ih => exact fun h => let ⟨v, u⟩ := u; ih v u (h v)
  | ask x k ih => cases x with
    | inl y => exact u.elim
    | inr x => exact fun h => let ⟨_, _, u⟩ := u; ih _ u (h _)
theorem Under.leaves {p : Host c α} {a} {P : α → Prop} (u : Under T p a) (h : Leaves P p) : P a := Leaves.of_possible h u.possible
/-- What the host with a given seed can give, the model's host can give. -/
theorem Under.answer {mv : Move c.p lock} {out} (u : Under T (answerAt g ω mv s) out) :
    Under T (answer H GyreHelped.expand slots ω mv s) out := by
  cases mv with
  | round3 a j psi psi' =>
    simp only [answerAt, answer, answerWith] at u ⊢
    split at u
    · rename_i h1 h2 h3 h4 h5
      simp only [h1, h2, h3, h4, h5]
      split at u
      · rename_i h6
        rw [if_pos h6]
        obtain ⟨mu, u1, u⟩ := under_bind.1 u
        refine under_bind.2 ⟨mu, u1, ?_⟩
        split at u
        · rename_i h7; rw [if_pos h7]; exact ⟨g, u⟩
        · rename_i h7; rw [if_neg h7]; exact u
      · rename_i h6; rw [if_neg h6]; exact u
    · rename_i no
      split
      · rename_i h1 h2 h3 h4 h5; exact (no _ _ _ _ _ _ _ h1 h2 h3 h4 h5).elim
      · exact u
  | _ => exact u
theorem Under.next {mv : Move c.p lock} {v} (u : Under T (answerAt g ω mv s) (v, s')) : Next H GyreHelped.expand slots ω s s' :=
  ⟨mv, v, u.answer.possible⟩
/-- Moves keep the record among the reached states, and only extend it. -/
theorem Did.reach {p : Moves c α} {a} (h : Did g ω T p s a s') (r : Reach ω s) : Reach ω s' ∧ Extends s s' := by
  induction p generalizing s with
  | ret b => obtain ⟨-, rfl⟩ := did_pure.1 h; exact ⟨r, .refl _⟩
  | draw l k ih => exact let ⟨v, h⟩ := h; ih v h r
  | ask mv k ih =>
    obtain ⟨⟨v, s₁⟩, u, h⟩ := under_bind.1 h
    obtain ⟨r', e⟩ := ih v h (r.tail u.next)
    exact ⟨r', (Next.extends _ _ _ _ u.next).trans e⟩
theorem Scene.ok (c : Scene) : c.p.Ok := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2⟩, d⟩ := c.valid
  obtain ⟨e1, e2, e3⟩ := c.few
  refine ⟨⟨b1, b2, ?_, ?_⟩, a1, a2, a3, e1, e2, ?_, by simp, fun h => ⟨(d h).2.1, ?_, e3 h⟩, le_rfl⟩
  · show 2 * (c.h + c.k - 1) < c.M; omega
  · show c.M ≤ 1024; omega
  · intro l hl; obtain rfl := List.mem_singleton.1 hl; exact ⟨b3, show c.l + 2 * c.h ≤ c.M by omega⟩
  · have := (d h).2.2; show c.h = c.T - 1; omega
end Refine.GyreHelpedBatch.Play
