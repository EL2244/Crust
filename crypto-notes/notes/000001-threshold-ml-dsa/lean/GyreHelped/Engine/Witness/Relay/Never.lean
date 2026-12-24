import GyreHelped.Engine.Witness.Relay.Must
import GyreHelped.Engine.Proof.Leaves
/-! # Replies on every path

`Never φ q s` says that on every path of the adversary's program `q` from the state `s` no move gets a reply that `φ` marks. The
program `watch φ q` runs `q` and notes whether some move got such a reply. If `Never φ q s` holds, it notes none (`Smooth.watch`); and if `q`
makes a move of some kind on every path (`Makes`), it notes one under every host that gives each such move a marked reply
(`watch_marked`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Luck

variable {p : Setup} {L : Layer.LockField} {α β : Type}

/-- A mark on replies. -/
abbrev ReplyMark (p : Setup) (L : Layer.LockField) := (mv : Move p L) → mv.Reply → Bool

variable (O : Fix p L) (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (ω : Table p L) in
/-- On every path of the program from the state, on the answers `O` and on all draws inside their supports, no move gets a reply
that `φ` marks. -/
def Never (φ : ReplyMark p L) : Prg p L α → State p L → Prop
  | .ret _, _ => True
  | .draw l k, s => ∀ x ∈ l.support, Never φ (k x) s
  | .ask mv k, s => Goes O (answer H E sl ω mv s) fun y => φ mv y.1 = false ∧ Never φ (k y.1) y.2
/-- Runs a program, and notes whether some move got a reply that `φ` marks. -/
def watch (φ : ReplyMark p L) (q : Prg p L α) : Prg p L (α × Bool) :=
  q.serve (fun mv b => (fun y => (y, b || φ mv y)) <$> move mv) false
/-- On every path, whatever the draws and replies, the program makes a move that `o` marks. -/
def Makes (o : Move p L → Bool) : Prg p L α → Prop
  | .ret _ => False
  | .draw _ k => ∀ x, Makes o (k x)
  | .ask mv k => o mv = true ∨ ∀ y, Makes o (k y)

variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L} {φ : ReplyMark p L}

theorem goes_true (q : Inner p L α) : Goes O q fun _ => True := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact fun x _ => ih x
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _]
theorem Goes.and {q : Inner p L α} {Φ Ψ : α → Prop} (h : Goes O q Φ) (h' : Goes O q Ψ) : Goes O q fun a => Φ a ∧ Ψ a := by
  induction q with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask z k ih => rcases z with e | z; exacts [e.elim, ih _ h h']
theorem must_true (q : Prg p L α) (s : State p L) : Must O H E sl ω q s fun _ _ => True := by
  induction q generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun x _ => ih x s
  | ask mv k ih => exact (goes_true _).mono fun y _ => ih _ _
theorem Must.and {q : Prg p L α} {s : State p L} {Φ Ψ : α → State p L → Prop} (h : Must O H E sl ω q s Φ)
    (h' : Must O H E sl ω q s Ψ) : Must O H E sl ω q s fun a s' => Φ a s' ∧ Ψ a s' := by
  induction q generalizing s with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask mv k ih => exact (Goes.and h h').mono fun y hy => ih _ hy.1 hy.2

theorem Never.bind {q : Prg p L α} {f : α → Prg p L β} {s : State p L} (h : Never O H E sl ω φ q s)
    (h' : Must O H E sl ω q s fun a s' => Never O H E sl ω φ (f a) s') : Never O H E sl ω φ (q >>= f) s := by
  induction q generalizing s with
  | ret a => exact h'
  | draw l k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask mv k ih => exact (Goes.and h h').mono fun y hy => ⟨hy.1.1, ih _ hy.1.2 hy.2⟩
theorem never_of_calls {o : Move p L → Bool} (ho : ∀ mv y, o mv = false → φ mv y = false) {q : Prg p L α} (h : q.Calls o 0)
    (s : State p L) : Never O H E sl ω φ q s := by
  induction q generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun x _ => ih x (h x) s
  | ask mv k ih =>
    have hx : o mv = false := by have := h.1; cases ho : o mv <;> simp_all
    exact (goes_true _).mono fun y _ => ⟨ho mv _ hx, ih _ (by simpa [hx] using h.2 y.1) _⟩

variable (O H E sl ω φ) in
/-- A value of the program that meets `χ` shows that its moves got no marked reply. -/
def Shows (q : Prg p L α) (χ : α → Prop) : Prop := ∀ s, Must O H E sl ω q s (fun a _ => χ a) → Never O H E sl ω φ q s
theorem shows_pure (a : α) (χ : α → Prop) : Shows O H E sl ω φ (pure a) χ := fun _ _ => trivial
theorem shows_move (mv : Move p L) {χ : mv.Reply → Prop} (h : ∀ y, χ y → φ mv y = false) : Shows O H E sl ω φ (move mv) χ :=
  fun _ hm => Goes.mono hm fun y hy => ⟨h y.1 hy, trivial⟩
theorem Shows.ite {c : Prop} [Decidable c] {q q' : Prg p L α} {χ : α → Prop} (h : c → Shows O H E sl ω φ q χ)
    (h' : ¬ c → Shows O H E sl ω φ q' χ) : Shows O H E sl ω φ (if c then q else q') χ := by
  split_ifs with hc
  exacts [h hc, h' hc]
theorem never_each {n : ℕ} {f : Fin n → Prg p L α} {χ : Fin n → α → Prop} (h : ∀ i, Shows O H E sl ω φ (f i) (χ i))
    {s : State p L} (hm : Must O H E sl ω (each n f) s fun v _ => ∀ i, χ i (v i)) : Never O H E sl ω φ (each n f) s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    have hm' := must_bind.1 hm
    refine Never.bind (h 0 s (hm'.mono fun a s₁ h₁ => ?_)) (hm'.mono fun a s₁ h₁ => Never.bind
      (ih (χ := fun i => χ i.succ) (fun i => h i.succ) ((must_bind.1 h₁).mono fun v _ hv i => hv i.succ))
      ((must_true _ _).mono fun _ _ _ => trivial))
    obtain ⟨v, _, hv⟩ := (must_bind.1 h₁).some
    exact hv 0

variable (O H E sl ω φ) in
/-- `Must` and `Never` at once. -/
def Smooth (q : Prg p L α) (s : State p L) (Φ : α → State p L → Prop) : Prop := Must O H E sl ω q s Φ ∧ Never O H E sl ω φ q s
theorem Smooth.bind {q : Prg p L α} {f : α → Prg p L β} {s : State p L} {Ψ : α → State p L → Prop} {Φ : β → State p L → Prop}
    (h : Smooth O H E sl ω φ q s Ψ) (h' : ∀ a s', Ψ a s' → Smooth O H E sl ω φ (f a) s' Φ) : Smooth O H E sl ω φ (q >>= f) s Φ :=
  ⟨h.1.bind fun a s' hs => (h' a s' hs).1, h.2.bind (h.1.mono fun a s' hs => (h' a s' hs).2)⟩
theorem Smooth.mono {q : Prg p L α} {s : State p L} {Φ Ψ : α → State p L → Prop} (h : Smooth O H E sl ω φ q s Φ)
    (i : ∀ a s', Φ a s' → Ψ a s') : Smooth O H E sl ω φ q s Ψ := ⟨h.1.mono i, h.2⟩
theorem smooth_pure {a : α} {s : State p L} {Φ : α → State p L → Prop} (h : Φ a s) : Smooth O H E sl ω φ (pure a) s Φ := ⟨h, trivial⟩

/-- **A watch notes nothing** if no move gets a marked reply. -/
theorem Smooth.watch {q : Prg p L α} {s : State p L} {Φ : α → State p L → Prop} (h : Smooth O H E sl ω φ q s Φ) :
    Must O H E sl ω (watch φ q) s fun y s' => Φ y.1 s' ∧ y.2 = false := by
  obtain ⟨h, h'⟩ := h
  unfold Witness.watch
  induction q generalizing s with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun x hx => ih x (h x hx) (h' x hx)
  | ask mv k ih =>
    refine (Goes.and h h').mono fun y hy => ?_
    show Must O H E sl ω ((k y.1).serve _ (false || φ mv y.1)) y.2 _
    rw [hy.2.1]
    exact ih y.1 hy.1 hy.2.2
/-- A watch makes the moves of the program that it runs. -/
theorem watch_calls {o : Move p L → Bool} {q : Prg p L α} {n : ℕ} (h : q.Calls o n) : (watch φ q).Calls o n := by
  unfold watch
  generalize false = b
  induction q generalizing b n with
  | ret a => trivial
  | draw l k ih => exact fun x => ih x (h x) b
  | ask mv k ih => exact ⟨h.1, fun y => ih y (h.2 y) _⟩

/-! ## Moves on every path -/

variable {o : Move p L → Bool}
theorem Makes.left {q : Prg p L α} (h : Makes o q) (f : α → Prg p L β) : Makes o (q >>= f) := by
  induction q with
  | ret a => exact h.elim
  | draw l k ih => exact fun x => ih x (h x)
  | ask mv k ih => exact h.imp_right fun h y => ih y (h y)
theorem makes_right (q : Prg p L α) {f : α → Prg p L β} (h : ∀ a, Makes o (f a)) : Makes o (q >>= f) := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask mv k ih => exact .inr ih
theorem makes_move {mv : Move p L} (h : o mv = true) : Makes o (move mv) := .inl h
theorem makes_each {n : ℕ} {f : Fin n → Prg p L α} (i : Fin n) (h : Makes o (f i)) : Makes o (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (fun h => Makes.left h _) (fun i h => makes_right _ fun _ => Makes.left (ih i h) _) i h

/-- **A watch notes a mark** under every host that gives a marked reply to each move of a kind that the program makes on every path. -/
theorem watch_marked {Q σ : Type} {R : Q → Type} (host : (mv : Move p L) → σ → Prog Q R (mv.Reply × σ))
    (hh : ∀ mv z, o mv = true → Leaves (fun y => φ mv y.1 = true) (host mv z)) {q : Prg p L α} (h : Makes o q) (z : σ) :
    Leaves (fun y => y.1.2 = true) ((watch φ q).serve host z) := by
  have stay (q : Prg p L α) (z : σ) : Leaves (fun y => y.1.2 = true)
      ((q.serve (fun mv b => (fun y => (y, b || φ mv y)) <$> move mv) true).serve host z) := by
    induction q generalizing z with
    | ret a => rfl
    | draw l k ih => exact fun x => ih x z
    | ask mv k ih => exact leaves_bind_all (host mv z) fun y => ih y.1 y.2
  unfold watch
  generalize false = b
  induction q generalizing b z with
  | ret a => exact h.elim
  | draw l k ih => exact fun x => ih x (h x) z b
  | ask mv k ih =>
    rcases h with h | h
    · refine leaves_bind (leaves_mono (hh mv z h) fun y hy => ?_)
      show Leaves _ (((k y.1).serve _ (b || φ mv y.1)).serve host y.2)
      rw [hy, Bool.or_true]
      exact stay (k y.1) y.2
    · exact leaves_bind_all (host mv z) fun y => ih y.1 (h y.1) y.2 _
end GyreHelped.Engine.Witness
