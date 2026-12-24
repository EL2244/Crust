import MoulinMajority.Sealed.Adaptive.Moves.Same.Statement
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Values
/-! # Two programs that run side by side -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {α α' β β' ι σ Q Q' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {W : Z → Type} {W' : Z' → Type}

/-- The value of a program whose calls are answered by h from a state, and the state that it leaves. -/
def ev (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw q k, s => ev h (k q.support_nonempty.some) s
  | .ask x k, s => ev h (k (h x s).1) (h x s).2
theorem ev_pure (h : (x : Q) → σ → R x × σ) (a : α) (s) : ev h (pure a : Prog Q R α) s = (a, s) := rfl
theorem ev_bind (h : (x : Q) → σ → R x × σ) (p : Prog Q R α) (f : α → Prog Q R β) (s) : ev h (p >>= f) s = ev h (f (ev h p s).1) (ev h p s).2 := by
  show ev h (p.bind f) s = _
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask x k ih => exact ih _ _
theorem ev_map (h : (x : Q) → σ → R x × σ) (f : α → β) (p : Prog Q R α) (s) : ev h (f <$> p) s = (f (ev h p s).1, (ev h p s).2) := ev_bind h p _ s
/-- Answers on two sides, and a relation between their states. -/
structure Sides (R : Q → Type) (R' : Q' → Type) where
  (σ σ' : Type) (h : (x : Q) → σ → R x × σ) (h' : (x : Q') → σ' → R' x × σ') (I : σ → σ' → Prop)
/-- From related states p' gives the translation of what p gives, and the states stay related. -/
structure Follows (E : Sides R R') (f : α → α') (p : Prog Q R α) (p' : Prog Q' R' α') : Prop where
  out : ∀ s s', E.I s s' → (ev E.h' p' s').1 = f (ev E.h p s).1 ∧ E.I (ev E.h p s).2 (ev E.h' p' s').2
namespace Follows
variable {E : Sides R R'} {f : β → β'} {g : α → α'}
theorem pure {a b} (h : f a = b) : Follows E f (Pure.pure a) (Pure.pure b) := ⟨fun _ _ i => ⟨h.symm, i⟩⟩
theorem bind {p p'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} (hp : Follows E g p p') (hk : ∀ a, Follows E f (k a) (k' (g a))) :
    Follows E f (p >>= k) (p' >>= k') := ⟨fun s s' i => by
  rw [ev_bind, ev_bind, (hp.1 s s' i).1]; exact (hk _).1 _ _ (hp.1 s s' i).2⟩
theorem next {p p' : _} {k : α → Prog Q R β} {k' : α → Prog Q' R' β'} (hp : Follows E id p p') (hk : ∀ a, Follows E f (k a) (k' a)) :
    Follows E f (p >>= k) (p' >>= k') := hp.bind hk
theorem map {p p'} {k : α → β} {k' : α' → β'} (hp : Follows E g p p') (hk : ∀ a, f (k a) = k' (g a)) : Follows E f (k <$> p) (k' <$> p') :=
  hp.bind fun a => pure (hk a)
theorem ite {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' s s'} (h : c ↔ c') (hp : c → Follows E f p p') (hs : ¬ c → Follows E f s s') :
    Follows E f (if c then p else s) (if c' then p' else s') := by
  by_cases e : c
  · rw [if_pos e, if_pos (h.1 e)]; exact hp e
  · rw [if_neg e, if_neg fun x => e (h.2 x)]; exact hs e
theorem fork {c c' : Prop} {_ : Decidable c} {_ : Decidable c'} {p p' s s'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} (h : c ↔ c')
    (hp : Follows E g p p') (hs : Follows E g s s') (hk : ∀ a, Follows E f (k a) (k' (g a))) :
    Follows E f (if c then p >>= k else s >>= k) (if c' then p' >>= k' else s' >>= k') := ite h (fun _ => hp.bind hk) fun _ => hs.bind hk
theorem each {n : ℕ} {p : Fin n → Prog Q R α} {p' : Fin n → Prog Q' R' α'} (h : ∀ j, Follows E g (p j) (p' j)) :
    Follows E (fun v j => g (v j)) (each n p) (each n p') := by
  induction n with
  | zero => exact pure (funext fun j => j.elim0)
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => pure (funext fun j => by cases j using Fin.cases <;> rfl)
theorem mapM {p : ι → Prog Q R α} {p' : ι → Prog Q' R' α} (h : ∀ j, Follows E id (p j) (p' j)) (l : List ι) : Follows E id (l.mapM p) (l.mapM p') := by
  induction l with
  | nil => exact pure rfl
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure rfl
/-- Translated calls that are answered by programs that follow one another. -/
theorem via {z : Z → Z'} {w : ∀ x, W' (z x) → W x} {p p'} (hp : Carries z w f p p') {h : (x : Z) → Prog Q R (W x)} {h' : (x : Z') → Prog Q' R' (W' x)}
    (hh : ∀ x, Follows E id (h x) (w x <$> h' (z x))) : Follows E f (p.via h) (p'.via h') := by
  rw [hp.1]; clear hp
  induction p with
  | ret a => exact pure rfl
  | draw d k ih => exact ⟨fun s s' i => (ih _).1 s s' i⟩
  | ask x k ih =>
    have := (hh x).bind (f := f) (k := fun y => (k y).via h) (k' := fun y => (carried z w f (k y)).via h') ih
    rwa [bind_map_left] at this
/-- The result may be translated back, or up again. -/
theorem back {p p'} (hp : Follows E f p p') {u : β' → β} (h : ∀ b, u (f b) = b) : Follows E id p (u <$> p') := by
  have := hp.map (f := id) (k := id) (k' := u) fun b => (h b).symm
  rwa [id_map] at this
theorem forth {p p'} {u : β' → β} (hp : Follows E id p (u <$> p')) (h : ∀ b, f (u b) = b) : Follows E f p p' := ⟨fun s s' i => by
  have := hp.1 s s' i
  rw [ev_map] at this
  exact ⟨(h _).symm.trans (congrArg f this.1), this.2⟩⟩
end Follows

/-! ## What a process asks and is given -/
variable {G : Setup} {C : Finset (Party G)} (ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig)
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Wish.up : MoulinMajority.Sealed.OnBytes.Moves.Wish (G.static C) → Wish G
  | .old κ x => .old (upRing ν κ) x.up | .cts c => .cts ⟨c.of, c.i, c.t.up, c.bytes⟩ | .send s t j => .send s t.up j
  | .flow j h rid out R => .flow j (h.map (upHandle ν)) rid out R | .wide s th => .wide s th | .context parts ρ ρ' => .context parts ρ ρ'
def downWish : (x : MoulinMajority.Sealed.OnBytes.Moves.Wish (G.static C)) → (x.up ν).Ans → x.Ans
  | .old _ x, y => downWant x y | .flow .., y => fun u => y u.up | .context .., y => fun k => nth y (k + 2) | .cts _, y | .send .., y | .wide .., y => y
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Given.up : MoulinMajority.Sealed.OnBytes.Moves.Given (G.static C) → Given G | .layer x => .layer x.up | .greet u c l y => .greet u c l.up y
def _root_.MoulinMajority.Sealed.OnBytes.Moves.Order.up : MoulinMajority.Sealed.OnBytes.Moves.Order (G.static C) → Order G
  | .start p t s parts => .start p t.up s parts | .copy p p' => .copy p p' | .give p x => .give p x.up | .feed p y => .feed p y.up
def upInput : Command (oldTypes C Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Order (G.static C) → Command (types G Unit) ⊕ Order G := Sum.map upCommand (·.up)
/-- The formats match field by field. -/
structure GearsMatch (D : MoulinMajority.Sealed.OnBytes.Moves.Wire (G.static C)) (W : Gear G) : Prop where
  wire : WiresMatch D.toWire W.toWire
  shape : ∀ parts ρ ρ', W.shape parts ρ ρ' = (D.shape parts ρ ρ').map fun x => (x.1.up, x.2)
  cts : ∀ t, W.cts t.up = D.cts t
/-- Answers to the wishes of both machines. -/
abbrev Wishes (C : Finset (Party G)) := Sides (MoulinMajority.Sealed.OnBytes.Moves.Wish.Ans (G := G.static C)) (Wish.Ans (G := G))
/-- All wishes but the hash of a task get the same answers. -/
def Tied (E : Wishes C) : Prop := ∀ x, (∀ parts ρ ρ', x ≠ .context parts ρ ρ') → Follows E id (MoulinMajority.Sealed.OnBytes.Moves.wish x) (downWish ν x <$> wish (x.up ν))
/-- ν gives the hash that a key run on this task reads. -/
def Knows (E : Wishes C) (t : MoulinMajority.Task (G.static C)) (parts : List Bytes) : Prop := ¬ (t matches .batch ..) →
  Follows E (fun v => ν ⟨v, t.committee, MoulinMajority.Sealed.OnBytes.Moves.target t⟩) (MoulinMajority.Sealed.OnBytes.Moves.contextOf t parts) (contextOf t.up parts)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
