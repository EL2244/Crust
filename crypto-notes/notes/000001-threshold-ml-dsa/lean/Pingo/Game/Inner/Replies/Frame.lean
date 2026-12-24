import Pingo.Game.Inner.Replies.Defs

/-! # Pingo: the calls that do not touch replies, covers or pads -/
noncomputable section
namespace Pingo.Game.Replies
open Classical Finset Function
open Common
open scoped ENNReal
variable {Γ : Family}

/-- The calls that neither read nor write these values. -/
def Plain : Inner Γ → Prop
  | .commit .. | .cells .. | .trySd .. | .gate .. | .reply .. | .opens .. => False
  | _ => True
theorem map_elim {M : Type → Type _} [Functor M] {α β γ : Type} (f : β → γ) (o : Option α) (a : M β) (g : α → M β) :
    f <$> o.elim a g = o.elim (f <$> a) fun x => f <$> g x := by cases o <;> rfl
theorem map_ite {M : Type → Type _} [Functor M] {β γ : Type} (f : β → γ) (p : Prop) [Decidable p] (a b : M β) :
    f <$> (if p then a else b) = if p then f <$> a else f <$> b := by split_ifs <;> rfl
theorem elim_self {α β : Type} (o : Option α) (a : β) : o.elim a (fun _ => a) = a := by cases o <;> rfl
theorem apply_elim {α β γ : Type} (f : β → γ) (o : Option α) (a : β) (g : α → β) :
    f (o.elim a g) = o.elim (f a) fun x => f (g x) := by cases o <;> rfl
section
variable (a : Dig → Serial → Place Γ → Sd) (b : Dig → Serial → Place Γ → Cells) (c : Dig → Place Γ → Place Γ → Option Sd)
def push {X : Type} (r : X × Truth Γ) : X × Truth Γ := (r.1, { r.2 with sd := a, pad := b, cover := c })
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {x : Inner Γ}
theorem truth_fill (hx : Plain x) (s : Truth Γ) :
    truth C key part l x { s with sd := a, pad := b, cover := c } = push a b c <$> truth C key part l x s := by
  cases x <;> simp only [Plain] at hx <;>
    simp only [truth, map_pure, Functor.map_map, map_bind, map_elim, map_ite, apply_elim (push a b c), apply_ite (push a b c),
      apply_dite (push a b c)] <;> rfl
theorem base_fill (hx : Plain x) (s : St Γ) :
    base C key part l x (fill s a b c) = (fun r => (r.1, fill r.2 a b c)) <$> base C key part l x s := by
  have := truth_fill a b c (C := C) (key := key) (part := part) (l := l) hx
    { s.toTruth with tapes := (layoutFor l x).elim s.tapes (s.at C) }
  rw [base, base, Functor.map_map]
  exact (congrArg _ this).trans (Functor.map_map _ _ _)
theorem stage_fill (hx : Plain x) (s : St Γ) :
    stage C key part 3 l x (fill s a b c) = (fun r => (r.1, fill r.2 a b c)) <$> stage C key part 4 l x s := by
  have := base_fill a b c (C := C) (key := key) (part := part) (l := l) hx s
  cases x <;> simp only [Plain] at hx <;> simp only [stage, proves, Nat.reduceLT, if_true, if_false, this, map_pure, map_bind,
    Functor.map_map] <;> rfl
end

/-- The nonce of an attempt. -/
def nonceOf (s : Truth Γ) (pid : Dig) (b k : Serial) (j : Place Γ) : Option Nonce := (s.att pid b k j).map (·.nonce)
/-- The call keeps nonces, apart from that of a new leaf. -/
def Holds (x : Inner Γ) (s s' : Truth Γ) : Prop := ∀ pid b k j,
  if x = .leaf pid b k j then nonceOf s' pid b k j ≠ none else nonceOf s' pid b k j = nonceOf s pid b k j
variable {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {x : Inner Γ}
theorem truth_holds (hx : Plain x) (s : Truth Γ) : Ends (fun r => Holds x s r.2) (truth C key part l x s) := by
  cases x <;> simp only [Plain] at hx <;> simp only [truth]
  case leaf pid b k j =>
    refine .seq _ fun a => .seq _ fun _ => .pure fun p b' k' j' => ?_
    by_cases e : (p, b', k', j') = (pid, b, k, j)
    · cases e; simp [nonceOf, Truth.put]
    · rw [if_neg fun h => e (by cases h; rfl)]; simp only [nonceOf, Truth.put, if_neg e]
  case score pid b k j c =>
    refine .elim (fun _ => .pure fun _ _ _ _ => by simp) fun y hy => .seq _ fun a => .pure fun p b' k' j' => ?_
    obtain ⟨L, -, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    by_cases e : (p, b', k', j') = (pid, b, k, j)
    · cases e; simp [nonceOf, Truth.put, hz]
    · simp only [nonceOf, Truth.put, if_neg e, reduceCtorEq, if_false]
  all_goals
    refine Ends.mono (P := fun r => r.2.att = s.att) ?_ fun r e _ _ _ _ => by simp only [nonceOf, e, reduceCtorEq, if_false]
    repeat' first
      | exact rfl
      | refine Ends.elim (fun _ => ?_) fun _ _ => ?_
      | refine Ends.ite (fun _ => ?_) fun _ => ?_
      | refine Ends.seq _ fun _ => ?_
      | refine Ends.map_all _ fun _ => ?_
      | refine Ends.pure ?_
      | simp only [apply_elim (fun r : _ × Truth Γ => r.2.att), apply_ite (fun r : _ × Truth Γ => r.2.att),
          apply_dite (fun r : _ × Truth Γ => r.2.att), Truth.flag, ite_self, dite_eq_ite, elim_self]
theorem base_holds (hx : Plain x) (s : St Γ) : Ends (fun r => Holds x s.toTruth r.2.toTruth) (base C key part l x s) :=
  .map ((truth_holds hx _).mono fun _ h => h)
theorem stage_holds (hx : Plain x) (s : St Γ) : Ends (fun r => Holds x s.toTruth r.2.toTruth) (stage C key part 4 l x s) := by
  have := base_holds (C := C) (key := key) (part := part) (l := l) hx s
  cases x <;> simp only [Plain] at hx <;> simp only [stage, proves, Nat.reduceLT, if_true, if_false] <;>
    first | exact this | exact .pure fun _ _ _ _ => by simp | exact .seq _ fun _ => .map this
end Pingo.Game.Replies
