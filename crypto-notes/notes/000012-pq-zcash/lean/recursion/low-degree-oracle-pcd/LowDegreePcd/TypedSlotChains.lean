import LowDegreePcd.Transcripts
/-! Typed slots: reading trees and chains from a partial table. -/
open Classical
noncomputable section
namespace LowDegreeOracle
inductive Kind | first | abs | other

/-- W = cube points; a slot is named by the type of the point whose digest it holds. -/
structure Fmt1 (W Ty Sym Y Dig : Type*) [PartialOrder Ty] where
  τ : Y → Dig
  ty : W → Ty
  slot : W → Ty → Option Dig
  slot_lt : ∀ w t σ, slot w t = some σ → t < ty w
  data : W → Sym
  kind : W → Kind
  /-- the slot that holds the chain value -/
  lk : W → Ty

namespace Fmt1
variable {W Ty Sym Y Dig : Type*} [PartialOrder Ty] (M : Fmt1 W Ty Sym Y Dig)
def Inv (q : Db W Y) (t : Ty) (σ : Dig) (w : W) : Prop := M.ty w = t ∧ ∃ y, q w = some y ∧ M.τ y = σ
def Child (q : Db W Y) (w : W) (t : Ty) (w' : W) : Prop := ∃ σ, M.slot w t = some σ ∧ M.Inv q t σ w'
inductive Reach (q : Db W Y) : W → List Ty → W → Prop
  | nil (w) : Reach q w [] w
  | cons {w a w1 p w'} : M.Child q w a w1 → Reach q w1 p w' → Reach q w (a :: p) w'
def Under (q : Db W Y) (m : Word Ty Sym) (w : W) : Prop :=
  ∀ p s, m p = some s → ∃ w', M.Reach q w p w' ∧ M.data w' = s
def read (q : Db W Y) (w : W) : Word Ty Sym := fun p =>
  if h : ∃ w', M.Reach q w p w' then some (M.data h.choose) else none
/-- a filled slot has at most one preimage of its type -/
def NoColl (q : Db W Y) : Prop := ∀ t σ w w' w0, M.slot w0 t = some σ → M.Inv q t σ w → M.Inv q t σ w' → w = w'
/-- x has value y and x' holds its digest in the chain slot -/
def Link (q : Db W Y) (x : W) (y : Y) (x' : W) : Prop :=
  q x = some y ∧ M.lk x' = M.ty x ∧ M.slot x' (M.ty x) = some (M.τ y)

variable {M} {q q0 : Db W Y}
lemma Inv.mono (h : q0.Sub q) {t σ w} : M.Inv q0 t σ w → M.Inv q t σ w :=
  fun ⟨e, y, a, b⟩ => ⟨e, y, h _ _ a, b⟩
lemma Child.mono (h : q0.Sub q) {w a w'} : M.Child q0 w a w' → M.Child q w a w' :=
  fun ⟨σ, a, b⟩ => ⟨σ, a, b.mono h⟩
lemma Reach.mono (h : q0.Sub q) {w p w'} (r : M.Reach q0 w p w') : M.Reach q w p w' := by
  induction r with
  | nil => exact .nil _
  | cons c _ ih => exact .cons (c.mono h) ih
lemma Under.mono (h : q0.Sub q) {m w} (u : M.Under q0 m w) : M.Under q m w :=
  fun p s x => let ⟨w', a, b⟩ := u p s x; ⟨w', a.mono h, b⟩
lemma Link.mono (h : q0.Sub q) {x y x'} : M.Link q0 x y x' → M.Link q x y x' :=
  fun ⟨a, b⟩ => ⟨h _ _ a, b⟩
lemma Link.child {x y x'} (l : M.Link q x y x') : M.Child q x' (M.ty x) x := ⟨_, l.2.2, rfl, y, l.1, rfl⟩
lemma Reach.append {w p w1 p' w'} (r : M.Reach q w p w1) (r' : M.Reach q w1 p' w') :
    M.Reach q w (p ++ p') w' := by
  induction r with
  | nil => exact r'
  | cons c _ ih => exact .cons c (ih r')
lemma Child.uniq (nc : M.NoColl q) {w t w1 w2} (c : M.Child q w t w1) (c' : M.Child q w t w2) : w1 = w2 := by
  obtain ⟨σ, a, b⟩ := c
  obtain ⟨σ', a', b'⟩ := c'
  rw [a] at a'; cases a'
  exact nc _ _ _ _ _ a b b'
lemma Reach.uniq (nc : M.NoColl q) {w p w1 w2} (r : M.Reach q w p w1) (r' : M.Reach q w p w2) : w1 = w2 := by
  induction r with
  | nil => cases r'; rfl
  | cons c _ ih =>
    cases r' with
    | cons c' r' => cases c.uniq nc c'; exact ih r'
lemma read_eq (nc : M.NoColl q) {w p w'} (r : M.Reach q w p w') : M.read q w p = some (M.data w') := by
  have h : ∃ w', M.Reach q w p w' := ⟨w', r⟩
  unfold read; rw [dif_pos h, h.choose_spec.uniq nc r]
lemma Under.sub (nc : M.NoColl q) {m w} (u : M.Under q m w) : m.Sub (M.read q w) := by
  intro p s h
  obtain ⟨w', a, rfl⟩ := u p s h
  exact read_eq nc a
lemma Link.uniq (nc : M.NoColl q) {x y x' y' a} (l : M.Link q x y a) (l' : M.Link q x' y' a) :
    x = x' ∧ y = y' := by
  have e : M.ty x = M.ty x' := l.2.1.symm.trans l'.2.1
  obtain rfl := l.child.uniq nc (e ▸ l'.child)
  exact ⟨rfl, Option.some.inj (l.1.symm.trans l'.1)⟩

structure Settled (M : Fmt1 W Ty Sym Y Dig) (q0 q : Db W Y) (X : W → Prop) : Prop where
  sub : q0.Sub q
  dom : ∀ w y, q0 w = some y → X w
  stay : ∀ w a w', X w → M.Child q w a w' → M.Child q0 w a w'
variable {X : W → Prop}
lemma Settled.reach (z : Settled M q0 q X) {w p w'} (r : M.Reach q w p w') (hw : X w) :
    M.Reach q0 w p w' := by
  induction r with
  | nil => exact .nil _
  | cons c _ ih =>
    have c0 := z.stay _ _ _ hw c
    obtain ⟨_, _, _, y, hy, _⟩ := id c0
    exact .cons c0 (ih (z.dom _ _ hy))
lemma Settled.read (z : Settled M q0 q X) {w} (hw : X w) : M.read q0 w = M.read q w := by
  funext p
  have : M.Reach q0 w p = M.Reach q w p := by
    funext w'; exact propext ⟨fun r => r.mono z.sub, fun r => z.reach r hw⟩
  unfold Fmt1.read; simp only [this]
lemma Settled.link (z : Settled M q0 q X) {x y a} (l : M.Link q x y a) (ha : X a) : M.Link q0 x y a := by
  obtain ⟨_, _, _, y', hy, _⟩ := z.stay _ _ _ ha l.child
  refine ⟨?_, l.2⟩
  rw [hy, ← z.sub _ _ hy, l.1]
lemma rel_sub (nc : M.NoColl q) {C} {p' : Pre (Word Ty Sym) C} {sk} (r : Pre.Rel (M.Under q) p' sk) :
    Pre.Rel Word.Sub p' (sk.map (M.read q)) := by
  induction r with
  | start u => exact .start (u.sub nc)
  | next _ u ih => exact .next ih (u.sub nc)
lemma rel_mono (h : q0.Sub q) {C} {p' : Pre (Word Ty Sym) C} {sk} (r : Pre.Rel (M.Under q0) p' sk) :
    Pre.Rel (M.Under q) p' sk := by
  induction r with
  | start u => exact .start (u.mono h)
  | next _ u ih => exact .next ih (u.mono h)
end Fmt1
end LowDegreeOracle
