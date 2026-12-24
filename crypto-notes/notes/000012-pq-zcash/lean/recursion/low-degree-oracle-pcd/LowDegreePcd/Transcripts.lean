import LowDegreePcd.ChargingLemma
/-! Transcripts, partial words and partial tables. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle

/-- a transcript prefix that ends with a prover message; C = coins of inner rounds -/
inductive Pre (α C : Type*) where
  | start (m : α) : Pre α C
  | next (p : Pre α C) (ρ : C) (m : α) : Pre α C

namespace Pre
variable {α β C : Type*}
def top : Pre α C → α | start m => m | next _ _ m => m
def first : Pre α C → α | start m => m | next p _ _ => p.first
def map (g : α → β) : Pre α C → Pre β C
  | start m => start (g m) | next p ρ m => next (p.map g) ρ (g m)
/-- same shape, same coins, related messages -/
inductive Rel (r : α → β → Prop) : Pre α C → Pre β C → Prop
  | start {a b} : r a b → Rel r (start a) (start b)
  | next {p q ρ a b} : Rel r p q → r a b → Rel r (next p ρ a) (next q ρ b)
/-- prefix order -/
inductive Le : Pre α C → Pre α C → Prop
  | refl (p) : Le p p
  | step {p q} (ρ m) : Le p q → Le p (next q ρ m)
end Pre

/-- a partial word: positions are paths over the slot alphabet A; none = erased -/
abbrev Word (A Sym : Type*) := List A → Option Sym
def Word.Sub {A Sym : Type*} (u v : Word A Sym) : Prop := ∀ p s, u p = some s → v p = some s

/-- no earlier coin of the prefix was bad -/
inductive Clean1 {α C : Type*} (Bad : Pre α C → C → Prop) : Pre α C → Prop
  | start (m) : Clean1 Bad (.start m)
  | next {p} (ρ m) : Clean1 Bad p → ¬ Bad p ρ → Clean1 Bad (.next p ρ m)

abbrev Db (W Y : Type*) := W → Option Y
def Db.Sub {W Y : Type*} (q q' : Db W Y) : Prop := ∀ w y, q w = some y → q' w = some y

lemma Pre.first_map {α β C} (g : α → β) (p : Pre α C) : (p.map g).first = g p.first := by
  induction p with
  | start => rfl
  | next _ _ _ ih => exact ih
lemma Pre.Rel.first {α β C} {r : α → β → Prop} {p : Pre α C} {q} (h : Pre.Rel r p q) : r p.first q.first := by
  induction h with
  | start a => exact a
  | next _ _ ih => exact ih
end LowDegreeOracle
