import Graupel.Keygen.Joins.Proof.Turns.TokenStep
/-! # Form 0 and tokens: the goals read the log alone, not its seed, and call no oracle for the halves c1 -/
noncomputable section
namespace Graupel.Keygen.Joins.Turning
open Classical Finset Function Common Common.Threshold
open Links.Trim (Near Calm)
open IdealKeygen (Blind seeded)
open Turns Turns.Keys Turns.Keys.Strong
variable {E : Evaluator} {α β : Type}

/-- The call is none for the halves c1. -/
def Mild : Crew.Oracle → Prop | .inl (.halvesSk _) | .inl (.halvesOk _) => False | _ => True
section
variable {Q : Type} {R : Q → Type} {G : Q → Prop} {hash : Bytes → Prog Q R Out} (h : ∀ y, Calm G (hash y))
include h
theorem calm_digest (k m) : Calm G (digest hash k m) := Near.seq (h _) fun _ => Near.seq (h _) fun _ => trivial
theorem calm_recompute (k m s) : Calm G (recompute hash k m s) := Near.seq (calm_digest h ..) fun _ => Near.seq (h _) fun _ => trivial
theorem calm_accepts (ω k m s) : Calm G (accepts hash ω k m s) :=
  Near.seq (Near.seq (calm_recompute h ..) fun _ => Near.seq (h _) fun _ => trivial) fun _ => trivial
end
theorem mild_hash (y) : Calm Mild (call (R := Crew.Oracle.Ans) (Sum.inl (Oracle.H y))) := Near.call trivial
theorem tame_point (A μ S rid x o a) : Calm (Tame 0) (Release.Marks.pointOf (E := E) A μ S rid x o a) := by
  refine Near.seq (Tokens.tame_openAll (fun _ _ => Tokens.tame_oracle (by exact trivial)) ..) fun y => ?_
  cases y with
  | none => trivial
  | some y =>
    exact Near.seq (Near.each fun _ => tame_shake _) fun _ => Near.seq (Near.each fun _ => Near.map (tame_shake _) fun _ => trivial)
      fun _ => trivial
theorem tame_tokenPoint (A μ S rid x o a) : Calm (Tame 0) (Strong.Tokens.pointOf (E := E) A μ S rid x o a) := by
  refine Near.seq (Tokens.tame_openAll (fun _ _ => Tokens.tame_oracle (by exact trivial)) ..) fun y => ?_
  cases y with
  | none => trivial
  | some y =>
    exact Near.seq (Near.each fun _ => tame_shake _) fun _ => Near.seq (Near.each fun _ => Near.map (tame_shake _) fun _ => trivial)
      fun _ => trivial
theorem mild_oracle {N} {z : Oracle} (h : Tame (E := E) N (.oracle z)) : Mild (.inl z) := by
  cases z <;> first | trivial | exact h.2

namespace Crews
variable (F : Crew.Primitives E) (Z : Crew.Sizes) (s : Key) (t : Table) (ev : List (Event (Crew.scheme F Z)))
theorem mild_base {N} (k) (x : Graupel.Call E) (h : Tame N x) : Calm Mild (Crew.primitives F k (.inl x)) := by
  cases x with
  | oracle z => exact ⟨mild_oracle h, fun _ => trivial⟩
  | _ => trivial
theorem reach (b k k') : (Crew.model F Z).Reach ⟨seeded s t, ev⟩ b k k' ↔ (Crew.model F Z).Reach ⟨t, ev⟩ b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
    fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
theorem line (b k k') : (Crew.model F Z).Line ⟨seeded s t, ev⟩ b k k' ↔ (Crew.model F Z).Line ⟨t, ev⟩ b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
    fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
theorem protects : (Crew.model F Z).Protects ⟨seeded s t, ev⟩ = (Crew.model F Z).Protects ⟨t, ev⟩ := by
  funext b h; simp only [Model.Protects, reach]; rfl
variable (st st' : Party → State E) (l : List Release.Entry)
theorem goal_seed (a) : Crew.Pass.goal F Z l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = Crew.Pass.goal F Z l a ⟨⟨t, ev⟩, st', ()⟩ := by
  simp only [Crew.Pass.goal, Model.forged, Model.valid, protects, Crew.Pass.Unsigned, Model.New, line]
  rfl
theorem picked_seed : Zero.picked F Z l ⟨seeded s t, ev⟩ = Zero.picked F Z l ⟨t, ev⟩ := rfl
theorem lists_seed (form a) : Zero.goal F Z form l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = Zero.goal F Z form l a ⟨⟨t, ev⟩, st', ()⟩ := by
  obtain ⟨h, m, L⟩ := a
  cases form
  · simp only [Zero.goal, Zero.byPoints, protects, picked_seed]; rfl
  · simp only [Zero.goal, Zero.oneMore, Model.oneMore, protects]; rfl
theorem goal_mild (a g) : Calm Mild (Crew.Pass.goal F Z l a g) :=
  Near.seq (Near.seq (calm_accepts mild_hash ..) fun _ => trivial) fun _ => trivial
theorem picked_mild (w h m) : Calm Mild (Zero.picked F Z l w h m) := by
  refine near_via (G := Tame 0) (Near.seq (tame_digest ..) fun μ => Near.map (Near.mapM (fun e => ?_) _) fun _ => trivial) (mild_base F _)
  split
  swap; · trivial
  exact calm_elim fun _ => calm_elim fun _ => Near.map (Near.each fun _ => Near.ite (fun _ => tame_point ..) fun _ => trivial) fun _ => trivial
theorem lists_mild (form a g) : Calm Mild (Zero.goal F Z form l a g) := by
  obtain ⟨h, m, L⟩ := a
  cases form
  · exact Near.seq (Near.mapM (fun _ => Near.seq (calm_accepts mild_hash ..) fun _ => Near.seq (calm_recompute mild_hash ..) fun _ => Near.pure trivial) _)
      fun _ => Near.seq (picked_mild ..) fun _ => trivial
  · exact Near.seq (Near.mapM (fun _ => calm_accepts mild_hash ..) _) fun _ => trivial
end Crews

namespace Tokens
variable (F : Turns.Whole.Primitives E) (Z : Turns.Whole.Sizes) (s : Key) (t : Table) (ev : List (Event (Turns.Whole.scheme F Z)))
theorem mild_base {N} (k) (x : Graupel.Call E) (h : Tame N x) : Calm Mild (Turns.Whole.primitives F k (.inl x)) := by
  cases x with
  | oracle z => exact ⟨mild_oracle h, fun _ => trivial⟩
  | _ => trivial
theorem reach (b k k') : (Turns.Whole.model F Z).Reach ⟨seeded s t, ev⟩ b k k' ↔ (Turns.Whole.model F Z).Reach ⟨t, ev⟩ b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a,
    fun u => by induction u with | first => exact .first | next _ a ih => exact .next ih a⟩
theorem line (b k k') : (Turns.Whole.model F Z).Line ⟨seeded s t, ev⟩ b k k' ↔ (Turns.Whole.model F Z).Line ⟨t, ev⟩ b k k' :=
  ⟨fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v,
    fun u => by induction u with | first => exact .first | next _ a m v ih => exact .next ih a m v⟩
theorem protects : (Turns.Whole.model F Z).Protects ⟨seeded s t, ev⟩ = (Turns.Whole.model F Z).Protects ⟨t, ev⟩ := by
  funext b h; simp only [Model.Protects, reach]; rfl
variable (st st' : Party → Turns.Whole.State E) (l : List Turns.Whole.Pass.Entry)
theorem goal_seed (a) : Turns.Whole.Pass.goal F Z l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = Turns.Whole.Pass.goal F Z l a ⟨⟨t, ev⟩, st', ()⟩ := by
  simp only [Turns.Whole.Pass.goal, Model.forged, Model.valid, protects, Model.New, line]
  rfl
theorem picked_seed : Strong.Tokens.picked F Z l ⟨seeded s t, ev⟩ = Strong.Tokens.picked F Z l ⟨t, ev⟩ := rfl
theorem lists_seed (form : Strong.Form) (a) : form.goal F Z l a ⟨⟨seeded s t, ev⟩, st, ()⟩ = form.goal F Z l a ⟨⟨t, ev⟩, st', ()⟩ := by
  obtain ⟨h, m, L⟩ := a
  cases form
  · simp only [Strong.Form.goal, Strong.Tokens.byPoints, protects, picked_seed]; rfl
  · simp only [Strong.Form.goal, Strong.Tokens.oneMore, Model.oneMore, protects]; rfl
theorem goal_mild (a g) : Calm Mild (Turns.Whole.Pass.goal F Z l a g) :=
  Near.seq (Near.seq (calm_accepts mild_hash ..) fun _ => trivial) fun _ => trivial
theorem picked_mild (w h m) : Calm Mild (Strong.Tokens.picked F Z l w h m) := by
  refine near_via (G := Tame 0) (Near.seq (tame_digest ..) fun μ => Near.map (Near.mapM (fun e => ?_) _) fun _ => trivial) (mild_base F _)
  split
  swap; · trivial
  exact calm_elim fun _ => calm_elim fun _ => Near.map (Near.each fun _ => Near.ite (fun _ => tame_tokenPoint ..) fun _ => trivial) fun _ => trivial
theorem lists_mild (form : Strong.Form) (a g) : Calm Mild (form.goal F Z l a g) := by
  obtain ⟨h, m, L⟩ := a
  cases form
  · exact Near.seq (Near.mapM (fun _ => Near.seq (calm_accepts mild_hash ..) fun _ => Near.seq (calm_recompute mild_hash ..) fun _ => Near.pure trivial) _)
      fun _ => Near.seq (picked_mild ..) fun _ => trivial
  · exact Near.seq (Near.mapM (fun _ => calm_accepts mild_hash ..) _) fun _ => trivial
end Tokens
end Graupel.Keygen.Joins.Turning
