import NistP.Small.Served.Witness
import NistP.Small.Across.Stand
/-! # Functions outside that are stuck unless they are handed numbers -/
namespace NistP.Small.Across
variable [Paces]
open Isa NistP.Edge NistP.Edge.Sym
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

/-- The runs that the crossing serves -/
def reach (D : Dump) : List ℕ := Paces.beyond ++ D.numbers
theorem reach_of {i} (h : i ∈ D.numbers) : i ∈ reach D := List.mem_append_right _ h

/-- The run that a name stands for, and whether it gives the results or what is left. -/
def whichOf (D : Dump) (name : String) : Option (ℕ × Bool) :=
  ((reach D).flatMap fun i => [(i, true), (i, false)]).find? fun x => name == if x.2 then (machineSum D x.1 0).name else (leftSum D x.1 0).name
def namedOf (D : Dump) : Bool := (reach D).all fun i => whichOf D (machineSum D i 0).name == some (i, true) && whichOf D (leftSum D i 0).name == some (i, false)

theorem namedOf_all (D : Dump) : namedOf D = true := by
  have first {α : Type} {p : α → Bool} {y : α} : ∀ {l : List α}, y ∈ l → (∀ x, p x = true ↔ x = y) → l.find? p = some y := fun {l} h e => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, h, (e y).2 rfl⟩)
    rw [hx, (e x).1 (List.find?_some hx)]
  have ne (a b : String) : "fastp_machine" ++ a ≠ "fastp_left" ++ b := fun h => by
    have := congrArg (·.toList[6]?) h
    simp [String.toList_append] at this
  have ne (a b) := eq_false (ne a b)
  have ne' (a b : String) : ("fastp_left" ++ a = "fastp_machine" ++ b) = False := by rw [eq_comm (a := _ ++ a), ne]
  refine List.all_eq_true.2 fun i hi => Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (first (by simpa using hi) ?_), beq_iff_eq.2 (first (by simpa using hi) ?_)⟩ <;>
    rintro ⟨j, _ | _⟩ <;> simp only [machineSum, leftSum, toString, beq_iff_eq, String.append_right_inj, Nat.repr_inj, Prod.mk.injEq, ne, ne', if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false] <;> exact eq_comm

def outsideOf (D : Dump) (f J : ℕ → List W → List W) (control : W) : Outside := fun name args m =>
  match args with
  | [.ptr p, .ptr q] => (whichOf D name).map fun x =>
    let w := wordsAt m p (D.runOf x.1).all
    if x.2 then (.int ((f x.1 w).headD 0).toNat, m.write q (cellsFor (f x.1 w).tail)) else (.unset, m.write q (cellsFor (J x.1 w)))
  | _ => some (.int control.toNat, m)

theorem outsideOf_yields (n : namedOf D) {f J control} (lf : ∀ i ∈ reach D, ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords) :
    (∀ i ∈ reach D, Yields (outsideOf D f J control) (machineSum D i 0) (f i)) ∧ (∀ i ∈ reach D, Returns (outsideOf D f J control) (leftSum D i 0) (J i)) ∧
    Returns (outsideOf D f J control) (controlSum 0) fun _ => [control] := by
  simp only [namedOf, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at n
  refine ⟨fun i hi m args x I _ => ?_, fun i hi m args x I _ => ?_, fun m args x I _ => ?_⟩
  · obtain ⟨p, q, rfl, e, h⟩ := put rfl rfl I
    exact ⟨_, by simp only [outsideOf, (n i hi).1, Option.map_some, e, if_true], h _ (by rw [List.length_tail, lf i hi])⟩
  · obtain ⟨p, q, rfl, e, h⟩ := put rfl rfl I
    obtain ⟨a, b, c⟩ := h _ (lj i x)
    exact ⟨_, _, by simp only [outsideOf, (n i hi).2, Option.map_some, e]; rfl, a, b, _, by simp [leftSum], c, rfl⟩
  · match args, I with
    | [], _ => exact ⟨_, m, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, [], by simp [controlSum, Edge.Val.nat], rfl, _, rfl⟩

def Numbers (m : Edge.Mem) (p : Ptr) (n : ℕ) : Prop := Words m p 8 (wordsAt m p n)

open Classical in
noncomputable def strict (D : Dump) (f J : ℕ → List W → List W) (control : W) : Outside := fun name args m =>
  match args with
  | [] => if name = "fastp_control" then some (.int control.toNat, m) else none
  | [.ptr p, .ptr _] => if ∃ x, whichOf D name = some x ∧ Numbers m p (D.runOf x.1).all then outsideOf D f J control name args m else none
  | _ => none

theorem numbers {m args x a b} {u : Sum} (ho : u.objs = [⟨8, 8 * a, false⟩, ⟨8, 8 * b, true⟩]) (hp : u.params = [.arr 0 true false, .arr 1 false true]) (I : Sym.Ins m u.objs u.params args x) :
    ∃ p q, args = [.ptr p, .ptr q] ∧ Numbers m p a := by
  obtain ⟨p, q, rfl, e, -⟩ := put ho hp I
  refine ⟨p, q, rfl, ?_⟩
  rw [ho, hp] at I
  obtain ⟨_, _, l, _, e1, e0, _, _, _, _, wl, e3, _, _, l', _, e4, -, _, _, _, e5, _, e6, e7⟩ := I
  cases e1; cases e4; cases e0; cases (e7 : _ = [])
  obtain rfl : l' = [] := List.eq_nil_of_length_eq_zero e5
  subst e6 e3
  rw [Numbers, e]; simpa using wl

theorem strict_yields {f J control} (lf : ∀ i ∈ reach D, ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords) :
    (∀ i ∈ reach D, Yields (strict D f J control) (machineSum D i 0) (f i)) ∧ (∀ i ∈ reach D, Returns (strict D f J control) (leftSum D i 0) (J i)) ∧
    Returns (strict D f J control) (controlSum 0) fun _ => [control] := by
  have n := namedOf_all D
  obtain ⟨a, b, -⟩ := outsideOf_yields (control := control) n lf lj
  simp only [namedOf, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at n
  refine ⟨fun i hi m args x I pw => ?_, fun i hi m args x I pw => ?_, fun m args x I _ => ?_⟩
  · obtain ⟨p, q, rfl, k⟩ := numbers rfl rfl I
    simpa only [strict, if_pos (show ∃ x, whichOf D (machineSum D i 0).name = some x ∧ Numbers m p (D.runOf x.1).all from ⟨_, (n i hi).1, k⟩)] using a i hi m _ x I pw
  · obtain ⟨p, q, rfl, k⟩ := numbers rfl rfl I
    simpa only [strict, if_pos (show ∃ x, whichOf D (leftSum D i 0).name = some x ∧ Numbers m p (D.runOf x.1).all from ⟨_, (n i hi).2, k⟩)] using b i hi m _ x I pw
  · match args, I with
    | [], _ => exact ⟨_, m, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, [], by simp [controlSum, Edge.Val.nat], rfl, _, rfl⟩

variable [Routines] in
theorem strict_obeys {f J control} (h : ∀ i ∈ reach D, ∀ x, Computes C D R X i x (f i x) ∧ (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords) :
    Obeys (strict D f J control) C D R X f ∧ Leaves (strict D f J control) D J control :=
  let ⟨a, b⟩ := strict_yields (control := control) (fun i hi x => (h i hi x).2) lj
  ⟨fun i hi => ⟨a i (reach_of hi), h i (reach_of hi)⟩, fun i hi => b.1 i (reach_of hi), b.2⟩

/-- The names on which strict is not stuck -/
def Named (D : Dump) (name : String) : Prop := name = "fastp_control" ∨ (whichOf D name).isSome
theorem strict_named {f J control name args m r} (h : strict D f J control name args m = some r) : Named D name := by
  unfold strict at h
  split at h
  · split at h <;> [exact .inl ‹_›; cases h]
  · split at h <;> [skip; cases h]
    obtain ⟨x, e, -⟩ := ‹∃ _, _›; exact .inr (e ▸ rfl)
  · cases h

theorem strict_machine {f J control i p q m r} (hi : i ∈ reach D) (h : strict D f J control s!"fastp_machine{i}" [.ptr p, .ptr q] m = some r) :
    Numbers m p (D.runOf i).all ∧ r = (.int ((f i (wordsAt m p (D.runOf i).all)).headD 0).toNat, m.write q (cellsFor (f i (wordsAt m p (D.runOf i).all)).tail)) := by
  have n := namedOf_all D
  simp only [namedOf, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at n
  have e : whichOf D s!"fastp_machine{i}" = some (i, true) := (n i hi).1
  simp only [strict, outsideOf, e, Option.some.injEq, exists_eq_left', Option.map_some, if_true] at h
  split at h <;> [skip; cases h]
  obtain ⟨x, e', k⟩ := ‹∃ _, _›
  cases e.symm.trans e'; exact ⟨k, (Option.some.inj h).symm⟩

theorem strict_left {f J control i p q m r} (hi : i ∈ reach D) (h : strict D f J control s!"fastp_left{i}" [.ptr p, .ptr q] m = some r) :
    Numbers m p (D.runOf i).all ∧ r = (.unset, m.write q (cellsFor (J i (wordsAt m p (D.runOf i).all)))) := by
  have n := namedOf_all D
  simp only [namedOf, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at n
  have e : whichOf D s!"fastp_left{i}" = some (i, false) := (n i hi).2
  simp only [strict, outsideOf, e, Option.some.injEq, exists_eq_left', Option.map_some, Bool.false_eq_true, if_false] at h
  split at h <;> [skip; cases h]
  obtain ⟨x, e', k⟩ := ‹∃ _, _›
  cases e.symm.trans e'; exact ⟨k, (Option.some.inj h).symm⟩

end NistP.Small.Across
