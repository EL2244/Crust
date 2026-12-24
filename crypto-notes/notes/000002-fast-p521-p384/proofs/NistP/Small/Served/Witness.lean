import NistP.Small.Served.Obeys
import Mathlib.Data.List.GetD
/-! # Functions outside the C program that do what the assembly does exist -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Core Isa.X86 NistP.Edge NistP.Edge.Sym
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

def wordsAt (m : Edge.Mem) (p : Ptr) (n : ℕ) : List W :=
  (List.range n).map fun i => .ofNat 64 (((Edge.decode (m.read { p with off := p.off + 8 * i } 8)).bind (·.nat)).getD 0)
def cellsFor (l : List W) : List Cell := l.flatMap fun w => bytes (le 8 w.toNat)

/-- The run that a name stands for, and whether it gives the results or what is left. -/
def which (D : Dump) (name : String) : Option (ℕ × Bool) :=
  (D.numbers.flatMap fun i => [(i, true), (i, false)]).find? fun x => name == if x.2 then (machineSum D x.1 0).name else (leftSum D x.1 0).name
def named (D : Dump) : Bool := D.numbers.all fun i => which D (machineSum D i 0).name == some (i, true) && which D (leftSum D i 0).name == some (i, false)

omit rt in
theorem named_all (D : Dump) : named D = true := by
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

def outside (D : Dump) (f J : ℕ → List W → List W) (control : W) : Outside := fun name args m =>
  match args with
  | [.ptr p, .ptr q] => (which D name).map fun x =>
    let w := wordsAt m p (D.runOf x.1).all
    if x.2 then (.int ((f x.1 w).headD 0).toNat, m.write q (cellsFor (f x.1 w).tail)) else (.unset, m.write q (cellsFor (J x.1 w)))
  | _ => some (.int control.toNat, m)

omit rt in
theorem cellsFor_get : ∀ (l : List W) (i : ℕ) (w : W), l[i]? = some w → ∀ t < 8, (cellsFor l).getD (8 * i + t) .unset = .byte (UInt8.ofNat (w.toNat >>> (8 * t)))
  | a :: l, 0, _, rfl, t, ht => by
    rw [cellsFor, List.flatMap_cons, List.getD_append _ _ _ _ (by simpa using ht), Nat.mul_zero, Nat.zero_add, getD_le ht]
  | a :: l, i + 1, w, e, t, ht => by
    rw [cellsFor, List.flatMap_cons, List.getD_append_right _ _ _ _ (by simp; omega), ← cellsFor_get l i w e t ht]
    congr 1; simp; omega
omit rt in
theorem cellsFor_length (l : List W) : (cellsFor l).length = 8 * l.length := by induction l <;> simp_all [cellsFor, Nat.mul_add, Nat.add_comm]

omit rt in
theorem put {m args x a b} {u : Sum} (ho : u.objs = [⟨8, 8 * a, false⟩, ⟨8, 8 * b, true⟩]) (hp : u.params = [.arr 0 true false, .arr 1 false true]) (I : Sym.Ins m u.objs u.params args x) :
    ∃ p q, args = [.ptr p, .ptr q] ∧ wordsAt m p a = x ∧ ∀ l : List W, l.length = b → (m.write q (cellsFor l)).size = m.size ∧ Frame m (m.write q (cellsFor l)) (Outside' u args) ∧
      Sym.Ins (m.write q (cellsFor l)) u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 l := by
  rw [ho, hp] at I
  match args, I with
  | [_, _], ⟨_, p, l, _, e1, rfl, _, _, _, e2, wl, e3, _, q, l', _, e4, rfl, ok, op, _, e5, _, e6, e7⟩ =>
    cases e1; cases e4; cases (e7 : _ = [])
    obtain rfl : l' = [] := List.eq_nil_of_length_eq_zero e5
    subst e6 e3
    have e2 : l.length = a := by simpa [Sym.width] using e2
    refine ⟨p, q, rfl, List.ext_getElem (by simp [wordsAt, e2]) fun i h1 h2 => ?_, fun k hk => ⟨by simp, fun b hb => ⟨Mem.shape_write .., fun o ho' => cell_out ?_⟩, ?_⟩⟩
    · simp only [List.append_nil] at h2 ⊢
      simp [wordsAt, Has.decode (q := { p with off := p.off + 8 * i }) (wl i _ (List.getElem?_eq_getElem h2)), Edge.Val.nat]
    · by_contra c
      exact ho' ⟨1, false, q, _, by simp [hp], by rw [ho]; rfl, by omega, by omega, by rw [cellsFor_length, hk] at c; dsimp only; omega⟩
    · have ok' := (Mem.ok_iff ..).1 ok
      rw [ho, hp]
      refine ⟨_, q, k, [], rfl, rfl, (Mem.ok_iff ..).2 (by simpa using ok'), fun h => by simpa using op h, fun _ => rfl, by simp [Sym.width, hk], fun i w e => ⟨w.isLt, fun t ht => ?_⟩, by simp, rfl⟩
      have lt := (List.getElem?_eq_some_iff.1 e).1
      dsimp only at ok' ht ⊢
      rw [Nat.add_assoc, cell_in (by rw [cellsFor_length]; omega) (by rw [cellsFor_length]; omega), cellsFor_get _ _ _ e t ht]

omit rt in
/-- STATUS: for any functions of the right lengths some functions outside yield them. -/
theorem outside_yields (n : named D) {f J control} (lf : ∀ i ∈ D.numbers, ∀ x, (f i x).length = (D.runOf i).results) (lj : ∀ i x, (J i x).length = memoryWords) :
    (∀ i ∈ D.numbers, Yields (outside D f J control) (machineSum D i 0) (f i)) ∧ Leaves (outside D f J control) D J control := by
  simp only [named, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at n
  refine ⟨fun i hi m args x I _ => ?_, fun i hi m args x I _ => ?_, fun m args x I _ => ?_⟩
  · obtain ⟨p, q, rfl, e, h⟩ := put rfl rfl I
    exact ⟨_, by simp only [outside, (n i hi).1, Option.map_some, e, if_true], h _ (by rw [List.length_tail, lf i hi])⟩
  · obtain ⟨p, q, rfl, e, h⟩ := put rfl rfl I
    obtain ⟨a, b, c⟩ := h _ (lj i x)
    exact ⟨_, _, by simp only [outside, (n i hi).2, Option.map_some, e]; rfl, a, b, _, by simp [leftSum], c, rfl⟩
  · match args, I with
    | [], _ => exact ⟨_, m, rfl, rfl, fun _ _ => ⟨rfl, fun _ _ => rfl⟩, [], by simp [controlSum, Edge.Val.nat], rfl, _, rfl⟩

/-- STATUS: where the assembly serves all runs, there are functions g that its calls perform, and, whatever the calls leave, functions outside that yield them and obey. -/
theorem Serves.obeys {env p A call} (h : ∀ i ∈ D.numbers, Serves env p A call C D R X i) (n : named D)
    (c : D.numbers.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)) :
    ∃ g : ℕ → List W → List W, (∀ i ∈ D.numbers, Performs env p A (call (D.runOf i)) i (g i)) ∧
      let f i x := (List.range (D.runOf i).results).map ((g i x).getD · 0)
      ∀ J control, (∀ i x, (J i x).length = memoryWords) → Obeys (outside D f J control) C D R X f ∧ Leaves (outside D f J control) D J control := by
  obtain ⟨f, g, k⟩ := Serves.family h c
  refine ⟨g, fun i hi => (k i hi).1, fun J control lj => ?_⟩
  obtain ⟨a, b⟩ := outside_yields (f := fun i x => (List.range (D.runOf i).results).map ((g i x).getD · 0)) (control := control) n (fun _ _ _ => by simp) lj
  exact ⟨fun i hi => ⟨a i hi, fun x => by have := ((k i hi).2 x).2; rwa [((k i hi).2 x).1] at this⟩, b⟩

/-- The word PACE among the words x of run i, if it is one of paces -/
def paceOf (paces : List ℕ) (r : Run) (x : List W) : ℕ := let v := (x.getD (r.nArg + 1 + 119) 0).toNat; if v ∈ paces then v else paces.headD 0

/-- STATUS: `Serves.obeys` where the calls ask for one of these words PACE. -/
theorem Serves.paced {env p A call paces} (ne : paces ≠ []) (h : ∀ v ∈ paces, ∀ i ∈ D.numbers, Serves env p A call C (D.paced v) R X i) (n : named D)
    (c : D.numbers.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)) :
    ∃ g : ℕ → ℕ → List W → List W, (∀ v ∈ paces, ∀ i ∈ D.numbers, Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
      let f i x := (List.range (D.runOf i).results).map ((g (paceOf paces (D.runOf i) x) i x).getD · 0)
      ∀ J control, (∀ i x, (J i x).length = memoryWords) → Obeys (outside D f J control) C D R X f ∧ Leaves (outside D f J control) D J control := by
  choose! g hg using h
  refine ⟨g, fun v hv i hi => (hg v hv i hi).1, fun J control lj => ?_⟩
  obtain ⟨a, b⟩ := outside_yields (f := fun i x => (List.range (D.runOf i).results).map ((g (paceOf paces (D.runOf i) x) i x).getD · 0)) (control := control) n (fun _ _ _ => by simp) lj
  refine ⟨fun i hi => ⟨a i hi, fun x => ⟨Computes.within (computes_paced ((hg _ ?_ i hi).2 x)) (List.all_eq_true.1 c i hi), by simp⟩⟩, b⟩
  unfold paceOf; dsimp only; split
  · assumption
  · cases paces <;> simp at ne ⊢

end NistP.Small
