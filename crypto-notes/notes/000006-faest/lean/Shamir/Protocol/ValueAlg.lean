import Shamir.Protocol.Basic
import Rep3.Protocol.ValueListing
/-! Additive maps of several sharings, operands and secrets. -/
namespace Faest.Shamir.Val
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open Rep3.Three (Plan Memory Cell Tosses Secret)
open List (finRange range)
variable {n ν m : Nat} {ι κ : Type}

def Lin' (A : (ι → K) → K) : Prop := ∀ x y, A (fun w => x w + y w) = A x + A y

theorem Lin'.zero {A : (ι → K) → K} (h : Lin' A) : A (fun _ => 0) = 0 := by
  have := h (fun _ => 0) (fun _ => 0)
  have e : (fun _ : ι => (0 : K) + 0) = fun _ => 0 := by funext _; grind
  rw [e] at this; grind

theorem Lin'.total {A : (ι → K) → K} (h : Lin' A) (l : List κ) (f : κ → ι → K) :
    A (fun w => total l (f · w)) = total l fun a => A (f a) := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact (h (f a) _).trans (congrArg _ ih)

theorem Lin'.times {A : (ι → K) → K} (h : Lin' A) (b : Bool) (f : ι → K) : A (fun w => times b (f w)) = times b (A f) := by
  cases b
  · exact h.zero
  · rfl

theorem Lin'.eval {A : (ι → K) → K} (h : Lin' A) (c : Table n ν) (x : ι → Sharing n ν) :
    c.eval (fun i p => A (x · i p)) = A fun w => c.eval (x w) := by
  simp only [Table.eval, sum]
  rw [h.total]
  refine total_congr fun i _ => ?_
  rw [h.total]
  exact total_congr fun p _ => (h.times ..).symm

theorem Lin'.value {A : (ι → K) → K} (h : Lin' A) (x : ι → Sharing n ν) :
    value (fun i p => A (x · i p)) = A fun w => value (x w) := by
  simp only [Shamir.value, sum]
  rw [h.total]
  exact total_congr fun i _ => (h.total ..).symm

variable {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem Lin'.worth {A : (ι → K) → K} (h : Lin' A) (x : ι → Sharing n G.ν) :
    F.worth (fun i p => A (x · i p)) = A fun w => F.worth (x w) := by
  simp only [Full.worth]
  rw [← h.value]
  congr 1
  funext i p
  exact h.eval ..

theorem Lin'.valid {A : (ι → K) → K} (h : Lin' A) {x : ι → Sharing n G.ν} (v : ∀ w, G.scheme.valid (x w) = true) :
    G.scheme.valid (fun i p => A (x · i p)) = true := by
  simp only [Scheme.valid, List.all_eq_true, decide_eq_true_eq] at *
  intro c hc
  rw [h.eval, funext fun w => v w c hc, h.zero]

/-- An additive map that reads only consistent sharings gives a consistent sharing. -/
theorem Lin'.consistent {A : (ι → K) → K} (h : Lin' A) {x : ι → Sharing n G.ν} (R : ι → Prop)
    (reads : ∀ a b : ι → K, (∀ w, R w → a w = b w) → A a = A b) (c : ∀ w, R w → F.Consistent (x w)) :
    F.Consistent fun i p => A (x · i p) := by
  classical
  have (w : ι) : ∃ y, G.scheme.valid y = true ∧ (R w → ∀ i, F.Honest i → x w i = y i) := by
    by_cases r : R w
    · exact (c w r).imp fun _ e => ⟨e.1, fun _ => e.2⟩
    · exact ⟨_, Scheme.valid_zero, (absurd · r)⟩
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice this
  exact ⟨_, h.valid fun w => (hy w).1, fun i hi => funext fun p => reads _ _ fun w r => by rw [(hy w).2 r i hi]⟩

theorem lin_affine {l : Lin} (h : l.Affine) (pub) : Lin' fun x => l ⟨x, pub⟩ + l ⟨fun _ => 0, pub⟩ := fun x y => by
  simp only [h pub x y]; grind

theorem get_eq (me : Me G) (l : Lin) (p) : me.get l p =
    (l ⟨fun w => me.share (.wire w) p, me.pub⟩ + l ⟨fun _ => 0, me.pub⟩) + G.scheme.unit.scale (l ⟨fun _ => 0, me.pub⟩) me.i p := by
  simp only [Me.get, Table.scale]
  cases G.scheme.unit me.i p <;> simp <;> grind

/-- The values of the wires, with the published values of member i. -/
def clear (F : Full G) (r : Nat) (i : Fin n) : State := ⟨fun w => F.worth (F.sharing r (.wire w)), (F.state r i).pub⟩

def gets (F : Full G) (r : Nat) (l : Lin) : Sharing n G.ν := fun j p => (F.me r j).get l p

theorem gets_eq {r i} (ag : F.Agreed r) (hi : F.Honest i) (l : Lin) {j} (hj : F.Honest j) : gets F r l j = fun p =>
    (l ⟨fun w => F.sharing r (.wire w) j p, (F.state r i).pub⟩ + l ⟨fun _ => 0, (F.state r i).pub⟩) +
      G.scheme.unit.scale (l ⟨fun _ => 0, (F.state r i).pub⟩) j p := by
  funext p
  rw [gets, get_eq, ← ag j i hj hi]; rfl

theorem worth_gets (g : F.Good C P D) {r i} (ag : F.Agreed r) (hi : F.Honest i) {l : Lin} (h : l.Affine) :
    F.worth (gets F r l) = l (clear F r i) := by
  rw [g.worth_congr fun j hj => gets_eq ag hi l hj, Full.worth_add, g.worth_unit,
    (lin_affine h (F.state r i).pub).worth fun w => F.sharing r (.wire w)]
  simp only [clear]; grind

theorem consistent_gets (g : F.Good C P D) {r before} (ag : F.Agreed r) {l : Lin} (h : l.Available P.inputs before)
    (c : ∀ w, Defined P.inputs before w → F.Consistent (F.sharing r (.wire w))) : F.Consistent (gets F r l) := by
  obtain ⟨i, hi⟩ := g.exists_H
  have hi := Full.H_honest hi
  refine (Full.Consistent.add ?_ (g.consistent_unit _)).congr fun j hj => gets_eq ag hi l hj
  exact (lin_affine h.1 (F.state r i).pub).consistent (x := fun w => F.sharing r (.wire w)) (Defined P.inputs before)
    (fun a b e => by rw [h.2 ⟨a, _⟩ ⟨b, _⟩ e fun _ _ => rfl]) c

theorem worth_secret {f : Secret} (h : f.Additive) (r q ps) :
    F.worth (fun j k => f ((F.me r j).memory q ps k)) = f (F.memory r q ps) :=
  Lin'.worth (A := f) h fun c => F.cells r q ps c

theorem consistent_secret {f : Secret} (h : f.Additive) {r q ps} (c : ∀ c, F.Consistent (F.cells r q ps c)) :
    F.Consistent fun j k => f ((F.me r j).memory q ps k) :=
  Lin'.consistent (A := f) h (x := fun c => F.cells r q ps c) (fun _ => True) (fun _ _ e => congrArg f (funext fun w => e w trivial)) fun w _ => c w

theorem get_val (me : Me G) (w : Wire) (p) : me.get (·.val w) p = me.share (.wire w) p := by
  simp only [Me.get, times_zero]; grind

end Faest.Shamir.Val
