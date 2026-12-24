import LargeRobust.Proof.Wire.Ends.Real
import LargeRobust.Proof.Wire.Ends.Relay
import LargeTables.Proof.Signer.Counts

/-! # The caller of the board: its rules, its calls and both ends -/
noncomputable section
namespace LargeRobust.Wire
open Common Common.KeyOnly Finset Function Classical Ends
open MoulinCores (Costs costs_iff)
open LargeTables (Profile)
open LargeTables.Signer.Counting (elim_of)
open LargeFew.Wire (Fair)
variable {p : Profile} {W : Wires p} [Fintype W.E] {R : Rings W} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {a b : ℕ}

def weigh (a b : ℕ) : Post W → ℕ | .hash _ => a | .key .. | .count .. => b | _ => 0
def cost (a b : ℕ) : Bytes ⊕ Move W → ℕ
  | .inr (.hash _) => a | .inr (.release ..) | .inr (.burn ..) | .inr (.dispute ..) | .inr (.finish ..) | .inr (.show ..) | .inr (.help ..) => b | _ => 0
theorem costs_host (x : Bytes ⊕ Move W) (s : State W) : Costs (weigh a b) (host R g C C' Q key x s) (cost a b x) := by
  have ow {r u} (h : ∀ s, Costs (weigh (W := W) a b) (u s) 0) : Costs (weigh a b) (State.onward r u) 0 := Costs.ite (h _).map trivial
  have free {x : Post W} {β : Type} {f : x.Reply → β} (e : weigh a b x = 0) : Costs (weigh a b) (f <$> post x) 0 := Costs.map (Costs.call e.le)
  have count {s : State W} {w j G t u} (h : ∀ G, Costs (weigh (W := W) a b) (u G) 0) : Costs (weigh a b) (s.counting C C' w j G t u) b :=
    (Costs.call le_rfl).bind (b := 0) (fun _ => Costs.ite (h _) trivial) le_rfl
  have keys {s : State W} {v j k P u} (h : Costs (weigh (W := W) a b) u 0) : Costs (weigh a b) (s.keying v j k P u) b :=
    (Costs.call le_rfl).bind (b := 0) (fun _ => Costs.ite (Costs.ite h trivial) trivial) le_rfl
  rcases x with x | x
  · trivial
  refine Costs.ite trivial ?_
  cases x with
  | hash => exact Costs.map (Costs.call le_rfl)
  | hold => trivial
  | list | pass => exact ow fun _ => free rfl
  | number => exact (Costs.sample _ 0).bind (b := 0) (fun _ => ow fun _ => elim_of (P := (Costs _ · _)) trivial fun _ => free rfl) le_rfl
  | release | «show» => exact elim_of (P := (Costs _ · _)) trivial fun _ => Costs.ite (keys (ow fun _ => free rfl)) trivial
  | burn | finish | help => exact count fun _ => ow fun _ => free rfl
  | dispute => exact count fun _ => ow fun _ => Costs.ite (free rfl) (free rfl)
  | call => exact Costs.ite (Costs.sample _ _) trivial
theorem costs_outer {A : Player W (Bytes × Sig)} {n} (h : Costs (cost a b) A n) : Costs (weigh a b) (outer R g C C' Q A) n :=
  (Costs.sample _ 0).bind (fun _ => (Costs.serve costs_host h _).bind (b := 0) (fun _ => (Costs.sample _ _).map) le_rfl) (Nat.zero_add n).le
theorem outer_calls {A : Player W (Bytes × Sig)} {h n m u c} (hA : A.Calls h n m u c) : Calls (outer R g C C' Q A) n u :=
  ⟨costs_iff.1 ((costs_outer (a := 1) (b := 0) ((costs_iff.2 hA.2.1).mono (by rintro (x | x); exacts [le_rfl, by cases x <;> exact le_rfl]) le_rfl)).mono
      (fun x => by cases x <;> exact le_rfl) le_rfl),
    costs_iff.1 ((costs_outer (a := 0) (b := 1) ((costs_iff.2 hA.2.2.2.1).mono (by rintro (x | x); exacts [le_rfl, by cases x <;> exact le_rfl]) le_rfl)).mono
      (fun x => by cases x <;> exact le_rfl) le_rfl)⟩
theorem stepEnds : StepEnds := fun _ _ _ R C C' Q A _ _ _ _ _ H ok hA => ⟨outer R H C C' Q A, outer_fair ok A, outer_calls hA, real_le ok A, lean_le ok A⟩

end LargeRobust.Wire
