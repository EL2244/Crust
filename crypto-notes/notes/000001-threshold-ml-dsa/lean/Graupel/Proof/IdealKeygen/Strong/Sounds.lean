import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Sounds
open Graupel.Proof
/-! # Graupel after the ideal key generation: under exact replies, the packed list holds valid signatures -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold
open Common (Layer)
open Graupel.LastMessage (Does sideOk)
open Graupel.Proof.Sign.Low (Gives Sound gives_all yields_exact trueMove trueCall trueOp trueAsk)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper.Strong (okBelow)
open Graupel.Tamper.Strong.Front (Carries carries_toWide carries_control carries_toHanded sound_packing)
namespace Front
variable {I Q α I' Q' α' D Z β ρ ρ' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {L : Layer I R α I' R' α'}
  {ok : (x : Q) → R x → Prop} {ok' : (y : Q') → R' y → Prop} {i : I'} {view : I → Prop} {P : α → Prop} {P' : α' → Prop}
theorem gives_widen {P : β → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Gives (sideOk ok') P p) :
    Gives (sideOk (okBelow ok')) P (p.via (IdealKeygen.widen (D := D) (ρ' := ρ))) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z <;> exact ⟨trivial, fun r u => ih r (h.2 r u)⟩
theorem carries_relayed [Nonempty ρ'] (h : Carries L ok ok' i view P P') {o : Q → Bool} (free : ∀ x r, ¬ o x → ok x r)
    {shown : I → I} (keeps : ∀ y, view y → view (shown y)) {no} {up : ρ' → ρ} {store} :
    Carries (relayed (D := D) L o no shown up store) (okBelow ok) (okBelow ok') i view P P' := by
  refine ⟨?_, fun x s => ?_, fun a s u => gives_widen (h.last a s.2 u)⟩
  · exact Does.map (P := fun y => view y.1) ((gives_widen h.first).map fun y v => keeps y.1 v) fun _ => id
  rcases x with x | d
  · exact Does.ite (fun _ => (gives_widen (h.host x s.2)).map fun _ => id) fun c => free x _ fun v => c (.inr v)
  · exact gives_all _ fun _ => trivial
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (v : Bytes → Out) (M : Mat)
theorem relayed_toWide (i : Two.Up.Given (setup E T N C)) (pk) (e : pk = ⟨i.1.rho, M, high i.1.T⟩) :
    Carries (IdealKeygen.toWide F T N C) (okBelow (okBelow (trueMove v F T N))) (okBelow (okBelow (trueCall v i.1.rho M))) i
      (·.1.pk = pk) (fun f => Sound v pk (some (f.msg, f.sig))) (Sound v pk) := by
  refine carries_relayed (shown := hide) (carries_toWide F T N C v M i pk e) ?_ fun _ => id
  rintro (x | _) r hx
  · cases x <;> first | exact (hx rfl).elim | trivial
  · trivial
variable {rho : Key} {P : Sign.Output → Prop} (none : P none)
include none
theorem relayed_control (i : Up.Table engine × (Party → (setup E T N C).Share)) : Carries (IdealKeygen.control F T N C)
    (okBelow (okBelow (trueCall v rho M))) (okBelow (okBelow (trueOp v rho M))) i (·.1 = i.1.toPublic) P fun o => P o.1 := by
  refine carries_relayed (carries_control F T N C v M none i) ?_ fun _ => id
  rintro (x | _) r hx
  · cases x <;> first | exact (hx rfl).elim | trivial
  · trivial
theorem relayed_toHanded (i : Two.Up.Given (setup E T N C)) : Carries (IdealKeygen.toHanded F T N C)
    (okBelow (okBelow (trueOp v rho M))) (okBelow (okBelow (trueAsk v rho M))) i (·.1.toPublic = i.1) (fun o => P o.1) P := by
  refine carries_relayed (carries_toHanded F T N C v M none i) ?_ fun _ => id
  rintro (x | _) r hx
  · cases x <;> first | exact (hx rfl).elim | trivial
  · trivial
end Front
open Front
attribute [local irreducible] Does Layer.run
theorem sounds : Sounds := fun _ F T N C n A v M i => by
  refine (relayed_toHanded F T N C v M nofun i).run fun y u => ?_
  refine (relayed_control F T N C v M (P := Sign.Low.Sound v ⟨i.1.rho, M, high i.1.T⟩) nofun y).run fun z w => ?_
  have e : z.1 = i.1 := w.trans u
  rw [← e]
  refine (relayed_toWide F T N C v M z _ rfl).run fun x e => ?_
  rw [← e]
  refine sound_packing v (fun y => ?_) n _ x
  exact Sign.Low.yields_exact (x := (.inl (.inl (.oracle (.H y))) : Call F T N)) fun _ => Iff.rfl
end Graupel.IdealKeygen.Strong
