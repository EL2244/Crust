import Graupel.Proof.IdealKeygen.Strong.Sounds
import Graupel.Reshare.Strong.Proof.Front
open Graupel.Proof
/-! # Graupel across resharing: under exact replies, the packed list holds valid signatures -/
noncomputable section
namespace Graupel.Reshare.Strong.Front
open Common Common.Threshold
open Graupel.LastMessage (Does sideOk)
open Graupel.OneMore.Up (yields_marked)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Low (Gives Sound gives_all yields_exact trueCall trueOp trueAsk)
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper.Strong (okBelow)
open Graupel.Tamper.Strong.Front (Carries sound_boxed)
open Graupel.IdealKeygen.Strong.Front (carries_relayed)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (v : Bytes → Out) (M : Mat)
attribute [local irreducible] rings
/-- The hash answers by v. -/
def trueMove : (x : Move (scheme F)) → Moves F x → Prop | .oracle (.inl (.H y)), o => o = v y | _, _ => True
variable {F} in
theorem sound_front {Q : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {hash : Bytes → Prog Q R Out}
    (exact : ∀ y (P : Forgery (types L kem.EK) → Prop), Yields (Gives ok P) (hash y) (v y)) (n) (A : Lister F R) (i) :
    Gives ok (fun f => Sound v i.1.1.pk (some (f.msg, f.sig))) (((sifting F n hash).comp (packing F n hash)).run A i) := by
  rw [run_front, packing, run_passOn]
  exact (gives_all _ fun _ => trivial).bind fun a _ => (yields_marked (fun y => exact y _) n i.1.1.pk
    (⟨i.1.1.pk, Graupel.committee 0 0⟩, a.2) _).mpr (sound_boxed v i.1.1.pk (⟨i.1.1.pk, Graupel.committee 0 0⟩, a.2) _)
theorem host_true (rho x s) : Gives (sideOk (trueCall v rho M)) (fun r => trueMove F v x r.1) ((toWide F C).host x s) := by
  rcases x with (z | z) | _ | _ | _
  · cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
  all_goals exact gives_all _ fun _ => trivial
theorem last_sound (ok pk f s) (u : Sound v pk (some (f.msg, f.sig))) : Gives ok (Sound v pk) ((toWide F C).last f s) := by
  show Sound _ _ (if _ then _ else _)
  split_ifs; exacts [u, nofun]
theorem carries_toWide (i : Two.Up.Given (setup E C)) : let pk : PK := ⟨i.1.rho, M, high i.1.T⟩
    Carries (toWide F C) (trueMove F v) (trueCall v i.1.rho M) i (·.1.1.pk = pk) (fun f => Sound v pk (some (f.msg, f.sig))) (Sound v pk) := by
  refine ⟨(gives_all _ fun _ => trivial).bind fun k _ => ⟨trivial, fun A u => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
    ⟨trivial, fun _ _ => ?_⟩⟩⟩⟩, host_true F C v M _, last_sound F C v _ _⟩
  obtain rfl : A = M := u rfl
  rfl
theorem carries_silent (i : Two.Up.Given (setup E C)) : let pk : PK := ⟨i.1.rho, M, high i.1.T⟩
    Carries (AfterKeygen.silent F C) (trueMove F v) (trueCall v i.1.rho M) i (·.1.1.pk = pk)
      (fun f => Sound v pk (some (f.msg, f.sig))) (Sound v pk) := by
  refine ⟨(gives_all _ fun _ => trivial).bind fun k _ => ⟨trivial, fun A u => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ?_⟩⟩⟩,
    fun x s => ?_, fun f s => last_sound (F.naming s.1) C v _ _ f s.2.2⟩
  · obtain rfl : A = M := u rfl
    rfl
  rcases x with (z | z) | _ | _ | _
  · cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
  all_goals exact gives_all _ fun _ => trivial
theorem relayed_toWide (i : Two.Up.Given (setup E C)) : let pk : PK := ⟨i.1.rho, M, high i.1.T⟩
    Carries (AfterKeygen.toWide F C) (okBelow (okBelow (trueMove F v))) (okBelow (okBelow (trueCall v i.1.rho M))) i (·.1.1.pk = pk)
      (fun f => Sound v pk (some (f.msg, f.sig))) (Sound v pk) := by
  have free (x r) (hx : ¬ Move.isOracle x) : trueMove F v x r := by cases x <;> first | exact (hx rfl).elim | trivial
  have lost : Sound v ⟨i.1.rho, M, high i.1.T⟩ none := nofun
  refine carries_relayed ((carries_silent F C v M i).passing free lost) ?_ fun _ => id
  rintro (x | _) r hx
  exacts [free x r hx, trivial]
section
variable {rho : Key} {P : Sign.Output → Prop} (none : P none)
include none
theorem relayed_control (i : Up.Table engine × (Party → (setup E C).Share)) : Carries (AfterKeygen.control F C)
    (okBelow (okBelow (trueCall v rho M))) (okBelow (okBelow (trueOp v rho M))) i (·.1 = i.1.toPublic) P fun o => P o.1 := by
  have free (x : Wide.Call caps (setup E C)) (r) (hx : ¬ x.isOra) : trueCall v rho M x r := by
    cases x <;> first | exact (hx rfl).elim | trivial
  refine carries_relayed (Carries.passing ⟨?_, fun x s => ?_, fun o s u => ?_⟩ free (by exact none)) ?_ fun _ => id
  · exact rfl
  · cases x
    case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
    all_goals exact gives_all _ fun _ => trivial
  · exact u
  · rintro (x | _) r hx
    exacts [free x r hx, trivial]
theorem relayed_toHanded (i : Two.Up.Given (setup E C)) : Carries (AfterKeygen.toHanded F C)
    (okBelow (okBelow (trueOp v rho M))) (okBelow (okBelow (trueAsk v rho M))) i (·.1.toPublic = i.1) (fun o => P o.1) P := by
  have free (x : Wide.Op caps (setup E C)) (r) (hx : ¬ x.isOra) : trueOp v rho M x r := by
    cases x <;> first | exact (hx rfl).elim | trivial
  refine carries_relayed (Carries.passing ⟨?_, fun x s => ?_, fun o s u => ?_⟩ free none) ?_ fun _ => id
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩
  · cases x
    case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
    all_goals exact gives_all _ fun _ => trivial
  · exact u
  · rintro (x | _) r hx
    exacts [free x r hx, trivial]
end
end Graupel.Reshare.Strong.Front
namespace Graupel.Reshare.Strong
open Common Front Graupel.Proof.Sign.Low
attribute [local irreducible] LastMessage.Does Layer.run
theorem Dealt.sounds : Dealt.Sounds := fun _ _ _ F C n A v M i =>
  gives_handed _ _ fun _ _ _ => gives_control _ _ ((carries_toWide F C v M i).run fun x e =>
    e ▸ sound_front v (fun _ => yields_exact fun _ => Iff.rfl) n A x)
theorem Generated.sounds : Generated.Sounds := fun _ _ _ F C n A v M i => by
  refine (relayed_toHanded F C v M nofun i).run fun y u => ?_
  refine (relayed_control F C v M (P := Sound v ⟨i.1.rho, M, high i.1.T⟩) nofun y).run fun z w => ?_
  have e : z.1 = i.1 := w.trans u
  rw [← e]
  refine (relayed_toWide F C v M z).run fun x e => ?_
  rw [← e]
  refine sound_front v (fun y => ?_) n A x
  exact yields_exact (x := (.inl (.inl (.oracle (.inl (.H y)))) : AfterKeygen.Call F)) fun _ => Iff.rfl
end Graupel.Reshare.Strong
