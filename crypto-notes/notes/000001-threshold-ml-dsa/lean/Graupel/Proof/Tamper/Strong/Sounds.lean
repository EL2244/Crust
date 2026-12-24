import Graupel.Proof.OneMore.LowSound
import Graupel.Proof.OneMore.UpSplit
import Graupel.Proof.Tamper.Strong.FrontCounts
open Graupel.Proof
/-! # Graupel after a tampered key generation: under exact replies, the packed list holds valid signatures -/
noncomputable section
namespace Graupel.Tamper.Strong.Front
open Classical Function Common Common.Threshold
open Common (Layer)
open Graupel.LastMessage (Does sideOk)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Sign.Low (Gives Sound gives_all yields_exact trueMove trueCall trueOp trueAsk)
open Graupel.OneMore.Up (boxed yields_marked)
open Graupel.Proof.Two Graupel.Proof.Two.Whole

/-! ## Layers that carry exact replies up and a property of the output down -/
section
variable {I Q α I' Q' α' D D' Z β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (L : Layer I R α I' R' α')
  (ok : (x : Q) → R x → Prop) (ok' : (y : Q') → R' y → Prop) (i : I') (view : I → Prop) (P : α → Prop) (P' : α' → Prop)
/-- Under replies that meet ok', the layer shows an input that meets view, gives replies that meet ok, and turns P into P'. -/
structure Carries : Prop where
  first : Gives (sideOk ok') (fun y => view y.1) (L.first i)
  host : ∀ x s, Gives (sideOk ok') (fun r => ok x r.1) (L.host x s)
  last : ∀ a s, P a → Gives (sideOk ok') P' (L.last a s)
variable {L ok ok' i view P P'}
theorem Carries.run (h : Carries L ok ok' i view P P') {A : I → Prog Q R α} (u : ∀ y, view y → Gives ok P (A y)) :
    Gives ok' P' (L.run A i) := Gives.run L (h.first.mono fun _ v => u _ v) h.host h.last
theorem gives_widen {P : β → Prop} {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Gives (sideOk ok') P p) :
    Gives (sideOk (okBelow ok')) P (p.via (widen (D' := D'))) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => rcases y with x | z <;> exact ⟨trivial, fun r u => ih r (h.2 r u)⟩
theorem Carries.passing (h : Carries L ok ok' i view P P') {o : Q → Bool} (free : ∀ x r, ¬ o x → ok x r) {lost} (none : P' lost)
    {no} {down : D → D'} {move} : Carries (passing L o no lost down move) (okBelow ok) (okBelow ok') i view P P' := by
  refine ⟨(gives_widen h.first).map fun _ => id, fun x s => ?_, fun a s u => ?_⟩
  · rcases x with x | d
    · exact Does.ite (fun _ => (gives_widen (h.host x s.2)).map fun _ => id) fun c => free x _ fun v => c (.inr v)
    · exact gives_all _ fun _ => trivial
  · obtain ⟨_ | b, s⟩ := s
    · exact none
    · exact (gives_widen (h.last a s u)).map fun y v => by cases b; exacts [none, v]
end

/-! ## The packed list -/
theorem sound_boxed (v pk) (a : Many) (l) :
    let f := boxed a (OneMore.Up.marks v pk a.2.1 l); Sound v pk (some (f.msg, f.sig)) := by
  rintro f _ ⟨⟩
  dsimp only [f, boxed]
  split_ifs with c
  swap; · rw [Sign.Low.unpack_nil]; exact ⟨nofun, .nil⟩
  have each (e : OneMore.High × Sig) (m : e ∈ (OneMore.Up.marks v pk a.2.1 l).map (·.2)) :
      Sign.Valid v pk (a.2.1, e.2) ∧ weight e.2.h ≤ 55 ∧ e.1 = Hops.Core.highOf v pk e.2 := by
    obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
    have := c.1 d md
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 md
    exact ⟨this.1, this.2, rfl⟩
  rw [OneMore.unpacks _ fun e m => (congrArg List.length (each e m).1.2).trans (length_take48 _)]
  exact ⟨each, by simpa only [List.map_map, comp_def] using c.2⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (v : Bytes → Out) (M : Mat)
theorem sound_packing {Q : Type} {R : Q → Type} {ok : (x : Q) → R x → Prop} {hash : Bytes → Prog Q R Out}
    (exact : ∀ y (P : Forgery types → Prop), Yields (Gives ok P) (hash y) (v y)) (n) (B : Given E → Prog Q R Many) (i) :
    Gives ok (fun f => Sound v i.1.pk (some (f.msg, f.sig))) ((packing E hash n).run B i) := by
  rw [packing, run_passOn]
  exact (gives_all _ fun _ => trivial).bind fun a _ =>
    (yields_marked (fun y => exact y _) n i.1.pk a _).mpr (sound_boxed v i.1.pk a _)

/-! ## The layers down to stored shares -/
theorem carries_toWide (i : Two.Up.Given (setup E T N C)) (pk) (e : pk = ⟨i.1.rho, M, high i.1.T⟩) :
    Carries (toWide F T N C) (okBelow (trueMove v F T N)) (okBelow (trueCall v i.1.rho M)) i (·.1.pk = pk)
      (fun f => Sound v pk (some (f.msg, f.sig))) (Sound v pk) := by
  refine Carries.passing ⟨?_, fun x s => ?_, fun f s u => ?_⟩ (fun x r hx => ?_) nofun
  · refine ⟨trivial, fun A u => ⟨trivial, fun a _ => ⟨trivial, fun a' _ K => ?_⟩⟩⟩
    obtain rfl : A = M := u rfl
    exact e.symm
  · cases x
    case oracle z => cases z <;> first | exact ⟨trivial, fun _ => id⟩ | exact gives_all _ fun _ => trivial
    all_goals exact gives_all _ fun _ => trivial
  · show Sound _ _ (if _ then _ else _)
    split_ifs; exacts [u, nofun]
  · cases x
    case oracle z => exact (hx rfl).elim
    all_goals trivial
variable {rho : Key} {P : Sign.Output → Prop} (none : P none)
include none
theorem carries_control (i : Up.Table engine × (Party → (setup E T N C).Share)) : Carries (control F T N C)
    (okBelow (trueCall v rho M)) (okBelow (trueOp v rho M)) i (·.1 = i.1.toPublic) P fun o => P o.1 := by
  refine Carries.passing ⟨?_, fun x s => ?_, fun o s u => ?_⟩ (fun x r hx => ?_) (by exact none)
  · exact rfl
  · cases x
    case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
    all_goals exact gives_all _ fun _ => trivial
  · exact u
  · cases x
    case ora z => exact (hx rfl).elim
    all_goals trivial
theorem carries_toHanded (i : Two.Up.Given (setup E T N C)) : Carries (toHanded F T N C)
    (okBelow (trueOp v rho M)) (okBelow (trueAsk v rho M)) i (·.1.toPublic = i.1) (fun o => P o.1) P := by
  refine Carries.passing ⟨?_, fun x s => ?_, fun o s u => ?_⟩ (fun x r hx => ?_) none
  · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩⟩
  · cases x
    case ora z => cases z; exacts [⟨trivial, fun _ => id⟩, gives_all _ fun _ => trivial]
    all_goals exact gives_all _ fun _ => trivial
  · exact u
  · cases x
    case ora z => exact (hx rfl).elim
    all_goals trivial
end Graupel.Tamper.Strong.Front
namespace Graupel.Tamper.Strong
open Front
attribute [local irreducible] LastMessage.Does Common.Layer.run
theorem sounds : Sounds := fun _ F T N C n A v M i =>
  (carries_toHanded F T N C v M nofun i).run fun y u => (carries_control F T N C v M nofun y).run fun z w => by
    have e : z.1 = i.1 := w.trans u
    have := (carries_toWide F T N C v M z _ rfl).run (A := sorted F T N n A) fun x e =>
      e ▸ sound_packing v (fun _ => Sign.Low.yields_exact fun _ => Iff.rfl) n _ x
    rwa [e] at this
end Graupel.Tamper.Strong
