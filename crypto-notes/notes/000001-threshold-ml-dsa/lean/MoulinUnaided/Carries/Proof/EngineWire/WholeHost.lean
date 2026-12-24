import MoulinUnaided.Carries.Proof.EngineWire.JoinTop
import MoulinUnaided.Carries.Statement.EngineWire
import MoulinUnaided.Proof.EngineWire.WholeHost
/-! # Counts of the calls of the parties and of the reduction -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.JoinedWhole
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Top Face Rules After Mid crs)
open EngineWire hiding Move Net Suite
open EngineWire.Join (netMark mark weight serve_weight)
section
variable {G : Engine.Setup} {F : Face G} {Γ : EngineWire.Suite G} {α β : Type} (Φ : Wider Γ) (L : Limits) (ρ : Rules G) (s : Crs G)
  (K : After F α)
theorem cnt_partiesC {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (x : Op F) (z) :
    Cnt e (partiesC ρ s x z) (mark (Γ := Γ) (fun _ => true) false (.inl x)).toNat := by
  cases x with
  | base x => exact Cnt.map _ (.ite (.map _ (.call (Bool.toNat_le _))) trivial)
  | look => trivial
  | start j t W =>
    refine Cnt.map _ (.ite ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) trivial)
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | step c r held v y =>
    show Cnt e _ 0
    simp only [partiesC]
    split
    · split
      exacts [.map _ (cnt_settle hd _ _ _ _ _), trivial]
    · trivial
  | pass c v =>
    show Cnt e _ 0
    simp only [partiesC]
    split
    exacts [.ite (.map _ (cnt_realC he ρ s _ _ _ _)) trivial, trivial]
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {Φ : Wider Γ} {L : Limits} {n : ℕ}
attribute [local irreducible] crs Engine.Shared.trapdoors Engine.Shared.answerC layout Joined.names in
theorem translate_callsC {c : Move (scheme Q) → Bool} {t : Bool} (h2 : ∀ sid u N, c (.ideal none (.inl (.name sid u N))) = t)
    {ν : Engine.Shared.Naming (Z.setup C R)} {B : (rest Q Z C R).face.I × Crs ν.N → EngineWire.Net (rest Q Z C R).face (Forgery τ)} {k}
    (hA : ∀ i, Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim c fun _ => t) t) (B i) k) (i) :
    Law.Calls c (translate Q (Z := Z) (C := C) (R := R) ((Engine.Shared.simulatorC (F := (rest Q Z C R).face) ν (rules n)).run B) i) k := by
  let d : (rest Q Z C R).Call → Bool := Sum.elim c fun _ => t
  let e : Top (rest Q Z C R).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {p : Mid (rest Q Z C R).face β} {m} (h : Cnt e p m) : Law.Calls (onBelow d) (Engine.inIdeal p) m :=
    via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h
  unfold Joined.translate Layer.run aside
  refine Law.calls_map.2 (serve_calls (c := d) (fun x w => ?_) (Law.calls_map.2 (serve_calls (c := onBelow d) (fun x T => ?_) ?_ _)) _)
  · rcases x with x | ⟨_ | v, _ | _⟩
    · have : Law.Calls c ((patch Q w.1 x ·, w) <$> (call x : Prog (Move (scheme Q)) Move.Reply _)) (c x).toNat := ⟨le_rfl, fun _ => trivial⟩
      cases x <;> simp only [translator, gate] <;> (try split_ifs) <;> first | exact this | trivial
    · simp only [translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
    · trivial
    · trivial
    · simp only [translator]; split_ifs; exacts [⟨(h2 ..).symm ▸ le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases x with x | x
    exacts [⟨le_rfl, fun _ => trivial⟩, x.elim]
  · refine Hop.calls_le (n := 0) (m := k) (ideal ((cnt_crs.bind (m := 0) fun _ => (JoinedReal.cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0)
      fun _ => trivial))) (fun y => Hop.calls_le (m := 0) (serve_calls (fun x u => ideal (.map _ ?_)) (hA y.1) _)
        (fun _ => trivial) le_rfl) (by omega)
    exact JoinedReal.cnt_sharedC (F := (rest Q Z C R).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _
end MoulinUnaided.JoinedWhole
