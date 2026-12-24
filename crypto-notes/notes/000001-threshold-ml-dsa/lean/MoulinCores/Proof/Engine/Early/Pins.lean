import MoulinCores.Proof.Engine.Early.Plan

/-! # An adversary with no early call plays the old game -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)
section Ports
variable {Q Z β α : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
theorem serve_patient (always sent key) (P : F.Hearer Z β B α) (s) :
    (fun r => (r.1, r.2.1)) <$> (patient P).serve (early ν N E always sent key) s = P.serve (Heard.hears N ν E key) s.1 := by
  rw [patient, serve_via]
  refine serve_abs Prod.fst (fun c s => ?_) P s
  rw [serve_call]
  rcases c with (z | x) | y
  · simp only [early, Heard.hears, Swap.hosting, Functor.map_map]
  · cases x <;> simp only [early, Heard.hears, Swap.hosting, Functor.map_map, Prod.mk.eta, id_map']
    rfl
  · simp only [early, Heard.hears, Functor.map_map]
theorem play_patient (always sent) (P : Opened → F.Hearer Z β B (Bytes × Sig)) : playEarly ν N E always sent (fun w => patient (P w)) = playHeard ν N E P := by
  unfold playEarly playHeard
  congr 3; funext key; congr 1; funext w
  rw [show (P w).serve _ {} = (P w).serve (Heard.hears N ν E key) (({}, 0) : _ × Steps p).1 from
    congrArg (Prog.serve · _ _) (funext₂ fun x s => by rcases x with (z | x) | y <;> rfl), ← serve_patient ν N E always sent, bind_map_left]
theorem labelled_unlabelled (P : F.Hearer Z β B α) : labelled (unlabelled P) = patient P := by
  simp only [labelled, unlabelled, patient, aside, via_via, via_call, serve_via, serve_call, keeps]
  rw [serve_still, Functor.map_map, id_map']
end Ports
variable (X : F.Rules C C')
theorem pin_early (P : Opened → F.MailHearer C C' (Bytes × Sig)) : onMessagesEarly ν N X (fun w => patient (P w)) = onMessagesHeard ν N X P := by
  rw [onMessagesEarly, play_patient, onMessagesHeard]
theorem pin_anytime (P : Opened → F.MailHearer C C' (Bytes × Sig)) : onMessagesAnytime ν N X (fun w => unlabelled (P w)) = onMessagesHeard ν N X P := by
  simp only [onMessagesAnytime, labelled_unlabelled]
  rw [play_patient, onMessagesHeard]

end MoulinCores.Run.Soon
