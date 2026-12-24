import Rime.BoundSessions.Proof.Agreement.KeyNameDefs
import Rime.BoundSessions.Proof.KeyGeneration.NameEarly
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' box_atop serve_via)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller Cell W act ask coinOf keyOf must refuse rootOf route serve)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (early_eq on_move route_eq serve_unit)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (answer_via discard_eq eqv_bind eqv_got eqv_starOf low_via)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP.Hid
export Rime.Keygen.NP.Hid (H Rest Rest.law may star)
end Rime.BoundSessions.Agreement.Keygen.NP.Hid
namespace Rime.BoundSessions.Agreement.Keygen.NP.Hid
export Rime.BoundSessions.Keygen.NP.Hid (back four host host_eq outer_ok seenSoon soon soon_base soon_pub soon_same toss wide)
end Rime.BoundSessions.Agreement.Keygen.NP.Hid
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
namespace Hid
theorem early (tl : Tools) (c : Event) (B : Caller T) :
    (Keyed.early (N := Key) may Rest.law).chance ((layer C' ld c).run B) = (boxed C' ld 4 T c).chance B := by
  rw [early_eq, boxed_eq, ← on_move tl (ν' := wide T) four back
    (by rintro (z | x); exacts [(outer_ok z).1, by cases x <;> rfl]) (by rintro (z | x); exacts [(outer_ok z).2, by cases x <;> exact PMF.map_id _])]
  refine box_atop (fun _ _ => True) _ _ (fun _ => trivial) (fun x s t _ => ⟨?_, leaves_true _⟩) (fun a s t _ => ⟨?_, leaves_true _⟩) B
  · show Prod.fst <$> (host C' ld x s).serve soon t = _
    by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [host_eq x h₂, serve_via, serve_unit]
      by_cases h₁ : x = .coinDig
      · subst h₁; refine answer_via (r := seenSoon _) rfl ?_
        simp only [act, coinOf, Nat.reduceLeDiff, if_true, if_false]
        refine eqv_bind (eqv_got _) fun _ => ?_
        cases s.mine with
        | none => rfl
        | some m =>
          have hb (p k) := route_eq (m := four (T := T)) (z := .inl (.h (.coin p G.W.h k))) (if_pos rfl)
          show _ = Prog.ask (Sum.inr (Keyed.Cell.name star)) fun k : Key => (four.route (.inl (.h (.coin _ G.W.h k)))).bind _
          simp only [hb]; rfl
      · rw [if_neg h₁]
        refine low_via (r := seenSoon _) (by decide) (by decide) (by decide) (by decide) (soon_same _) (fun _ _ => soon_base ..)
          soon_pub (fun a => ?_) (fun s a j V i => ?_) x h₁ h₂
        · simp only [keyOf, rootOf, Nat.reduceLeDiff, if_true, if_false, LawfulMonad.bind_assoc, discard_eq, bind_map_left]
          exact eqv_bind (eqv_starOf ..) fun _ => rfl
        · exact eqv_bind (eqv_got _) fun _ => rfl
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Prod.fst <$> (toss V cs ds s).serve soon t = (refuse C' ld 4 s (.toss V cs ds)).via _
      unfold toss refuse; split; · rfl
      simp only [act, coinOf, must, Nat.reduceLeDiff, if_true, if_false]
      rcases s.toss with _ | _ <;> rcases s.mine with _ | _ <;> simp <;> rfl
  · show Prod.fst <$> Prog.serve soon _ t = _
    rw [serve_via, serve_unit]; exact ending_via (fun _ => by rfl) ..
end Hid
end Rime.BoundSessions.Agreement.Keygen.NP
