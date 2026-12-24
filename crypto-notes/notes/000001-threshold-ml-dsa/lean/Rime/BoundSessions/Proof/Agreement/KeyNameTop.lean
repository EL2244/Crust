import Rime.BoundSessions.Proof.Agreement.KeyNameEarly
import Rime.BoundSessions.Proof.KeyGeneration.NameTop
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' box_atop keyed_atop leaves_fmap leaves_mono leaves_via serve_still serve_via work)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller W act act_toss must pub refuse serve)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.Keygen.NP (Hid.H Hid.Rest Hid.Rest.law Hid.few card_bytes initial late_eq on_move)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP
export Rime.BoundSessions.Keygen.NP (Hid.asks_base Hid.host Hid.host_eq Hid.toss Hid.κ act_toss answer_leaves answer_move answer_via atop_profile atop_steps eqv_bind eqv_discard eqv_got eqv_starOf low_via)
end Rime.BoundSessions.Agreement.Keygen.NP
namespace Rime.BoundSessions.Agreement.Keygen.NP.Hid
export Rime.Keygen.NP.Hid (H Rest Rest.law few list may)
end Rime.BoundSessions.Agreement.Keygen.NP.Hid
namespace Rime.BoundSessions.Agreement.Keygen.NP.Hid
export Rime.BoundSessions.Keygen.NP.Hid (asks_base back five host host_eq late_base late_pub late_same later outer_ok still toss wide κ)
end Rime.BoundSessions.Agreement.Keygen.NP.Hid
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {w : ℕ} {s : Box' T}
namespace Hid
theorem late (tl : Tools) (hh : Honest G.W.h) (c : Event) (B : Caller T) :
    (Keyed.late (N := Key) may Rest.law).chance ((layer C' ld c).run B) = (boxed C' ld 5 T c).chance B := by
  rw [late_eq, boxed_eq, ← on_move tl (ν' := wide T) five back
    (by rintro (z | x); exacts [(outer_ok z).1, by cases x <;> rfl]) (by rintro (z | x); exacts [(outer_ok z).2, by cases x <;> exact PMF.map_id _])]
  refine box_atop (fun s t => t = list (s.toss.map (·.1))) _ _ (fun _ => rfl) ?_ ?_ B <;> rintro x s _ rfl
  · show Prod.fst <$> (host C' ld x s).serve later _ = _ ∧ Leaves _ ((host C' ld x s).serve later _)
    by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [host_eq x h₂, serve_via, serve_still (still _ _)]
      refine ⟨(Functor.map_map ..).trans ((id_map _).trans ?_), leaves_fmap (leaves_via _ (answer_leaves C' ld 5 s
        (P := fun s' => list (s.toss.map (·.1)) = list (s'.toss.map (·.1))) x
        (leaves_mono (act_toss C' ld 5 s x h₂) fun o ho y hy => by simp only [show y.2.toss = s.toss from ho y hy]) rfl rfl))⟩
      by_cases h₁ : x = .coinDig
      · subst h₁; rw [if_pos rfl]; refine answer_via rfl ?_
        simp only [act, Nat.reduceLeDiff, if_true]
        exact eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_discard (eqv_got _)) fun _ => rfl
      · rw [if_neg h₁]
        refine low_via (by decide) (by decide) (by decide) (by decide) (late_same hh _ _)
          (fun x k => late_base _ _ _ (by rintro _ _ ⟨⟩; exact nomatch k) (by rintro _ _ ⟨⟩; exact nomatch k))
          late_pub (fun a => ?_) (fun s a j V i => ?_) x h₁ h₂
        · exact eqv_bind (eqv_discard (eqv_starOf ..)) fun _ => rfl
        · exact eqv_bind (eqv_got _) fun _ => rfl
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Prod.fst <$> (toss V cs ds s).serve later _ = (refuse C' ld 5 s (.toss V cs ds)).via _ ∧ Leaves _ ((toss V cs ds s).serve later _)
      unfold toss refuse; split; · exact ⟨rfl, rfl⟩
      simp only [act, must, Nat.reduceLeDiff, if_true]
      rcases e : s.toss with _ | _ <;> rcases s.mine with _ | _ <;> simp only [Option.isSome, and_true, and_false, if_true, if_false,
        reduceCtorEq, Bool.false_eq_true, false_and]
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
      all_goals exact ⟨rfl, rfl⟩
  · show Prod.fst <$> Prog.serve later _ _ = _ ∧ Leaves _ (Prog.serve later _ _)
    rw [serve_via, serve_still (still _ _)]
    exact ⟨(Functor.map_map ..).trans ((id_map _).trans (ending_via (fun _ => by rfl) ..)), leaves_map _ fun _ => trivial⟩
end Hid
theorem _root_.Rime.BoundSessions.Agreement.Keygen.names (tl : Tools) : Names := by
  intro G T c C' ld w B v M fit hv hM
  have : Nonempty (Hid.layer (T := T) C' ld c).σ := ⟨initial T 0⟩
  have := keyed_atop tl Hid.Rest.law G.n Hid.few (Hid.layer C' ld c)
    (atop_profile (lv := 5) (by decide) (by decide) (fun s => Hid.κ (s.toss.map (·.1)))
      (fun _ _ => (Hid.host_eq (.pub _) fun _ _ _ e => by cases e).trans (by rw [if_neg nofun]))
      (fun _ z x e => by obtain ⟨_, _, rfl⟩ := Hid.asks_base _ z x e; rfl)
      fun s k e => by rw [e]; exact ⟨fun _ _ e => by cases e; rfl, fun _ _ _ e => by cases e; rfl⟩)
    (atop_steps (w := work G w) (fun x s => ?_) fun a s => ending_calls c (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) a _) hv hM
  · rw [Hid.early tl, Hid.late tl fit.honest, card_bytes] at this
    have e : (Fintype.card (Hid.H G) : ℝ) = (G.n ^ 2 + G.n + 1 : ℕ) := by simp [sq]; ring
    rw [e] at this; exact this
  · by_cases h₂ : ∀ V c d, x ≠ .toss V c d
    · rw [Hid.host_eq x h₂]; exact answer_move fit ..
    · simp only [not_forall, not_not] at h₂; obtain ⟨V, cs, ds, rfl⟩ := h₂
      show Law.Calls _ (Hid.toss ..) _; unfold Hid.toss; split; · trivial
      split
      · exact ⟨Nat.zero_le _, fun _ => trivial⟩
      · trivial
end Rime.BoundSessions.Agreement.Keygen.NP
