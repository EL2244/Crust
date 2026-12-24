import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.PostPut
import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.MoreSigWaves
open MoulinHelped.Approvals MoulinHelped.Approvals.Core MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Core MoulinHelped.Linking.Mch
open MoulinHelped.Witness (PathN NoWave)
variable {G : Setup} {g : Oracles}

theorem side_does {x : Move G} (hx : NoWave x) {z z' : GameState G} {y : x.Reply} (i : Core.Inv z) (hw : z.2.fast.waits = [])
    (d : Does g x z y z') : z'.2.fast = z.2.fast := by
  obtain ⟨w, s⟩ := z; obtain ⟨w', s'⟩ := z'
  cases x with
  | look => have := does_at (U := fun r => r.2 = s) d (at_pure rfl); exact congrArg State.fast this
  | abort e => exact congrArg State.fast (does_at d (at_stop g i.waits e)).2.1
  | start j t =>
    refine congrArg State.fast (does_at (U := fun r => r.2 = s) d ?_)
    rw [answer_start]
    refine at_then g (at_pure (P := (· = ((s.share t j).isSome, s))) rfl) fun b s' u => ?_
    cases u
    split_ifs <;> exact at_pure rfl
  | reply e r p =>
    obtain ⟨-, ⟨-, -, u, -⟩ | ⟨j, dg, -, -, -, ⟨u, -⟩ | ⟨-, -, u, -, -⟩⟩⟩ := does_at d (at_reply g i.waits i.runs e r p)
    exacts [congrArg State.fast u, congrArg State.fast u, u.side]
  | online x =>
    cases x with
    | ora z => exact congrArg State.fast (does_at (U := fun r => r.2 = s) d (at_map (at_map (at_any fun _ => rfl))))
    | look => exact congrArg State.fast (does_at (U := fun r => r.2 = s) d (at_map (at_pure rfl)))
    | next e r p =>
      obtain ⟨-, ⟨-, u⟩ | ⟨j, dg, -, -, -, -, -, u, -⟩⟩ := does_after d (at_next g i.runs e r p)
      exacts [congrArg State.fast u, u]
    | sign e ts m => exact absurd rfl (hx e ts m).1
    | fastSign e ts m v => exact absurd rfl ((hx e ts m).2 v)
    | fastNext e r v =>
      have hk : s.fast.waits.lookup e = none := by rw [hw]; rfl
      have h : At g (fun r : (OnlineMove.fastNext e r v : OnlineMove G).Reply × State G => r.2 = s) (State.answer realHooks (.fastNext e r v) s) := by
        rcases ha : s.runs[e]? with _ | a
        · simp only [State.answer, ha]; exact at_pure rfl
        · simp only [State.answer, ha, hk]; exact at_pure rfl
      exact congrArg State.fast (does_after d h).2
    | peek e r =>
      have h : At g (fun y : (OnlineMove.peek e r : OnlineMove G).Reply × State G => y.2 = s) (State.answer realHooks (.peek e r) s) := by
        simp only [State.answer]; split
        exacts [at_map (at_any fun _ => rfl), at_pure rfl]
      exact congrArg State.fast (does_after d h).2

theorem side_pathN (hG : G.Ok) {z z' : Play G} {xs : List (Move G)} (h : PathN g z xs z') (i : Core.Inv (z.1, z.2.1))
    (hw : z.2.1.fast.waits = []) : z'.2.1.fast = z.2.1.fast := by
  obtain ⟨h, hx⟩ := h
  induction h with
  | nil => rfl
  | cons x z r y xs z' hs _ ih =>
    have e := side_does (hx x List.mem_cons_self) i hw (More.does_of_step hs)
    exact (ih (Core.step hG x _ r _ i (More.does_of_step hs)).1 (by rw [e]; exact hw)
      fun x' h' => hx x' (List.mem_cons_of_mem _ h')).trans e
end MoulinHelped.Fast.Witness
