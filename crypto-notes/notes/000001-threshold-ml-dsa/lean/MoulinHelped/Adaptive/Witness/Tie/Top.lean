import Common.Hops.Proof.LawPlay
import MoulinHelped.Adaptive.Witness.Tie.Game
/-! # The copy of the static game is the static game -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Common Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {C : Finset (Party G)} {α : Type}

theorem like_serve [Bad] (hC : G.corrupt = C) (f : α → Win) : ∀ (A : Prog (MoulinHelped.Move (G.static C)) MoulinHelped.Move.Reply α) z,
    Like (fun r => (f r.1, upGame r.2)) (A.serve (MoulinHelped.host μ₀) z) ((f <$> A.via fun x => downReply x <$> call x.up).serve (host μ₁) (upGame z))
  | .ret a, z => .ret (a, z)
  | .draw p k, z => by
    have := Like.draw id p (k' := fun b => (f <$> (k b).via fun x => downReply x <$> call x.up).serve (host μ₁) (upGame z))
      fun b => like_serve hC f (k b) z
    rwa [PMF.map_id] at this
  | .ask x k, z => (like_host hC x z).bind fun r => by
    show Like _ _ (Prog.serve _ (f <$> (k (downReply x (upReply x r.1))).via _) (upGame r.2))
    rw [reply_down_up]
    exact like_serve hC f (k r.1) r.2
theorem reply_up_down (x : MoulinHelped.Move (G.static C)) (r : x.up.Reply) : upReply x (downReply x r) = r := by
  have a (r : Response G) : (r.down C).up = r := by cases r <;> simp [Response.down, MoulinHelped.Response.up]; rfl
  have b (τ : Tag G) : upTag (downTag C τ) = τ := by simp [upTag, downTag, Transcript.down, MoulinHelped.Transcript.up, comp_def]
  have c (x : Step) : x.down.up = x := step_up_down x
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> simp [downReply, upReply, comp_def, b, c] <;> first | exact a _ | exact c _ | rfl
theorem move_onto (x : Move G) : ∃ y : MoulinHelped.Move (G.static C), y.up = x := by
  have a (p : Private G) : MoulinHelped.Private.up (C := C) ⟨fun j => (p.named j).map downPair, p.received, p.spoiled⟩ = p := by
    simp [MoulinHelped.Private.up, comp_def]
  rcases x with ⟨j, t⟩ | ⟨c, r, p⟩ | c | _ | (z | ⟨c, r, p⟩ | ⟨c, ts, m⟩ | _ | ⟨c, ts, m, x⟩ | ⟨c, r, x⟩ | ⟨c, r⟩)
  exacts [⟨.start j (t.down C), congrArg _ (task_up_down t)⟩, ⟨.reply c (r.down C) _, congrArg _ (a p)⟩, ⟨.abort c, rfl⟩, ⟨.look, rfl⟩,
    ⟨.online (.ora z), rfl⟩, ⟨.online (.next c (r.down C) _), congrArg (Move.online <| .next c r ·) (a p)⟩, ⟨.online (.sign c ts m), rfl⟩,
    ⟨.online .look, rfl⟩, ⟨.online (.fastSign c ts m x), rfl⟩, ⟨.online (.fastNext c (r.down C) x), rfl⟩,
    ⟨.online (.peek c (r.down C)), rfl⟩]
theorem adversary_onto : ∀ A : Prog (Move G) Move.Reply Win, ∃ B : Prog (MoulinHelped.Move (G.static C)) MoulinHelped.Move.Reply MoulinHelped.Win,
    MoulinHelped.Win.up <$> B.via (fun x => downReply x <$> call x.up) = A
  | .ret o => by
    cases o
    exacts [⟨.ret (.forged ..), rfl⟩, ⟨.ret (.key ..), rfl⟩, ⟨.ret (.shareModP ..), rfl⟩, ⟨.ret (.shareModQ ..), rfl⟩]
  | .draw p k => by
    choose f hf using fun b => adversary_onto (k b)
    exact ⟨.draw p f, congrArg (Prog.draw p) (funext hf)⟩
  | .ask x k => by
    choose f hf using fun b => adversary_onto (k b)
    obtain ⟨y, rfl⟩ := move_onto (C := C) x
    refine ⟨.ask y fun r => f (upReply y r), congrArg (Prog.ask _) (funext fun r => ?_)⟩
    show _ <$> (f (upReply y (downReply y r))).via _ = _
    rw [reply_up_down, hf]
theorem copy_is_static : CopyIsStatic := by
  refine ⟨fun S => ⟨⟨S.n, S.maxRuns, S.maxKeys, S.maxBatches, S.maxReshares, S.maxAttempts, S.committee, S.point, S.threshold, S.params, S.f⟩, S.corrupt, rfl⟩,
    fun G C => ⟨tie_ok, fun A => (adversary_onto (A ())).elim fun B h => ⟨fun _ => B, funext fun _ => h⟩, fun b A => ?_⟩⟩
  let _ := Bad.of C
  have h : Like id ((MoulinHelped.game (MoulinHelped.adversaryWins b)).play A) ((game (adversaryWins b)).play (upAdversary A)) := by
    simp only [Game.play, game, MoulinHelped.game, Game.on, Hop.raise_lower, Hop.play]
    exact (like_serve (corrupt_copy C) MoulinHelped.Win.up (A ()) MoulinHelped.GameState.init).bind fun r => by
      rw [show adversaryWins b _ (upGame r.2).2 = _ from tie_wins b r.1 r.2.2]; exact .refl _
  rw [Hop.chance_eq, Hop.chance_eq]
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((h.lazy Ora.law _).trans (PMF.map_id _))
end MoulinHelped.Adaptive
