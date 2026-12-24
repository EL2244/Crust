import MoulinCores.Proof.Engine.Keyed.Plan
import MoulinCores.Proof.Engine.Specified.SecondCalls

/-! # Second kind on keys: the last game is the game on the functionality -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog
open MoulinCores.Wire (Label Message Table Desk Rings look)
open Run.Frame Frame.Supply Enters
open Run.Swap (hosting barePorts playOn play_passing shown_same pr_same same_aside)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- The call is a Release. -/
def isRelease : MoulinCores.Call p → Bool | .act _ (.release ..) => true | _ => false
/-- A message comes from the signer that the call names, and it is a Release only at a Release. -/
theorem note_some {R : Rings p} {W : Desk R} {named marks Bk} {x : MoulinCores.Call p} {r j l} (h : (W.note named marks Bk x r).2 = some (j, l)) :
    sender x = some j ∧ ∀ a v, l = .release a v → isRelease x := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try cases h
  cases x <;> rcases r with _ | r <;> try cases h
  · exact ⟨rfl, nofun⟩
  · simp only [Desk.note] at h
    split at h <;> cases h
    exact ⟨rfl, nofun⟩
  · exact ⟨rfl, fun _ _ _ => rfl⟩
theorem booked_some {x u r j l req} (h : (booked L Z w x u r).2 = some ((j, l), req)) : sender x = some j ∧ ∀ a v, l = .release a v → isRelease x := by
  obtain ⟨m, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact note_some e
theorem step_refuse (t : Notes F C C') (x : MoulinCores.Call p) : t.step x (MoulinCores.Wire.Call.refuse x) none = t := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try rfl
  cases x <;> rfl
theorem lifted_call {β : Type} (x : F.Code (F.setting C C').Both (Both.Ans _) β) : lifted call x = x := by
  refine Eq.trans (congrArg (x.via ·) (funext ?_)) (via_self x)
  rintro ((c | z) | z) <;> rfl

theorem host_right (key : Key) (c) (u : St Z × List (Title F.Dg)) :
    (fun r => (r.1, (r.2.1.2, r.2.1.1))) <$> hostBy X L opens Z w ν N key call (sendR L Z w key) c u =
      stacked (relay X L opens Z w) (hosting ν N (barePorts F C C') key) c (u.1.2, u.1.1) := by
  have plain (h : hostBy X L opens Z w ν N key call (sendR L Z w key) c u = (fun r => (r.1, r.2, u.2)) <$> lifted call (common X L opens Z w ν N key c u.1)) :
      (fun r => (r.1, (r.2.1.2, r.2.1.1))) <$> hostBy X L opens Z w ν N key call (sendR L Z w key) c u =
        stacked (relay X L opens Z w) (hosting ν N (barePorts F C C') key) c (u.1.2, u.1.1) := by
    rw [h, lifted_call, common, Functor.map_map, Functor.map_map]; rfl
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, m⟩ | _) | _ <;> try exact plain rfl
  clear plain
  simp only [hostBy, lateBy, stacked, relay]
  by_cases g : ∀ j, sender x = some j → j ∈ u.1.2.2.keyed
  swap
  · rw [if_neg g, if_neg fun h => g h.2.2]; rfl
  rw [if_pos g, serve_map, serve_call, Functor.map_map]
  simp only [hosting, turnWith, Frame.turn]
  by_cases a : Frame.Late x ∧ u.1.1.desk.Admits N x
  swap
  · rw [if_neg a, if_neg fun h => a ⟨h.1, h.2.1⟩]
    simp only [map_pure, Option.map_none, step_refuse]
    cases sender x <;> rfl
  rw [if_pos a, if_pos ⟨a.1, a.2, g⟩, _root_.map_bind, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  have e := @booked_some p F C C' K L B RB Z w x u.1 r
  revert e
  simp only [booked]
  generalize (Option.bind _ _ : Option ((p.Party × Label) × MoulinCores.Request p)) = o
  intro e
  obtain _ | ⟨⟨j, l⟩, req⟩ := o
  · cases sender x <;> rfl
  · simp only [sendR, _root_.map_bind, bind_map_left, map_pure, (e rfl).1, Option.bind_some, Option.map_some]
    rfl

theorem play_right (P : Opened → Player K B RB (Bytes × Sig)) : Prod.fst <$> playBy X L opens Z w ν N call (sendR L Z w) P =
    playShown ν N (barePorts F C C') fun o => Prod.fst <$> (P o).serve (relay X L opens Z w) (K.first Z w, {}) := by
  have out {Y : Type} {U : Y → Type} (ν : (y : Y) → PMF (U y)) {Q : Type} {A : Q → Type} {γ δ : Type} (f : γ → δ) (x : Prog (Q ⊕ Y) (Two A U) γ) :
      f <$> aside ν x = aside ν (f <$> x) := by simp only [aside, serve_map, Functor.map_map]
  rw [Stack.shown_eq, playBy, out, out]
  congr 2
  simp only [_root_.map_bind, serve_map, Stack.serve_stacked, bind_map_left]
  refine congrArg _ (funext fun key => congrArg _ (funext fun o => ?_))
  rw [← serve_abs (fun u : St Z × List (Title F.Dg) => (u.1.2, u.1.1)) (host_right X L opens Z w ν N key) (P o) (({}, K.first Z w, {}), []), bind_map_left]
  rfl

theorem stepRight : StepRight := fun p F C C' K X L N ν B RB opens Z P => by
  rw [starPr, funext fun y => through_eq X L opens Z (P y), pr_same _ (shown_same N _ _), ← (Stack.playOn_draw N _ _ _).pr, via_bind, via_sample]
  refine Same.pr (.right _ fun w => ?_) _
  rw [play_right, ← play_passing]
  exact (shown_same N _ _).via _

end MoulinCores.Run.Keyed
