import Graupel.Turns.Request.Witness.Spec
import Graupel.Turns.Request.Proof.Transfer
import Graupel.Witness.RunBase
/-! # Graupel on request: the premise on the held part can be met, and it is needed -/
noncomputable section
namespace Graupel.OnRequest
open Classical Finset Function Common Common.Threshold Graupel.Control

theorem blindMet : BlindMet := fun τ O RO S W f level => by
  intro M
  have a (w) := agree_cut (M := M) (W := W) (w := w)
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun x g => ?_⟩, ⟨fun _ => rfl, fun _ => rfl, fun x g => ?_⟩,
    fun _ => rfl, fun _ => rfl, fun x g => ?_⟩
  · have : (W.cut g.log).Approved = g.log.Approved := by unfold Log.Approved; rw [(a _).party, (a _).started]
    simp only [Model.unapproved, Model.forged, Model.valid, (a _).protects, (a _).new, this]; rfl
  · simp only [Model.unanswered, Model.forged, Model.valid, (a _).protects, (a _).new, (a _).answered]; rfl
  · simp only [Model.unreleased, Model.forged, Model.valid, (a _).protects, (a _).new, (a _).released]; rfl
theorem anyStore : AnyStore := fun _ _ _ _ _ _ _ _ _ =>
  ⟨fun m => ⟨cut_allows, fun _ => rfl, (blind_goal m).goal⟩, ⟨cut_allows, fun _ => rfl, blind_more.goal⟩,
    cut_allows, fun _ => rfl, blind_strong.goal⟩

namespace Toy
theorem inverts : Inverts := fun _ _ _ _ _ h => ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ s =>
  congrArg (fun v => (pure ((v, []), s, ()) : Prog _ _ _)) (leftInverse_invFun h s)⟩
theorem reads : Reads := by
  unfold Reads
  intro M
  have sure {p : Prog Empty (fun _ => Unit) Prop} {P : Prop → Prop} (h : Leaves P p) : ∀ a ∈ (Env.closed.law p).support, P a := by
    intro a m
    obtain ⟨t, -, m'⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
    obtain ⟨r, u, e⟩ := (PMF.mem_support_map_iff _ _ _).1 m'
    exact e ▸ lawWith_leaves h t r u
  refine ⟨⟨fun _ => (fun _ => ()) <$> call (Move.step (S := rule.scheme) () 0 (.inr (.inl ()))), ?_⟩, fun A => ?_⟩
  · have u := sure (P := id) (p := (rule.model M).game ∅ (rule.goal zero) fun _ =>
        (fun _ => ()) <$> call (Move.step (S := rule.scheme) () 0 (.inr (.inl ())))) <| by
      refine Hop.leaves_bind (P := fun r : Unit × Config rule.scheme => ∃ i run x n,
        Event.step (S := whole) i run x false n ∈ (rule.log r.2.log).events)
        ?_ fun ⟨_, _⟩ u => u
      show Leaves _ (((fun _ => ()) <$> call (Move.step (S := rule.scheme) () 0 (.inr (.inl ())))).serve (rule.model M).answer _)
      rw [serve_map, serve_call, Model.answer, if_pos ⟨by simp [Log.Corrupt], fun _ _ => trivial, nofun⟩]
      exact fun _ => ⟨(), 0, .inr (), [], .head _⟩
    rw [Model.adv, Env.Pr, (PMF.apply_eq_one_iff _ _).2 ((Set.Nonempty.subset_singleton_iff (PMF.support_nonempty _)).1
      fun a m => eq_true (u a m)), ENNReal.toReal_one]
  · have keep (p : Prog (Move whole) Move.Reply Unit) (g : Config whole) (h : ∀ i run x n, .step i run x false n ∉ g.log.events) :
        Leaves (fun r => ∀ i run x n, .step i run x false n ∉ r.2.log.events) (p.serve M.answer g) := by
      induction p generalizing g with
      | ret a => exact h
      | draw q k ih => exact fun b => ih b g h
      | ask x k ih =>
        refine Hop.leaves_bind (P := fun r => ∀ i run x n, .step i run x false n ∉ r.2.log.events) ?_ fun r u => ih r.1 r.2 u
        rcases x with z | ⟨i, run, x⟩ | i | ⟨_, x⟩
        · exact z.elim
        · rw [Model.answer]
          split_ifs
          · intro _ i run x n m
            rcases List.mem_cons.1 m with e | m
            · cases e
            · exact h _ _ _ _ m
          · exact h
        · rw [Model.answer, if_neg fun c => c.1]; exact h
        · exact x.elim
    have u := sure (P := Not) (p := M.game ∅ zero A) <|
      Hop.leaves_bind (keep _ _ (by simp)) fun r h ⟨i, run, x, n, m⟩ => h i run x n m
    rw [Model.adv, Env.Pr, (PMF.apply_eq_zero_iff _ _).2 fun m => u _ m trivial, ENNReal.toReal_zero]
end Toy
end Graupel.OnRequest
