import Glaze.Centred.Streams.Proof.Names.Logs
/-! # Coins are drawn at the first honest take -/
noncomputable section
namespace Glaze.Game.Streams.Naming
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Argument.Host Named Named.Early
open Finset hiding image
open scoped ENNReal
open MoulinUnaided.Joined (Comm comm_serve)
attribute [local irreducible] Prog.Same
variable {Γ : Setting} {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {C : Finset (Party Γ.ρ)} {O σ τ α β : Type} {RO : O → Type}

/-- A corrupt member that takes coins with no drawn value gets its named shares, and nothing is drawn. -/
def undrawn : (x : Move (scheme₈ N)) → Config (scheme₈ N) → Option (x.Reply × Config (scheme₈ N))
  | .ideal (some i) ⟨.take id S B, _⟩, g => (g.shared.coins id).bind fun p =>
      if g.log.Corrupt i ∧ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.taken) ∧ p.shares = none ∧ i ≠ p.last then
        some (some (some (namedPart p i)), { g with shared := Named.put g.shared id { p with taken := insert i p.taken } }) else none
  | _, _ => none
def late (M : Model (scheme₈ N)) (x : Move (scheme₈ N)) (g : Config (scheme₈ N)) : Prog (Hash₈ Γ) (Hashes₈ N) (x.Reply × Config (scheme₈ N)) :=
  (undrawn x g).elim (M.answer x g) pure
/-- The values of a pool may be drawn at any time after it is made. -/
theorem early (M : Model (scheme₈ N)) (k : α → Log (scheme₈ N) → Prog (Hash₈ Γ) (Hashes₈ N) β) (id : B32) (p : Prog (Move (scheme₈ N)) Move.Reply α) (g) : (p.serve M.answer g >>= fun r => k r.1 r.2.log).Same
    (sample (onShared (S := scheme₈ N) (Early.fill id) g) >>= fun g' => p.serve M.answer g' >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g with
  | ret a =>
    refine .trans ?_ (Prog.Same.sample_map ..).symm
    exact (Prog.Same.sample_const _ (k a g.log)).symm
  | draw d f ih => exact (Prog.Same.right (sample d) fun b => ih b g).trans (Prog.Same.sample_comm d _ fun b g' =>
      (f b).serve M.answer g' >>= fun r => k r.1 r.2.log)
  | ask x f ih =>
    by_cases h : g.shared.coins id = none
    · rw [show onShared (S := scheme₈ N) (Early.fill id) g = .pure g by rw [onShared, Early.fill, h]; exact PMF.pure_map ..]
      exact (Prog.Same.sample_pure g fun g' => (Prog.ask x f).serve M.answer g' >>= fun r => k r.1 r.2.log).symm
    have e (s) : ((Prog.ask x f).serve M.answer s >>= fun r => k r.1 r.2.log) =
        M.answer x s >>= fun r : x.Reply × Config (scheme₈ N) => (f r.1).serve M.answer r.2 >>= fun r => k r.1 r.2.log := LawfulMonad.bind_assoc (M.answer x s) _ _
    simp only [e]
    refine (Prog.Same.right _ fun r : x.Reply × Config (scheme₈ N) => ih r.1 r.2).trans ((comm_answer x g (fun i y z => ?_) fun c y => ?_).then fun r =>
      (f r.1).serve M.answer r.2 >>= fun r => k r.1 r.2.log)
    · rcases y with y | y
      · exact comm_still _ (call y) z
      · exact comm_sample (f := ideal₂ _ (some i) y.1) (ideal_fill _ y id z nofun)
    · exact comm_sample (f := ideal₂ _ c y.1) (ideal_fill c y id _ fun _ => h)
theorem late_same (M : Model (scheme₈ N)) (k : α → Log (scheme₈ N) → Prog (Hash₈ Γ) (Hashes₈ N) β) (p : Prog (Move (scheme₈ N)) Move.Reply α) (g) :
    (p.serve M.answer g >>= fun r => k r.1 r.2.log).Same (p.serve (late M) g >>= fun r => k r.1 r.2.log) := by
  induction p generalizing g with
  | ret a => exact .refl _
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b g
  | ask x f ih =>
    have e (h) : ((Prog.ask x f).serve h g >>= fun r => k r.1 r.2.log) =
        h x g >>= fun r => (f r.1).serve h r.2 >>= fun r : α × Config (scheme₈ N) => k r.1 r.2.log := LawfulMonad.bind_assoc (h x g) _ _
    rw [e, e, late]
    cases u : undrawn x g with
    | none => exact Prog.Same.right _ fun r => ih r.1 r.2
    | some r =>
      rw [Option.elim_some, pure_bind]
      unfold undrawn at u
      split at u
      swap; · cases u
      rename_i i id S B hx
      obtain ⟨q, hq, u⟩ := Option.bind_eq_some_iff.1 u
      split_ifs at u with c
      cases u
      refine .trans ?_ ((early M k id _ _).symm.trans (ih ..))
      simp only [Model.answer, take_eq, hq, Option.elim_some, if_pos c.2.1, c.2.2.1, Option.elim_none, onShared, Early.fill, Early.put_self, Early.put_put, PMF.map_comp]
      rw [if_pos (by simpa using c.1), bind_map_left]
      refine (Prog.Same.sample_map ..).trans (.trans (Prog.Same.sample_right _ fun u hu => .of_eq ?_) (Prog.Same.sample_map ..).symm)
      simp only [deal_named q u hu i c.2.2.2]
      rfl

end Glaze.Game.Streams.Naming
