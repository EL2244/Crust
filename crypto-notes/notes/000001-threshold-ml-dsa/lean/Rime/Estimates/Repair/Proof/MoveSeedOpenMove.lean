import Rime.Estimates.Repair.Proof.MoveSeedOpenForm
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
variable {G : Setting} {T : Signer G} [M : Caps]
theorem publish_evals (k : ℕ) (r : RecoveryData G) (q : Party G) : Evals (T := T) (.publish k r q) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  by_cases c : k < M.devices ∧ Honest q
  · rw [if_pos c]
    rcases params with _ | p
    · rw [checked_none g _ _ rfl]; exact ⟨rfl, tie_of ha hs⟩
    rcases ec : Hop.eval (ora g) (check p r).run with _ | cg
    · rw [checked_fail g _ _ rfl ec]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c, home_check, ec]
      exact ⟨rfl, tie_of ha hs⟩
    · rw [checked_pass g _ _ rfl ec]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c, home_check, ec]
      rcases addPair pairs (k, cg.gid, q) with _ | l
      · exact ⟨rfl, tie_of ha hs⟩
      · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, repairKem, pairOf, atHome_mend g (hand_new c.1)]
        exact ⟨rfl, tie_of ha hs⟩
  · rw [if_neg c]
    rcases params with _ | p <;> simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_neg c] <;> exact ⟨rfl, tie_of ha hs⟩
theorem bare_evals (k : ℕ) (x : Bare) : Evals (T := T) (.bare k x) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  split_ifs with c
  · cases x
    · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, Bare.answer, go_text, atHome_host g c]; exact ⟨rfl, tie_of ha hs⟩
    · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, Bare.answer, go_text, atHome_run g c]; exact ⟨rfl, tie_of ha hs⟩
  · exact ⟨rfl, tie_of ha hs⟩
omit M in
def gidOf (g : Tab3 T) : Abroad G → Dig
  | .foreign z V pub => ora g (.h (.group (match z with | .inl p => ora g (.h (.description p)) | .inr x => ora g (.h (.other x))) V pub))
  | .corrupt gid => gid
omit M in
theorem eval_gid (g : Tab3 T) (w : Abroad G) : Hop.eval (ora g) w.gid.run = some (gidOf g w) := by
  rcases w with ⟨z | z, V, pub⟩ | gid <;> rfl
def OtherOk (params : Option (Description G)) (h : Home G) (w : Abroad G) (x : Work G) : Prop :=
  Ours h ∧ (h.isLeft → x matches .mend _) ∧ (∀ p ∈ w.params, params ≠ some p) ∧
    (w matches .corrupt _ → ∀ j : Party G, Honest j → number j ≠ x.place)
theorem answer_other (h : Home G) (w : Abroad G) (x : Work G) (s : State T) : answer (.other h w x) s =
    if OtherOk s.description h w x then (·, { s with away := w.params.toList ++ s.away }) <$> OptionT.run do x.answer (s.at h) (← w.gid)
    else pure (none, s) := if_congr Iff.rfl rfl rfl
theorem act_other (h : Home G) (w : Abroad G) (x : Work G) (o : Over G) : act (T := T) 0 (.other h w x) o =
    if OtherOk o.params h w x then do
      let gid := (← text h w.gid).getD 0; let far := w matches .foreign ..
      if 1 ≤ 0 ∧ far ∧ gid ∈ o.near.map (·.1) then pure (none, { o with lost := true }) else
        labour 0 { o with away := w.params.toList ++ o.away, far := if far then gid :: o.far else o.far } h gid x
    else pure (none, o) := if_congr Iff.rfl rfl rfl
theorem other_evals (h : Home G) (w : Abroad G) (x : Work G) : Evals (T := T) (.other h w x) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  rw [answer_other, act_other]
  dsimp only [homeOf, seat]
  by_cases c : OtherOk params h w x
  · rw [if_pos c, if_pos c]
    have ok : (hand h).isSome := by
      rcases h with i | k
      · rfl
      · exact hand_new c.1
    rw [go_bind, go_text, text_free g _ (y_gid idF w), eval_gid, Option.getD_some]
    simp only [eval_optionBind, home_free g _ (y_gid idF w), eval_gid, Option.bind_some, eval_map]
    rw [if_neg (by simp)]
    rcases x with y | ⟨j, x⟩ | ⟨j, bx, tail⟩
    · simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, Work.answer, labour, atHome_mend g ok]; exact ⟨rfl, tie_of (fun _ m => List.mem_append_right _ (ha m)) hs⟩
    all_goals
      rcases h with i | k
      · exact (Bool.false_ne_true (c.2.1 rfl)).elim
      have l : k < M.devices := c.1
      simp only [labour, Sum.getRight?_inr, Option.getD_some, go_map, go_shut, go_unshut, Work.answer, eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side,
        atHome_mac g l, atHome_box g l, macOf, boxOf]
    · exact ⟨rfl, tie_of (fun _ m => List.mem_append_right _ (ha m)) hs⟩
    · by_cases hm : g (.inl (.fresh k (.mac (gidOf g w) j (xorBytes bx.1 (g (.inl (.fresh k (.box bx.2))) : B _).bytes ++ tail)))) = bx.2
      · simp only [hm, if_true]; exact ⟨rfl, tie_of (fun _ m => List.mem_append_right _ (ha m)) hs⟩
      · simp only [hm, if_false]; exact ⟨rfl, tie_of (fun _ m => List.mem_append_right _ (ha m)) hs⟩
  · rw [if_neg c, if_neg c]; exact ⟨rfl, tie_of ha hs⟩
end Rime.Estimates.Repair.Moves.Seed.Open
