import Rime.Estimates.Repair.Proof.MoveSeedOpenForm
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]
theorem ora_steps (z : Ora T) : Steps (.ora z) := steps_of_meet trivial fun _ _ _ _ t => ⟨rfl, t⟩
theorem name_evals (p : Description G) : Evals (T := T) (.name p) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act]
  split_ifs with c
  · rw [go_map, go_still g _ (by rintro _ _ _ ⟨⟩) rfl]
    dsimp only [Still.answer]
    rw [if_pos ⟨c.1, fun h => c.2.1 (ha h), c.2.2⟩]
    exact ⟨rfl, tie_of ha hs⟩
  · exact ⟨rfl, tie_of ha hs⟩
theorem step_evals (m : ℕ) (r : Reply G) : Evals (T := T) (.step m r) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [act]
  rw [go_map, go_still g _ (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [answer, Still.answer, homeOf, partyOf]
  rcases params with _ | p
  · exact ⟨rfl, tie_of ha hs⟩
  rcases insts[m]? with _ | ⟨i, _ | x⟩
  · exact ⟨rfl, tie_of ha hs⟩
  · exact ⟨rfl, tie_of ha hs⟩
  dsimp only [Option.map_some, Option.getD_some]
  rw [eval_bind, eval_bind, eval_map, eval_map, home_seat g i (y_step idN ..)]
  rcases Hop.eval (atSeat g i) (x.step p _ i r).run with _ | y
  · rw [Option.elim_none, home_seat g i (y_spill (free_of idN) ..)]; exact ⟨rfl, tie_of ha hs⟩
  · exact ⟨rfl, tie_of ha hs⟩
theorem away_evals (i : Party G) (x : Away G) : Evals (T := T) (.away i x) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [act]
  rw [go_map, go_still g _ (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [answer, Still.answer, homeOf, partyOf]
  split_ifs
  · rw [eval_map, eval_map, home_seat g i (y_away idN ..)]
    exact ⟨rfl, tie_of (List.append_subset.2 ⟨List.subset_append_left .., fun _ m => List.mem_append_right _ (ha m)⟩) hs⟩
  · exact ⟨rfl, tie_of ha hs⟩

theorem joint_pure {a : α × State T} {b : α × Over G × Still.State T} (e : a.1 = b.1) (t : Tie a.2 b.2.1 b.2.2) :
    Joint (.pure a) (.pure b) := ⟨Unit, .pure (), fun _ => a, fun _ => b, (PMF.pure_map (fun _ => a) ()).symm, (PMF.pure_map (fun _ => b) ()).symm, fun _ => ⟨e, t⟩⟩
omit M in
theorem fixed_below (g : Tab3 T) (o : Over G) (u : Still.State T) {x : Still.Call T} (h : ∀ n o q, x ≠ .spare n o q) (e : x.isOra = false)
    (f : x.Reply → α) : fixed g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((fun v => (f v, o)) <$> below x : Mid T _).serve down u) =
      (fixed (atSeat g (partyOf u x)) (Still.answer x u)).map fun r => (f r.1, o, r.2) := by
  have : ((fun v => (f v, o)) <$> below x : Mid T _).serve down u = (fun r => ((f r.1, o), r.2)) <$> (below x : Mid T _).serve down u :=
    Keygen.serve_bind' ..
  rw [this, Functor.map_map, fixed_map, fixed_still g u h e]
theorem start_steps (i : Party G) : Steps (T := T) (.start i) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs => ?_
  rw [fixed_left g rfl, right_live rfl]
  dsimp only [act]
  erw [fixed_below g _ _ (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [answer, Still.answer, homeOf, partyOf, seat]
  rcases params with _ | p
  · exact (PMF.pure_map ..).symm ▸ joint_pure rfl (tie_of ha hs)
  dsimp only
  split_ifs
  · have e := Calm.fixed (y_start (T := T) idN trivial p 0 i) (atHome_seat g i)
    exact ⟨_, _, _, _, (fixed_map ..).trans (congrArg (PMF.map _) e), (congrArg (PMF.map _) (fixed_map ..)).trans (PMF.map_comp ..),
      fun _ => ⟨rfl, tie_of ha hs⟩⟩
  · exact (PMF.pure_map ..).symm ▸ joint_pure rfl (tie_of ha hs)
theorem request_steps (n l : ℕ) (x : T.Req) : Steps (T := T) (.request n l x) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs => ?_
  rw [fixed_left g rfl, right_live rfl]
  dsimp only [act, answer, homeOf, seat]
  rcases e : b[n]? with _ | y
  · rw [hs.none e]; exact joint_pure rfl (tie_of ha hs)
  obtain ⟨⟨c, v⟩, h1, -, h3, -, -, h6⟩ := hs.same n y e
  rw [h1, Option.elim_some]
  erw [fixed_below g _ _ (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [Still.answer]
  rw [h3, h6]
  have k : Calm True Free ((T.step c v.toShare (room log c.gid) x (lk (n, l))).via v.answer) :=
    calm_via (calm_any _) fun z _ => calm_held idF v z
  exact ⟨_, _, _, _, (fixed_map ..).trans (congrArg (PMF.map _) ((k.fixed (atHome_free g _)).trans (k.fixed (atSeat_free g _)).symm)),
    (congrArg (PMF.map _) (fixed_map ..)).trans (PMF.map_comp ..), fun _ => ⟨rfl, tie_of ha (hs.link e ..)⟩⟩
end Rime.Estimates.Repair.Moves.Seed.Open
