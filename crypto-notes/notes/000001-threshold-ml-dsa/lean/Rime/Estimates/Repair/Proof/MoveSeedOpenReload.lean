import Rime.Estimates.Repair.Proof.KeyGeneration.CountTac
import Rime.Estimates.Repair.Proof.MoveSeedOpenForm
import Rime.Estimates.Repair.Proof.MoveSeedOpenReloadList
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
variable {G : Setting} {T : Signer G} [M : Caps]
omit M in
theorem eval_tested (o : (z : Ora T) → z.Ans) (P : Public G) (l : List (PieceSet G × Key)) :
    Hop.eval o (tested (T := T) P l).run = some (l.map fun x => decide (P.id x.1 = some (seedIdOf o x.2 P.sid x.1))) := by
  simp only [tested, eval_optionMapM, eval_optionBind, eval_seedId, eval_optionPure, Option.bind_some, mapM_some]
omit M in
theorem install_zip (o : (z : Ora T) → z.Ans) (q : Party G) (P : Public G) {ys : List Key} (hy : ys.length = (held q).length) :
    (Hop.eval o (Still.install (T := T) q P ((held q).zip ys))).1 = Hop.eval o (load P q ys).run := by
  unfold Still.install
  rw [eval_bind, eval_tested]
  dsimp only [Option.getD_some]
  split
  · next xs hx => rw [eval_map, found_sub hy passed_sub hx]
  · next hx =>
    rw [eval_pure]
    symm
    by_contra hne
    obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 hne
    have L := Still.Keygen.Shell.Four.loads e
    rw [passed_all (fun p hp => ?_), found_zip hy] at hx
    · simp at hx
    · obtain ⟨C, y⟩ := p
      have hC : C ∈ held q := (List.of_mem_zip hp).1
      have hz := zip_idx (nodup_held q) hp
      have := L.id C hC
      rw [L.seed C, if_neg (not_mem_of_held hC), List.getD_eq_getElem?_getD, hz, Option.getD_some] at this
      exact decide_eq_true (by simpa [seedIdOf] using this)
omit M in
theorem value_inl (u : Still.State T) (gid : Dig) : ∀ (l : List (PieceSet G)) (ys : List Key),
    (l.zip (ys.map Sum.inl)).filterMap (u.value gid) = l.zip ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | C :: l, y :: ys => by simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, Still.State.value, value_inl u gid l ys]
omit M in
theorem keys_length (x : Bytes) : (keys x).length = x.length / 32 := by simp [keys]
theorem reload_evals (k : ℕ) (r : RecoveryData G) (q : Party G) (b : Box) : Evals (T := T) (.reload k r q b) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes bs shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  by_cases c : k < M.devices ∧ Honest q
  · rw [if_pos c]
    rcases params with _ | p
    · rw [checked_none g _ _ rfl]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c]
      exact ⟨rfl, tie_of ha hs⟩
    rcases ec : Hop.eval (ora g) (check p r).run with _ | cg
    · rw [checked_fail g _ _ rfl ec]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c, reopen, home_check, ec]
      exact ⟨rfl, tie_of ha hs⟩
    rw [checked_pass g _ _ rfl ec]
    dsimp only
    by_cases hl : b.1.length = 32 * secretLength q
    · rw [if_neg (not_not.2 hl), if_neg (by decide : ¬ 7 ≤ 0), go_bind, go_unshut]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c, reopen, home_check, ec, eval_unbox, atHome_mac g c.1, atHome_box g c.1, hl, if_true,
        List.append_nil, macOf, boxOf]
      rw [atHome_box g c.1, List.append_nil]
      split_ifs with hm
      · have hy : (keys (xorBytes b.1 (B.bytes (g (Sum.inl (Spot.fresh k (Still.Keygen.SeedUse.box b.2))))))).length =
            (held q).length := by
          have := Still.Keygen.len_held q
          rw [keys_length, xorBytes, List.length_zipWith, B.bytes, List.length_ofFn, hl, secretLength,
            min_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num)]
        have len : ∀ ys : List (Key ⊕ ℕ × Key), ((held q).zip ys).length ≤ G.n * G.width := fun ys => by
          rw [List.length_zip]; have := Still.Keygen.len_held q; have := Fin.pos q
          have := min_le_left (held q).length ys.length; nlinarith
        simp only [Option.bind_some, Option.getD_some, Option.elim_some, go_map, home_load]
        rw [go_adopt g _ rfl c.2 (len _) ec]
        dsimp only
        rw [value_inl, install_zip (ora g) q r.publicValues hy]
        generalize hA : Hop.eval (ora g) (load r.publicValues q (keys (xorBytes b.1 (B.bytes (g (Sum.inl (Spot.fresh k
          (Still.Keygen.SeedUse.box b.2)))))))).run = A
        rcases A with _ | h
        · simp only [Option.isSome_none, Option.toList_none, List.map_nil, List.append_nil, Over.join, Bool.false_eq_true,
            if_false]
          exact ⟨rfl, tie_of ha hs⟩
        · simp only [Option.isSome_some, Option.toList_some, List.map_cons, List.map_nil, Over.join, if_true]
          have L := Still.Keygen.Shell.Four.loads hA
          have j := hs.join (cg, h) (hand_new c.1)
          dsimp only at j
          rw [L.seat] at j
          exact ⟨rfl, tie_of ha j (count := by simp)⟩
      · simp only [Option.bind_none, Option.getD_none, Option.elim_none, go_pure]
        exact ⟨rfl, tie_of ha hs⟩
    · rw [if_pos hl]
      simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_pos c, reopen, home_check, ec, hl, if_false]
      exact ⟨rfl, tie_of ha hs⟩
  · rw [if_neg c]
    rcases params with _ | p <;> simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, if_neg c] <;> exact ⟨rfl, tie_of ha hs⟩
end Rime.Estimates.Repair.Moves.Seed.Open
