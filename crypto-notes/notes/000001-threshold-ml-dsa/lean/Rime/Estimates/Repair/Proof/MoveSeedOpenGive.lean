import Rime.Estimates.Repair.Proof.KeyGeneration.ShellFourBytes
import Rime.Estimates.Repair.Proof.MoveSeedOpenForm
open Common.Hop
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
open Rime.Estimates.Repair.Still.Keygen.Shell (eval_H eval_test eval_need bind_test eval_all eval_discard mapM_some eval_seedId seedIdOf eval_unbox)
open Rime.Estimates.Repair.Still.Keygen.Shell.Four (xor_twice flat_length keys_flat mapM_at loads)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]
omit M in
theorem ite_flip {p : Prop} {i : Decidable p} {j : Decidable ¬ p} (a b : α) : @ite _ p i a b = @ite _ (¬ p) j b a := by
  by_cases h : p <;> simp [h]
omit M in
theorem spared_some {u : Still.State T} {n : ℕ} {c : Group G} {v : Held G} (e : u.signers[n]? = some (c, v)) (q : Party G) :
    u.spared True n none q = some ((common v.i q).map v.seed) := by
  simp only [Still.State.spared, e, if_true]; rfl
section
variable (g : Tab3 T) (u : Still.State T) {h : Home G} (ok : (hand h).isSome) {n : ℕ} {c : Group G} {v : Held G}
  (e : u.signers[n]? = some (c, v)) (q : Party G) (ek : G.W.kem.EK) (m k : ℕ) (o : Over G)
include ok e
theorem give_reply (sk : Key) :
    (go g (Moves.give 0 o n h c.gid v.i q ek m k) u).1.1 = Hop.eval (atHome g h) (Repair.give sk c.gid q v ek).run := by
  unfold Moves.give Repair.give
  by_cases hv : G.W.kem.valid ek
  · rw [if_pos hv]
    simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, hv, if_true, atHome_mend g ok, show ¬ (5 ≤ 0 ∧ Honest q) by omega, show ¬ (2 ≤ 0 ∧ Honest q) by omega,
      if_false, go_spare, spared_some e, go_plain, home_free g h (y_stream idF ..), eval_stream]
    exact ite_flip _ _
  · rw [if_neg hv]; simp only [go_pure, eval_optionBind, eval_test, hv]; simp
omit M ok in
theorem give_rest : ∃ l, (go g (Moves.give 0 o n h c.gid v.i q ek m k) u).1.2 = { o with sent := l } ∧
    (go g (Moves.give 0 o n h c.gid v.i q ek m k) u).2 = u := by
  unfold Moves.give
  by_cases hv : G.W.kem.valid ek
  · rw [if_pos hv]
    simp only [eval_map, eval_bind, eval_pure, eval_optionBind, eval_optionPure, eval_optionLift, eval_optionMap, eval_need, eval_test, bind_test, eval_H, eval_call, Option.bind_some, Option.bind_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Option.elim_some, Option.elim_none, go_bind, go_map, go_pure, go_side, show ¬ (5 ≤ 0 ∧ Honest q) by omega, show ¬ (2 ≤ 0 ∧ Honest q) by omega,
      if_false, go_spare, spared_some e, go_plain]
    split_ifs <;> exact ⟨_, rfl, by trivial⟩
  · rw [if_neg hv]; exact ⟨o.sent, rfl, rfl⟩
theorem give_meet {s : State T} (t : Tie s o u) (sk : Key) :
    Meet (Hop.eval (atHome g h) ((·, s) <$> (Repair.give sk c.gid q v ek).run)) (go g (Moves.give 0 o n h c.gid v.i q ek m k) u) := by
  obtain ⟨l, e1, e2⟩ := give_rest g u e q ek m k o
  refine ⟨by rw [eval_map, give_reply g u ok e], ?_⟩
  rw [e1, e2, eval_map]; exact { t with }
end
theorem give_evals (n : ℕ) (q : Party G) (ek : G.W.kem.EK) : Evals (T := T) (.give n q ek) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  rcases e : b[n]? with _ | ⟨n', h, gid, i⟩
  · rw [hs.none e]; exact ⟨rfl, tie_of ha hs⟩
  obtain ⟨⟨c, v⟩, h1, h2, h3, h4, h5, -⟩ := hs.same n _ e
  dsimp only at h3 h4
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
  rw [h1, h2]
  dsimp only [Option.getD_some]
  by_cases hq : Honest q
  · rw [if_pos hq, if_pos hq]
    rcases ea : addGift gifts (h, c.gid, v.i, q, ek) with _ | l
    · exact ⟨rfl, tie_of ha hs⟩
    by_cases hm : (c.gid, q, ek) ∈ shown.map (fun y => (y.1, y.2.1, y.2.2.1))
    · simp only [Option.filter, hm, decide_true, decide_false, eq_self_iff_true, Bool.false_eq_true, if_true, if_false]
      split
      · obtain rfl := Option.some.inj ‹some l = some _›
        exact give_meet g _ h5 h3 q ek _ _ _ (tie_of ha hs) _
      · exfalso
        obtain ⟨y, hy, ey⟩ := List.mem_map.1 hm
        rename_i hn
        exact List.find?_eq_none.1 (Option.eq_none_iff_forall_ne_some.2 fun y' e' => hn _ y' rfl e') y (List.mem_reverse.2 hy)
          (decide_eq_true ey)
    · simp only [Option.filter, hm, decide_true, decide_false, eq_self_iff_true, Bool.false_eq_true, if_true, if_false]
      split
      · exfalso
        rename_i ef
        have ey := List.find?_some ef
        exact hm (List.mem_map.2 ⟨_, List.mem_reverse.1 (List.mem_of_find?_eq_some ef), of_decide_eq_true ey⟩)
      · exact ⟨rfl, tie_of ha hs⟩
  · rw [if_neg hq, if_neg hq]
    exact give_meet g _ h5 h3 q ek _ _ _ (tie_of ha hs) _
omit M in
theorem recover_some {o : (z : Ora T) → z.Ans} {p : Description G} {k : Key} {i : Party G} {r : RecoveryData G} {x : Group G × Held G}
    (e : Hop.eval o (Repair.recover p k i r).run = some x) : Hop.eval o (check p r).run = some x.1 ∧ x.2.i = i := by
  simp only [Repair.recover, eval_optionBind, eval_optionPure] at e
  rcases ec : Hop.eval o (check p r).run with _ | c <;> rw [ec] at e
  · simp at e
  simp only [Option.bind_some] at e
  rcases eu : Hop.eval o (unbox k c.gid (number i) (r.certifications i).1).run with _ | y <;> rw [eu] at e
  · simp at e
  simp only [Option.bind_some] at e
  rcases el : Hop.eval o (load r.publicValues i (keys y)).run with _ | a <;> rw [el] at e
  · simp at e
  simp only [Option.bind_some, Option.some.injEq] at e
  subst e; exact ⟨rfl, (loads el).seat⟩
theorem recover_evals (i : Party G) (r : RecoveryData G) : Evals (T := T) (.recover i r) := by
  intro g
  refine Tie.ind fun seed vk params away insts a lk log more hm pairs gifts takes b shown sent lids made near far away' a' lk' ha hs z => ?_
  obtain rfl : seed = 0 := z
  dsimp only [answer, act, homeOf]
  by_cases hi : Honest i
  swap
  · rw [if_neg hi]; rcases params with _ | p <;> dsimp only <;> (try rw [if_neg hi]) <;> exact ⟨rfl, tie_of ha hs⟩
  rw [if_pos hi]
  rcases params with _ | p
  · rw [checked_none g _ _ rfl]; exact ⟨rfl, tie_of ha hs⟩
  dsimp only
  rw [if_pos hi, eval_bind, home_seat g i (y_recover idN ..)]
  have none_of (k : Key) (ec : Hop.eval (ora g) (check p r).run = none) : Hop.eval (atSeat g i) (Repair.recover p k i r).run = none ∧
      Hop.eval (atSeat g i) (unboxed p k i r).run = none := by
    simp only [Repair.recover, unboxed, eval_optionBind, seat_check, ec, Option.bind_none, and_self]
  rcases ec : Hop.eval (ora g) (check p r).run with _ | cg
  · rw [checked_fail g _ _ rfl ec, (none_of _ ec).1]
    simp only [Option.elim_none, eval_map, home_seat g i (y_unboxed idN ..), (none_of _ ec).2, Option.getD_none, Option.isSome_none,
      Option.toList_none, List.append_nil, List.map_nil]
    exact ⟨rfl, tie_of ha hs⟩
  rw [checked_pass g _ _ rfl ec, go_map, go_still g _ (by rintro _ _ _ ⟨⟩) rfl]
  dsimp only [Still.answer, Still.Keygen.partyOf, zero, Pi.zero_apply]
  rw [if_pos hi, eval_bind]
  rcases er : Hop.eval (atSeat g i) (Repair.recover p 0 i r).run with _ | ⟨gr, v⟩
  · simp only [Option.elim_none, eval_map, home_seat g i (y_unboxed idN ..), Option.isSome_none, Option.toList_none,
      List.append_nil, List.map_nil, Over.join, Bool.false_eq_true, if_false]
    exact ⟨rfl, tie_of ha hs⟩
  · obtain ⟨e1, e2⟩ := recover_some er
    rw [seat_check, ec, Option.some.injEq] at e1
    subst e1
    simp only [Option.elim_some, eval_map, eval_pure, Option.isSome_some, Option.toList_some, Option.getD_none, List.map_cons,
      List.map_nil, Over.join, if_true]
    have := hs.join (cg, v) (home := .inl i) rfl
    rw [e2] at this
    exact ⟨rfl, tie_of ha this (by simp)⟩
end Rime.Estimates.Repair.Moves.Seed.Open
