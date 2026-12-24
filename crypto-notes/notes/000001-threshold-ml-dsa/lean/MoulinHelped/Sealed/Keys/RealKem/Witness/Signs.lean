import MoulinHelped.Sealed.Keys.RealKem.Witness.Transfer
import MoulinHelped.Sealed.Keys.Witness.Signs
import MoulinHelped.Sealed.Keys.Secret.Falls
/-! # The network makes a key and signs, in the scheme with the stand-in for the KEM -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen.Stand
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions (types pairOf holding)
open MoulinHelped.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinHelped.Witness.More
open MoulinHelped.Fast.Witness (duo0 duo0_ok duo0_on0 mk0D mk0D_ok)
open MoulinHelped.Sealed.Seen (task signers_eq helper)
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

theorem mute_split {W : Wire G} {o} {p : Net W α} {f : α → Net W β} (h : Mute (p >>= f)) (c) : Mute p ∧ Mute (f (Seen.ran o p c).1) := by
  induction p generalizing c with
  | ret a => exact ⟨trivial, h⟩
  | draw q k ih => exact ⟨fun b => (ih b (h b) c).1, (ih _ (h _) c).2⟩
  | ask x k ih =>
    refine ⟨⟨h.1, fun r => (ih r (h.2 r) c).1⟩, ?_⟩
    rw [show Seen.ran o (.ask x k) c = Seen.ran o (k (eval o ((model W).answer x c)).1) (eval o ((model W).answer x c)).2 from eval_bind ..]
    exact (ih _ (h.2 _) _).2
/-- Each of the three parties shows a ciphertext in its first step. -/
theorem all_show {W : Wire duo0} {o} (f : Flat o) (n : RealKem.NoCoins o) (dec key K N N' extra j p r) (i) : ∃ run x y l, .step i run x y l ∈
    (Seen.ran o (whole W dec key K N N' extra j p r) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩).2.log.events ∧ y.cts ≠ [] := by
  have m := mute_whole (W := W) dec key K N N' extra j p r
  obtain ⟨c, e, -, -, ev, -⟩ := ran_tells (W := W) f (fun i => i) injective_id 0 (fun _ => .inr (.start 0 mk0D (0, 0))) id _ clear_start nofun
  simp only [id_map, id] at e
  rw [whole, making, meet, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc] at m ⊢
  obtain ⟨m₁, m₂⟩ := mute_split (o := o) m ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩
  have t := (twin_ran f n m₁ twin_start).2.1
  have s := (twin_ran f n m₂ t).2.2
  rw [ran_bind]
  refine ⟨0, _, _, [], s (by erw [e, ev]; exact List.mem_append_left _ (List.mem_reverse.2 ((List.mem_ofFn' ..).2 ⟨i, rfl⟩))), ?_⟩
  have every : mk0D.parties = univ := duo0_on0
  have ne : (mates i mk0D).sort (· ≤ ·) ≠ [] := fun u => by
    have := congrArg List.length u
    rw [length_sort, show mates i mk0D = mk0D.parties.erase i from rfl, every, card_erase_of_mem (mem_univ _)] at this
    exact absurd this (by decide)
  rw [stepAt, Desk.step, show Desk.holds i {} mk0D = some (0, fun _ => none) by unfold Desk.holds; split_ifs <;> rfl]
  dsimp only
  rw [if_pos ⟨rfl, mk0D_ok, mem_union_left _ (every ▸ mem_univ _)⟩, eval_bind, eval_bind, Sealed.Seen.eval_mapM]
  exact fun u => ne (List.map_eq_nil_iff.1 u)
theorem forges {W : Wire G} {o} {p : Prog (Threshold.Move (RealKem.real stand W)) Threshold.Move.Reply α} {a : Claim} {y}
    (my : y ∈ (fixed o ((Model.static fun c => c.T - 1 : Model (RealKem.real stand W)).play G.corrupt fun _ => p)).support)
    (f : fixed o (forged a (RealKem.plain y.2)) = .pure True) : 0 < RealKem.forgery stand W fun _ => (fun _ => a) <$> p := by
  rw [RealKem.forgery, RealKem.reach, Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinHelped.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, fixed_bind] at my ⊢
    obtain ⟨z, mz, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨z, mz, ?_⟩
    dsimp only at my ⊢
    rw [Common.serve_map, fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · dsimp only
    rw [f]
    exact (PMF.mem_support_pure_iff ..).2 rfl
/-- The table with coins 0. -/
def zeroed (o : Tables G) : Tables G | .inr (.coins ..) => 0 | z => o z
theorem akin_zeroed {o o' : Tables G} (h : Akin (zeroed o) o') : Akin o o' := fun z u => by
  rcases z with z | z
  · exact h (.inl z) u
  · cases z <;> first | exact u.elim | exact h _ u
theorem signs : RealKem.Signs := by
  obtain ⟨key, cy, W, dec, T, N, home, hT0, hW, made⟩ := made_key
  obtain ⟨T', N', rr, p, batch⟩ := Sealed.Seen.Again.signs (cy := cy) home hW
  let z : Request (types duo0 Unit) := ⟨holding duo0 Unit (formOf W).level [key] key, (task key).signers, [], .attempts [0]⟩
  refine ⟨stand, duo0, W, dec, zeroed (table Chain.table T T'), key, ⟨4, 0, 0, {1, 2}⟩, N, N', rr, Sealed.Seen.j₀, p, z, stand_sized, stand_fail, stand_spread, duo0_ok, rfl, hW,
    ⟨_, helper key⟩, rfl, rfl, fun _ _ _ _ => rfl, fun o like nc => ?_⟩
  replace like := akin_zeroed like
  obtain ⟨c₇, a₇, rc, ring, made, at₇, look⟩ := made T' o like
  have flat : Flat o ∧ Named o := ⟨akin_flat like, fun _ _ _ _ => (akin_name like ..).trans_ne one_ne⟩
  have ho (z) : o (.inl (.inl z)) = Chain.table z := like _ trivial
  obtain ⟨σ, cc, ac, all, atc, rel, acc⟩ := batch (inner o) (funext ho) (fun x y z i c => (congrArg (ditherAt i) (like (.inl (.inr (.dither x y z i c))) trivial)).trans
    (ditherAt_zero i)) fun _ _ _ a b => (akin_streams like ..).trans (if_neg ((akin_name like (task key) _).trans_ne one_ne))
  have mem (j) := lookup_mem (look j)
  have every : mk0D.parties = univ := duo0_on0
  let j₀ : Party duo0 := ⟨0, by decide⟩
  have capped {w : Log (layered W)} (h : ∀ t rid, Ran w t rid → t = mk0D ∧ rid = 0 ∨ t = task key) : Capped w :=
    by
    refine ⟨(Set.ncard_le_ncard (t := {0}) fun rid v => ?_).trans (by rw [Set.ncard_singleton]; rfl), ?_⟩
    · obtain ⟨_, v⟩ := v; exact (h _ _ v).elim (·.2) nofun
    refine (Set.ncard_le_ncard (t := ∅) fun rid v => ?_).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
    obtain ⟨_, _, _, v⟩ := v; exact (h _ _ v).elim (nomatch ·.1) nofun
  obtain ⟨res, al⟩ := sims_network (n := 1) (key := key) (K := ⟨4, 0, 0, {1, 2}⟩) (held := fun i => (curve 1 cy (duo0.point i), ring i)) (base := c₇.log.events) (o := o)
    flat dec N' rr Sealed.Seen.j₀ p z ⟨⟨([], ()), []⟩, fun i => (_, {}), ()⟩ c₇ ⟨at₇.clear, nofun, fun _ => rfl, fun i => (at₇.state i).1,
      fun i => by rw [(at₇.state i).2.1, look], fun i p => (at₇.state i).2.2.2 _ (by omega), nofun, nofun, nofun, rfl, fun _ _ _ _ _ m => nomatch (at₇.marks _ _ _ _ _ m).1⟩
  erw [all] at res al
  generalize hy : Seen.ran o ((network (formOf W) dec key ⟨4, 0, 0, {1, 2}⟩ N' rr Sealed.Seen.j₀ p z none none).via (embed W 1)) c₇ = y at res al
  have end' : Seen.ran o (whole W dec key ⟨4, 0, 0, {1, 2}⟩ N N' rr Sealed.Seen.j₀ p z) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = y := (ran_then o made).trans hy
  have split {t rid} (v : Ran y.2.log t rid) : t = mk0D ∧ rid = 0 ∨ t = task key ∧ rid ≠ 0 := by
    obtain ⟨i, run, x, q, k, l, m, e⟩ := v
    rw [al.events] at m
    rcases List.mem_append.1 m with m | m
    · obtain ⟨ev, m', v⟩ := List.mem_map.1 m
      clear m
      rcases ev with ⟨_, _, _, ⟨q₁, q₂⟩, _⟩ | _ <;> cases v
      obtain rfl : q₂ = _ := e
      exact .inr ⟨atc.marks _ _ _ _ _ _ _ _ m', al.marks _ _ _ _ _ m' _ rfl⟩
    · exact .inl ((at₇.marks _ _ _ _ _ m).2 _ e)
  have ag (j rid) : ages y.2.log j rid = Sealed.ages cc.log j rid ++ ages c₇.log j rid := by
    unfold ages Sealed.ages
    rw [al.events, List.filterMap_append, List.filterMap_map]
    refine congrArg (· ++ _) (List.filterMap_congr fun e _ => ?_)
    rcases e with ⟨_, _, _, ⟨_, _ | _⟩, _⟩ | _ <;> rfl
  have budget : Budget y.2.log := fun t rid v => by
    rcases split v with ⟨rfl, rfl⟩ | ⟨rfl, ne⟩
    · refine ⟨j₀, (show j₀ ∈ mk0D.parties from every ▸ mem_univ _), al.clear.clean _, ?_⟩
      rw [ag, show Sealed.ages cc.log j₀ 0 = [] from List.filterMap_eq_nil_iff.2 fun e m => by
        rcases e with ⟨_, _, _, ⟨_, _ | ⟨_, _, _⟩⟩, _⟩ | _
        exacts [rfl, if_neg fun v => al.marks _ _ _ _ _ m _ rfl v.2, rfl]]
      exact (at₇.line _).1
    · refine ⟨⟨1, by decide⟩, show _ ∈ (task key).signers by rw [signers_eq]; simp, al.clear.clean _, ?_⟩
      rw [ag, show ages c₇.log ⟨1, by decide⟩ rid = [] from List.filterMap_eq_nil_iff.2 fun e m => by
        rcases e with ⟨_, _, _, ⟨_, _, _ | ⟨_, _, _⟩, _⟩, _⟩ | _
        exacts [rfl, if_neg fun v => ne (v.2.symm.trans ((at₇.marks _ _ _ _ _ m).2 _ rfl).2), rfl], List.append_nil]
      exact (atc.line _ rfl _).1
  have cap := capped (w := y.2.log) fun t rid v => (split v).imp_right (·.1)
  have stored : Stored y.2.log key := let ⟨i, run, x, q, l, m, e⟩ := at₇.stored j₀ _ (mem j₀); ⟨i, run, x, q, l, al.events ▸ List.mem_append_right _ m, e⟩
  have valid (msg) : fixed o ((layered W).verify y.2.log.pub (key.rho, high key.t) msg σ) = .pure True := by
    show fixed o (Prog.via _ _ : Prog _ _ Prop) = _
    rw [lifted o, show (fun z => o (.inl (.inl z))) = Chain.table from funext ho]
    erw [acc msg]
  obtain ⟨msg, new⟩ := Infinite.exists_notMem_finset (y.2.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none).toFinset
  obtain ⟨out, tw, -⟩ := twin_ran flat.1 nc (mute_whole (W := W) dec key ⟨4, 0, 0, {1, 2}⟩ N N' rr Sealed.Seen.j₀ p z) twin_start
  have shown := all_show (W := W) flat.1 nc dec key ⟨4, 0, 0, {1, 2}⟩ N N' rr Sealed.Seen.j₀ p z
  rw [end'] at out tw shown
  intro q
  have my := play_mem (o := o) (W := W) rfl q
  have won : fixed o (forged (key, msg, σ) (RealKem.plain (ran o q (start W)).2)) = .pure True := by
    show fixed o ((layered W).verify _ _ msg σ >>= _) = _
    rw [fixed_bind, tw.log, valid, PMF.pure_bind]
    refine congrArg PMF.pure (eq_true ⟨trivial, stored, fun ⟨key', S, ts, _, _, _, _, _, big, ap⟩ => ?_, budget, cap⟩)
    obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) big.ge)
    obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
    exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))
  have seen : fixed o (RealKem.exposed W (.key key 0) (RealKem.plain (ran o q (start W)).2)) = .pure True := by
    refine congrArg PMF.pure (eq_true ⟨⟨tw.log ▸ stored, ⟨?_, ?_⟩, ?_⟩, tw.log ▸ budget, tw.log ▸ cap⟩)
    · simp [size]
    · simp [size]
    · rw [hT0, show o (.inl (.inl (Box.Ora.a key.rho))) = (0 : Mat) from like _ trivial]; funext k; simp [Common.image, Mat.app, modq, ringMul]
  refine ⟨_, my, σ, by rw [out, res]; rfl, ?_⟩
  dsimp only
  rw [tw.log, tw.state]
  refine ⟨budget, cap, stored, ⟨key, (task key).signers, [0], stored, rfl, rfl, rfl, by rw [home, duo0_on0]; exact subset_univ _,
    by rw [home, signers_eq]; decide, fun j _ => ?_⟩, fun i => let ⟨_, _, _, _, m, ne⟩ := shown i; tw.made _ _ _ _ _ m ne, fun i v => ?_, valid _, seen, msg, won, forges my won⟩
  · obtain ⟨run, v⟩ := al.approved j z (by rw [(atc.state j).2.1]; exact .head _)
    exact ⟨j, rfl, run, (al.started ..).2 v⟩
  · exact ⟨_, (al.procs i 0).trans (by rw [(atc.state i).2.2]; rfl), rel i v⟩
end MoulinHelped.Sealed.Keys.Seen.Stand
