import MoulinMajority.Sealed.Keys.Witness.Once
import MoulinMajority.Sealed.Keys.Witness.Batch
/-! # The network makes a key and signs -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types pairOf holding)
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named
open MoulinMajority.Witness.More MoulinMajority.Linking.Mch
open Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-- The key of Witness/Correct, with wide integers 0. -/
theorem key_zero (g : Oracles) (hA : ∀ rho c j k, g (Ora.a rho) c j k = 0) : ∃ T δ N κ key, let u := keepK T δ keyR N (fun _ => κ) fun _ => 0
    KeyEarly T δ keyR N (fun _ => κ) ∧ KeyLate g T δ keyR N (fun _ => κ) (fun _ => 0) 5 key ∧ key.t = 0 ∧
    (∀ j, Ask.store key (shareOf (firstLate g mk0 univ u (D mk0 T δ keyR N))) ∈ (lateAt g mk0 univ u (keyQ mk0 (D mk0 T δ keyR N)) 4 j).1) ∧
    ∃ c : ℕ → Vals, c 0 = 0 ∧ ∀ j, shareOf (firstLate g mk0 univ u (D mk0 T δ keyR N)) (u j) = curve 1 c ((trio 1).point j) := by
  obtain ⟨δ, hδ⟩ := exists_dith
  have hnonce : ∀ j, (keyR 0).nonces j = .inl j.val ∧ ∀ j' i, (keyR 0).nonces j' = .inl i → i < 3 := fun j =>
    ⟨rfl, fun j' i h => by
      simp only [keyR, if_true, Sum.inl.injEq] at h
      have := j'.2; simp [trio] at this; omega⟩
  obtain ⟨T, N, κ, hT, he⟩ := key_early_of' planned shifts sg0 sg0_ne δ hδ keyR hnonce rfl fun t htm T hT =>
    program_sure_make t 0 htm _ fun n h1 h2 => (hT n h2).trans (sg0_gate n h1)
  have hold : mk0.parties = univ := trio_on_zero
  have hz : ZeroKeep mk0 (keepK T δ keyR N (fun _ => κ) fun _ => 0) := Witness.zero_out _ mk0 0 _ _ ⟨0, by decide⟩ κ _ _ (trio_ok 1) rfl mk0_ok
    (agree_ownOf mk0 T (dithOf mk0 δ)) (replies_true mk0 (own' mk0 T δ) keyR fun _ => ⟨rfl, empty_subset _⟩) (he.done _) hT
    (pad_cancel_all mk0 T δ (dealers_all mk0 rfl (by rw [hold]; rfl))) fun j _ => keepOn_eq rfl 0 T δ keyR he.long κ j
  have ne : (univ : Finset (Party (trio 1))).Nonempty := ⟨⟨0, by decide⟩, mem_univ _⟩
  have hnf := (late_goes _ g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl rfl ne hA hz).nofail
  obtain ⟨key, hhome, -, hT0, hst, hrep⟩ := store_T g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok rfl ne hA hz
  obtain ⟨c, hc0, hc⟩ := share_zero g mk0 univ _ (D mk0 T δ keyR N) (trio_ok 1) mk0_ok hz
  exact ⟨T, δ, N, _, key, he, key_late_of' (fun _ => Witness.wide_zero _) hnf (fun j => ⟨4, by omega, _, hst j⟩)
    (fun j => ⟨5, le_rfl, hrep j⟩) hhome, hT0, hst, c, hc0, fun j => hc j (by rw [hold]; exact mem_univ _)⟩
/-- The network makes the key, and each machine holds its share. -/
theorem made_key : ∃ (key : KeyInfo) (xs : _) (w : _) (s : _) (cy : ℕ → Vals) (W : Wire (trio 1)) (dec : _) (T : Table (trio 1)) (N : ℕ), key.committee = 0 ∧ key.t = 0 ∧
    Path Task.plan fineTable Play.init xs (w, (s, false)) ∧ BatchBase (w, (s, false)) key ∧ cy 0 = 0 ∧
    (∀ j, s.share (tb key) j = some (curve 1 cy ((trio 1).point j))) ∧ Undoes W dec ∧ ∀ T' o, Akin (table fineTable T T') o → ∃ c a rc, ∃ ring : Party (trio 1) → Ring (trio 1),
      ran o (making W dec N) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c) ∧ At c mk0 0 a rc ∧
      ∀ j, (rc j).lookup key = some (curve 1 cy ((trio 1).point j), ring j) := by
  obtain ⟨T, δ, N, κ, key, he, hl, hT0, hst, cy, c0, hc⟩ := key_zero fineTable fun _ _ _ _ => rfl
  obtain ⟨xs, w, s, hp, -, -, hs, -, hfit, hfrom⟩ := key_fits_from he hl
  have sh (j) : s.share (tb key) j = some (curve 1 cy ((trio 1).point j)) := by
    obtain ⟨v, hv⟩ := hs j (mem_sdiff.2 ⟨by rw [trio_on_zero]; exact mem_univ _, notMem_empty _⟩)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, hv, by simp⟩ : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have e : x.1 = j := by have := List.find?_some hx; exact (of_decide_eq_true this).1
    simp only [State.share, Task.parties, mem_univ, if_true, hx, Option.map_some]
    rw [hfrom x (List.mem_of_find?_eq_some hx), e, hc]
  obtain ⟨⟨W, dec, hW⟩, -, slim, -⟩ := decodes (trio 1) (trio_ok 1) (by decide)
  refine ⟨key, xs, w, s, cy, W, dec, T, N, hl.home, hT0, hp.1, hfit, c0, sh, hW, fun T' o' like => ?_⟩
  obtain ⟨p, rfl⟩ := akin_over like
  set o := laid fineTable p
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by have := he.long; omega⟩
  let u := keepK T δ keyR (n + 1 + 1) (fun _ => κ) fun _ => 0
  let D₀ := D mk0 T δ keyR (n + 1 + 1)
  have fit : Fit W o dec T δ keyR (n + 1 + 1) := ⟨akin_flat like, trio_on_zero, rfl, mk0_ok, hW, akin_wide like, akin_name like _, fun _ _ _ => (akin_streams like ..).trans (if_pos rfl),
    he.calm, fun k v => if_neg v, fun i => (slim 0 i mk0_ok).1⟩
  have hu (j) : u j = κ.out j (own' (born (trio 1)) T δ j) + Pi.single .pad (padOver j (born (trio 1)).parties (own' (born (trio 1)) T δ j).streams .online) +
      Pi.single .wideMask 0 := by
    simp only [u, keepK, entryAt, Nat.add_sub_cancel, own_ge_two mk0 T δ keyR rfl he.long j, Pi.zero_apply]
    rw [passed_zero (P := []) nofun, Pi.zero_apply, add_zero]
  have brief (j) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := keyR) (n := n + 1 + 1) (by omega) j
    have := yields_after (slim 0 j mk0_ok).2.1 γ
    rw [← e, he.done j] at this
    simpa [Brief, hu] using this j (own' (born (trio 1)) T δ j)
  obtain ⟨x₁, c₁, e₁, b₁⟩ := meet_ran fit fun j => let ⟨k, e⟩ := after_one mk0 T δ keyR j rfl; ⟨_, k, rfl, e, e⟩
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fit n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (D₀ := D₀) fit (Nat.succ_ne_zero _) he.done hu (by
    have := L_head mk0 T δ keyR (n + 1)
    simp only [D₀, D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl) brief b₂
  have round (k) (hk : k + 1 < 5) {sp e ks} (hs : (keyKinds mk0).drop k = (e, sp) :: ks) {d l c x} (b : After (W := W) o dec u D₀ k d l c x) :=
    late_round fit hl.calm hk brief (Sealed.Seen.spread_of (q := steps o u D₀ k) ⟨0, by decide⟩
      (fun j => let ⟨s, k', e, _⟩ := hl.calm.fly k (by omega) j (mem_univ _); ⟨s, k', e⟩) fun j => hs ▸ kinds_lq mk0 fineTable univ u D₀ k j) b
  obtain ⟨x₄, c₄, e₄, b₄⟩ := round 0 (by decide) rfl b₃
  obtain ⟨x₅, c₅, e₅, b₅⟩ := round 1 (by decide) rfl b₄
  obtain ⟨x₆, c₆, e₆, b₆⟩ := round 2 (by decide) rfl b₅
  obtain ⟨x₇, c₇, e₇, a₇, rc, at₇, s₇, -⟩ := round 3 (by decide) rfl b₆
  have made : ran o (making W dec (n + 1 + 1)) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c₇) := by
    refine (ran_then o e₁).trans ?_
    rw [Sealed.Seen.relays_succ, Sealed.Seen.relays_succ, Sealed.Seen.relays_succ]
    simp only [via_bind]
    exact (ran_then o ((ran_then o ((ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅)).trans e₆)).trans ((ran_then o e₇).trans rfl)
  have look (j) : ∃ ring, (rc j).lookup key = some (curve 1 cy ((trio 1).point j), ring) := by
    have all (y) (m : y ∈ rc j) : y.2.1 = curve 1 cy ((trio 1).point j) := by
      have : (y.1, y.2.1) ∈ (rc j).map fun y => (y.1, y.2.1) := List.mem_map.2 ⟨y, m, rfl⟩
      rw [(s₇ j).2.2] at this
      simp only [List.nil_append, List.mem_append, Option.mem_toList] at this
      rcases this with ((v | v) | v) | v <;> obtain ⟨sh, m, e⟩ := first_mem v <;> exact e.trans (by rw [store_share _ _ _ _ _ m]; exact hc j)
    have : (key, shareOf (firstLate fineTable mk0 univ u D₀) (u j)) ∈ (rc j).map fun y => (y.1, y.2.1) := by
      rw [(s₇ j).2.2]; exact List.mem_append_right _ (Option.mem_toList.2 ((once_late fineTable mk0 univ u D₀ j (u j) 4).2 _ _ (hst j)))
    obtain ⟨y, m, e⟩ := List.mem_map.1 this
    obtain ⟨v, e'⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨y, m, by simp [show y.1 = key from congrArg Prod.fst e]⟩ : ((rc j).lookup key).isSome)
    exact ⟨v.2, e'.trans (congrArg (fun x => some (x, v.2)) (all _ (lookup_mem e')))⟩
  choose ring look using look
  exact ⟨c₇, a₇, rc, ring, made, at₇, look⟩
theorem lifted (o : Tables G) (p : X α) : fixed o (p.via fun z => .ask (.inl (.inl z)) .ret) = fixed (fun z => o (.inl (.inl z))) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact ih _
theorem stores_signs : Stores ∧ Signs := by
  obtain ⟨key, xs, w, s, cy, W, dec, T, N, home, hT0, hp, hfit, c0, sh, hW, made⟩ := made_key
  obtain ⟨T', N', batch⟩ := Sealed.Seen.Again.signs home hT0 hp hfit c0 sh hW.narrow
  let z : Request (types (trio 1) Unit) := ⟨holding (trio 1) Unit (formOf W).level [key] key, univ, [], .attempts [0]⟩
  refine (fun h => ⟨⟨trio 1, W, dec, table fineTable T T', N, key, trio_ok 1, rfl, trio_on_zero, by decide, hW, fun o like => And.left (h o like)⟩,
    trio 1, W, dec, table fineTable T T', key, N, N', batchReplies, z, trio_ok 1, rfl, by decide, hW, rfl, fun o like => And.right (h o like)⟩) fun o like => ?_
  obtain ⟨c₇, a₇, rc, ring, made, at₇, look⟩ := made T' o like
  have flat : Flat o ∧ Named o := ⟨akin_flat like, fun _ _ _ _ => (akin_name like ..).trans_ne one_ne⟩
  have ho (z) : o (.inl (.inl z)) = fineTable z := like _ trivial
  obtain ⟨σ, cc, ac, all, atc, acc⟩ := batch (inner o) (funext ho) (fun x y z i c => (congrArg (ditherAt i) (like (.inl (.inr (.dither x y z i c))) trivial)).trans
    (ditherAt_zero i)) fun _ _ _ a b => (akin_streams like ..).trans (if_neg ((akin_name like (tb key) _).trans_ne one_ne))
  have mem (j) := lookup_mem (look j)
  have every : mk0.parties = univ := trio_on_zero
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  have capped {w : Log (layered W)} (h : ∀ t rid, Ran w t rid → t = mk0 ∧ rid = 0 ∨ t = tb key) : Capped w :=
    by
    refine ⟨(Set.ncard_le_ncard (t := {0}) fun rid v => ?_).trans (by rw [Set.ncard_singleton]; rfl), ?_⟩
    · obtain ⟨_, v⟩ := v; exact (h _ _ v).elim (·.2) nofun
    refine (Set.ncard_le_ncard (t := ∅) fun rid v => ?_).trans (by rw [Set.ncard_empty]; exact Nat.zero_le _)
    obtain ⟨_, _, _, v⟩ := v; exact (h _ _ v).elim (nomatch ·.1) nofun
  have ran₇ (t rid) (v : Ran c₇.log t rid) : t = mk0 ∧ rid = 0 := let ⟨_, _, _, _, _, _, m, e⟩ := v; (at₇.marks _ _ _ _ _ m).2 _ e
  refine ⟨⟨_, play_mem rfl _, ?_⟩, ?_⟩
  · rw [made]
    refine ⟨fun t rid v => ?_, capped fun t rid v => .inl (ran₇ t rid v), at₇.stored j₀ _ (mem j₀), fun i => by rw [(at₇.state i).2.1, look]; rfl⟩
    obtain ⟨rfl, rfl⟩ := ran₇ t rid v
    exact ⟨j₀, mem_union_left _ (every ▸ mem_univ _), at₇.clear.clean _, (at₇.line _).1⟩
  obtain ⟨res, al⟩ := sims_network (n := 1) (key := key) (held := fun i => (curve 1 cy ((trio 1).point i), ring i)) (base := c₇.log.events) (o := o)
    flat dec 4 N' batchReplies z ⟨⟨([], ()), []⟩, fun i => (_, {}), ()⟩ c₇ ⟨at₇.clear, nofun, fun _ => rfl, fun i => (at₇.state i).1,
      fun i => by rw [(at₇.state i).2.1, look], fun i p => (at₇.state i).2.2.2 _ (by omega), nofun, nofun, nofun, rfl, fun _ _ _ _ _ m => nomatch (at₇.marks _ _ _ _ _ m).1⟩
  erw [all] at res al
  generalize hy : ran o ((network (formOf W) dec key 4 N' batchReplies z none).via (embed W 1)) c₇ = y at res al
  have end' : ran o (whole W dec key N N' batchReplies z) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = y := (ran_then o made).trans hy
  have split {t rid} (v : Ran y.2.log t rid) : t = mk0 ∧ rid = 0 ∨ t = tb key ∧ rid ≠ 0 := by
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
    · refine ⟨j₀, mem_union_left _ (every ▸ mem_univ _), al.clear.clean _, ?_⟩
      rw [ag, show Sealed.ages cc.log j₀ 0 = [] from List.filterMap_eq_nil_iff.2 fun e m => by
        rcases e with ⟨_, _, _, ⟨_, _ | ⟨_, _, _⟩⟩, _⟩ | _
        exacts [rfl, if_neg fun v => al.marks _ _ _ _ _ m _ rfl v.2, rfl]]
      exact (at₇.line _).1
    · refine ⟨⟨1, by decide⟩, mem_univ _, al.clear.clean _, ?_⟩
      rw [ag, show ages c₇.log ⟨1, by decide⟩ rid = [] from List.filterMap_eq_nil_iff.2 fun e m => by
        rcases e with ⟨_, _, _, ⟨_, _, _ | ⟨_, _, _⟩, _⟩, _⟩ | _
        exacts [rfl, if_neg fun v => ne (v.2.symm.trans ((at₇.marks _ _ _ _ _ m).2 _ rfl).2), rfl], List.append_nil]
      exact (atc.line _ one_ne_zero _).1
  have cap := capped (w := y.2.log) fun t rid v => (split v).imp_right (·.1)
  have stored : Stored y.2.log key := let ⟨i, run, x, q, l, m, e⟩ := at₇.stored j₀ _ (mem j₀); ⟨i, run, x, q, l, al.events ▸ List.mem_append_right _ m, e⟩
  have valid (msg) : fixed o ((layered W).verify y.2.log.pub (key.rho, high key.t) msg σ) = .pure True := by
    show fixed o (Prog.via _ _ : Prog _ _ Prop) = _
    rw [lifted o, show (fun z => o (.inl (.inl z))) = fineTable from funext ho]
    erw [acc msg]
  obtain ⟨msg, new⟩ := Infinite.exists_notMem_finset (y.2.log.events.filterMap fun | .step _ _ (.inl (.sign r)) _ _ => some r.msg | _ => none).toFinset
  refine ⟨_, play_mem rfl _, σ, by rw [end', res]; rfl, ?_⟩
  rw [end']
  refine ⟨budget, cap, stored, ⟨key, univ, [0], stored, rfl, by rw [home, trio_on_zero], by rw [home]; decide, fun j _ => ?_⟩, valid _, msg, ?_⟩
  · obtain ⟨run, v⟩ := al.approved j z (by rw [(atc.state j).2.1]; exact .head _)
    exact ⟨j, rfl, run, (al.started ..).2 v⟩
  show fixed o ((layered W).verify _ _ msg σ >>= _) = _
  rw [fixed_bind, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, stored, fun ⟨key', S, ts, _, _, _, big, ap⟩ => ?_, budget, cap⟩)
  obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 3) big)
  obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
  exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))
end MoulinMajority.Sealed.Keys.Seen
