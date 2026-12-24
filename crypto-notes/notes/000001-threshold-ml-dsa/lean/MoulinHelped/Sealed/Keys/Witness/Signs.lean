import MoulinHelped.Sealed.Keys.Witness.KeySome
import MoulinHelped.Sealed.Keys.Witness.Batch
/-! # The network makes a key and signs -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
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

def firstOnly (n : ℕ) : Broadcast duo0 := if n = 0 then { nonces := fun j => .inl (numbered (Task.keygen 0 : Task duo0) 0 j) } else {}
/-- The network makes the key, and each machine holds its share. -/
theorem made_key : ∃ (key : KeyInfo) (cy : ℕ → Vals) (W : Wire duo0) (dec : _) (T : Table duo0) (N : ℕ), key.committee = 0 ∧ key.t = 0 ∧
    W.Undoes dec ∧ ∀ T' o, Akin (table Chain.table T T') o → ∃ c a rc, ∃ ring : Party duo0 → Ring duo0,
      ran o (making W dec N) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c) ∧ At c mk0D 0 a rc ∧
      ∀ j, (rc j).lookup key = some (curve 1 cy (duo0.point j), ring j) := by
  have every : (born duo0).parties = univ := duo0_on0
  obtain ⟨T, δ, N, κ, key, u, cy, he, hu', -, calm, home, hT0, hst, -, hc⟩ := key_some duo0_ok rfl (born duo0) rfl mk0D_ok (by rw [every]; decide) firstOnly
    (fun j _ => ⟨rfl, fun j' i h => by
      cases h
      rw [numbered, zero_add, ← length_sort (· ≤ ·)]
      exact List.idxOf_lt_length_iff.2 ((mem_sort _).2 (every ▸ mem_univ j'))⟩) rfl Chain.table fun _ _ _ _ => rfl
  obtain ⟨⟨W, dec, hW⟩, slim, -⟩ := decodes duo0 duo0_ok (by decide)
  refine ⟨key, cy, W, dec, T, N, home, hT0, hW, fun T' o' like => ?_⟩
  obtain ⟨p, rfl⟩ := akin_over like
  set o := laid Chain.table p
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 + 1 := ⟨N - 2, by have := he.long; omega⟩
  let D₀ := D (born duo0) T δ firstOnly (n + 1 + 1)
  have mem (j) : j ∈ (born duo0).parties := every ▸ mem_univ j
  have fit : Fit W o dec T δ firstOnly (n + 1 + 1) := ⟨akin_flat like, every, rfl, mk0D_ok, hW, akin_wide like, akin_name like _, fun _ _ _ => (akin_streams like ..).trans (if_pos rfl),
    he.calm, fun k v => if_neg v, fun i => (slim 0 i mk0D_ok).1⟩
  have hu (j) : u j = κ.out j (own' (born duo0) T δ j) + Pi.single .pad (padOver j (born duo0).parties (own' (born duo0) T δ j).streams .online) +
      Pi.single .wideMask 0 := by rw [hu' j (mem j), Pi.single_zero, add_zero]
  have brief (j) : Brief (u j) := by
    obtain ⟨γ, e⟩ := after_engine (T := T) (δ := δ) (r := firstOnly) (n := n + 1 + 1) (by omega) j
    have := yields_after (slim 0 j mk0D_ok).2.1 γ
    rw [← e, he.done j (mem j)] at this
    simpa [Brief, hu] using this j (own' (born duo0) T δ j)
  rw [every] at calm hst hc
  obtain ⟨x₁, c₁, e₁, b₁⟩ := meet_ran fit fun j => let ⟨k, e⟩ := after_one (born duo0) T δ firstOnly j rfl; ⟨_, k, rfl, e, e⟩
  obtain ⟨x₂, c₂, e₂, b₂⟩ := before_steps fit n 1 one_ne_zero (by omega) b₁
  rw [Nat.add_comm 1 n] at b₂
  obtain ⟨x₃, c₃, e₃, b₃⟩ := commit_round (u := u) (D₀ := D₀) (κ := fun _ => κ) fit (Nat.succ_ne_zero _) (fun j => he.done j (mem j)) hu (by
    have := L_head (born duo0) T δ firstOnly (n + 1)
    simp only [D₀, D, Transcript.reply, List.reverse_reverse, Nat.sub_self, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, this]; rfl) brief b₂
  have round (k) (hk : k + 1 < 9) {sp e ks} (hs : (keyKinds (born duo0)).drop k = (e, sp) :: ks) {d l c x} (b : After (W := W) o dec u D₀ k d l c x) :=
    late_round fit calm hk brief (Sealed.Seen.spread_of (q := steps o u D₀ k) ⟨0, by decide⟩
      (fun j => let ⟨s, k', e, _⟩ := calm.fly k (by omega) j (mem_univ _); ⟨s, k', e⟩) fun j => hs ▸ kinds_lq (born duo0) Chain.table univ u D₀ k j) b
  obtain ⟨x₄, c₄, e₄, b₄⟩ := round 0 (by decide) rfl b₃
  obtain ⟨x₅, c₅, e₅, b₅⟩ := round 1 (by decide) rfl b₄
  obtain ⟨x₆, c₆, e₆, b₆⟩ := round 2 (by decide) rfl b₅
  obtain ⟨y₁, d₁, f₁, b₆⟩ := round 3 (by decide) rfl b₆
  obtain ⟨y₂, d₂, f₂, b₆⟩ := round 4 (by decide) rfl b₆
  obtain ⟨y₃, d₃, f₃, b₆⟩ := round 5 (by decide) rfl b₆
  obtain ⟨y₄, d₄, f₄, b₆⟩ := round 6 (by decide) rfl b₆
  obtain ⟨x₇, c₇, e₇, a₇, rc, at₇, s₇, -⟩ := round 7 (by decide) rfl b₆
  have five : ran o ((relays (formOf W) dec (.keygen 0) (fun _ => {}) (0 + 1 + 1 + 1 + 1 + 1) 0 x₆).via (embed W 0)) c₆ = (x₇, c₇) := by
    rw [Sealed.Seen.relays_succ, Sealed.Seen.relays_succ, Sealed.Seen.relays_succ, Sealed.Seen.relays_succ, Sealed.Seen.relays_succ]
    simp only [via_bind]
    exact (ran_then o ((ran_then o ((ran_then o ((ran_then o ((ran_then o (ran_pure o x₆ c₆)).trans f₁)).trans f₂)).trans f₃)).trans f₄)).trans e₇
  have made : ran o (making W dec (n + 1 + 1)) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c₇) := by
    refine (ran_then o e₁).trans ?_
    rw [Sealed.Seen.relays_succ, Sealed.Seen.relays_succ, Sealed.Seen.relays_succ]
    simp only [via_bind]
    exact (ran_then o ((ran_then o ((ran_then o ((ran_then o ((ran_then o e₂).trans e₃)).trans e₄)).trans e₅)).trans e₆)).trans ((ran_then o five).trans rfl)
  have look (j) : ∃ ring, (rc j).lookup key = some (curve 1 cy (duo0.point j), ring) := by
    have all (y) (m : y ∈ rc j) : y.2.1 = curve 1 cy (duo0.point j) := by
      have : (y.1, y.2.1) ∈ (rc j).map fun y => (y.1, y.2.1) := List.mem_map.2 ⟨y, m, rfl⟩
      rw [(s₇ j).2.2] at this
      simp only [List.nil_append, List.mem_append, Option.mem_toList] at this
      rcases this with ((((((v | v) | v) | v) | v) | v) | v) | v <;> obtain ⟨sh, m, e⟩ := first_mem v <;>
        exact e.trans (by rw [store_share _ _ _ _ _ m]; exact hc j (mem_univ j))
    have : (key, shareOf (firstLate Chain.table (born duo0) univ u D₀) (u j)) ∈ (rc j).map fun y => (y.1, y.2.1) := by
      rw [(s₇ j).2.2]; exact List.mem_append_right _ (Option.mem_toList.2 ((once_late Chain.table (born duo0) univ u D₀ j (u j) 8).2 _ _ (hst j)))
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
  obtain ⟨key, cy, W, dec, T, N, home, hT0, hW, made⟩ := made_key
  obtain ⟨T', N', rr, p, batch⟩ := Sealed.Seen.Again.signs (cy := cy) home hW
  let z : Request (types duo0 Unit) := ⟨holding duo0 Unit (formOf W).level [key] key, (task key).signers, [], .attempts [0]⟩
  refine (fun h => ⟨⟨duo0, W, dec, table Chain.table T T', N, key, duo0_ok, rfl, duo0_on0, by decide, hW, fun o like => And.left (h o like)⟩,
    duo0, W, dec, table Chain.table T T', key, ⟨4, 0, 0, {1, 2}⟩, N, N', rr, Sealed.Seen.j₀, p, z, duo0_ok, rfl, hW, ⟨_, helper key⟩, rfl, rfl, fun o like => And.right (h o like)⟩) fun o like => ?_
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
  have ran₇ (t rid) (v : Ran c₇.log t rid) : t = mk0D ∧ rid = 0 := let ⟨_, _, _, _, _, _, m, e⟩ := v; (at₇.marks _ _ _ _ _ m).2 _ e
  refine ⟨⟨_, play_mem rfl _, ?_⟩, ?_⟩
  · rw [made]
    refine ⟨fun t rid v => ?_, capped fun t rid v => .inl (ran₇ t rid v), at₇.stored j₀ _ (mem j₀), fun i => by rw [(at₇.state i).2.1, look]; rfl⟩
    obtain ⟨rfl, rfl⟩ := ran₇ t rid v
    exact ⟨j₀, (show j₀ ∈ mk0D.parties from every ▸ mem_univ _), at₇.clear.clean _, (at₇.line _).1⟩
  obtain ⟨res, al⟩ := sims_network (n := 1) (key := key) (K := ⟨4, 0, 0, {1, 2}⟩) (held := fun i => (curve 1 cy (duo0.point i), ring i)) (base := c₇.log.events) (o := o)
    flat dec N' rr Sealed.Seen.j₀ p z ⟨⟨([], ()), []⟩, fun i => (_, {}), ()⟩ c₇ ⟨at₇.clear, nofun, fun _ => rfl, fun i => (at₇.state i).1,
      fun i => by rw [(at₇.state i).2.1, look], fun i p => (at₇.state i).2.2.2 _ (by omega), nofun, nofun, nofun, rfl, fun _ _ _ _ _ m => nomatch (at₇.marks _ _ _ _ _ m).1⟩
  erw [all] at res al
  generalize hy : ran o ((network (formOf W) dec key ⟨4, 0, 0, {1, 2}⟩ N' rr Sealed.Seen.j₀ p z none none).via (embed W 1)) c₇ = y at res al
  have end' : ran o (whole W dec key ⟨4, 0, 0, {1, 2}⟩ N N' rr Sealed.Seen.j₀ p z) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = y := (ran_then o made).trans hy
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
  refine ⟨_, play_mem rfl _, σ, by rw [end', res]; rfl, ?_⟩
  rw [end']
  refine ⟨budget, cap, stored, ⟨key, (task key).signers, [0], stored, rfl, rfl, rfl, by rw [home, duo0_on0]; exact subset_univ _,
    by rw [home, signers_eq]; decide, fun j _ => ?_⟩, fun i v => ?_, valid _, msg, ?_⟩
  · obtain ⟨run, v⟩ := al.approved j z (by rw [(atc.state j).2.1]; exact .head _)
    exact ⟨j, rfl, run, (al.started ..).2 v⟩
  · exact ⟨_, (al.procs i 0).trans (by rw [(atc.state i).2.2]; rfl), rel i v⟩
  show fixed o ((layered W).verify _ _ msg σ >>= _) = _
  rw [fixed_bind, valid, PMF.pure_bind]
  refine congrArg PMF.pure (eq_true ⟨trivial, stored, fun ⟨key', S, ts, _, _, _, _, _, big, ap⟩ => ?_, budget, cap⟩)
  obtain ⟨j, m⟩ := card_pos.1 (lt_of_lt_of_le (by decide : 0 < 2) big.ge)
  obtain ⟨i, -, run, _, _, m⟩ := ap j (mem_sdiff.2 ⟨m, notMem_empty _⟩)
  exact new (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, m, rfl⟩))
end MoulinHelped.Sealed.Keys.Seen
