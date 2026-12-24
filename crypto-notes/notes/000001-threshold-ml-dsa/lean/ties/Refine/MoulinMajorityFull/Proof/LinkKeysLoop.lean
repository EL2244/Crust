import Refine.MoulinMajorityFull.Proof.LinkKeys
open Common MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem keys_blockAt_set (l w : List U8) (o q : ℕ) (hw : w.length = 64) (hl : 64 * o + 64 ≤ l.length) :
    blockAt 64 q (bytes (l.take (64 * o) ++ (w ++ (l.drop (64 * o)).drop 64))) =
      if q = o then bytes w else blockAt 64 q (bytes l) := by
  have e : ∀ n, (l.take (64 * o) ++ (w ++ (l.drop (64 * o)).drop 64))[n]? =
      if 64 * o ≤ n ∧ n < 64 * o + 64 then w[n - 64 * o]? else l[n]? := by
    intro n
    have ht : (l.take (64 * o)).length = 64 * o := by simp; omega
    rw [List.getElem?_append, ht]
    split_ifs with a b b
    · omega
    · rw [List.getElem?_take, if_pos a]
    · rw [List.getElem?_append, hw, if_pos (by omega)]
    · rw [List.getElem?_append, hw, if_neg (by omega), List.getElem?_drop, List.getElem?_drop]; congr 1; omega
  apply List.ext_getElem?
  intro i
  simp only [blockAt, bytes, List.getElem?_take, List.getElem?_drop, List.getElem?_map, e]
  split_ifs with h1 h2 h3 <;> first | rfl | omega | skip
  · subst h3; rw [show 64 * q + i - 64 * q = i by omega, List.getElem?_map]
  · rw [List.getElem?_take, if_pos h1, List.getElem?_drop, List.getElem?_map]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [hw]; omega)]; rfl
  · rw [List.getElem?_take, if_neg h1]

omit X in
theorem keys_partnersOf_at {t : MoulinMajority.Task G} (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) {k : ℕ}
    (hk : k < (partnersOf t p).length) :
    ∃ h : (partnersOf t p)[k] < (allParties t).length, (partnersOf t p)[k] ≠ p ∧
      (allParties t)[(partnersOf t p)[k]] ∈ t.partners (allParties t)[p] := by
  have e := congrArg (·[k]?) (partnersOf_parties ht hp)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some] at e
  have hk' : k < (t.partners (allParties t)[p]).length := by
    have := congrArg List.length (partnersOf_parties ht hp); simp at this; omega
  rw [List.getElem?_eq_getElem hk'] at e
  simp only [Option.map_some, Option.some.injEq] at e
  rw [List.getElem?_eq_some_iff] at e
  obtain ⟨hl, he⟩ := e
  refine ⟨hl, ?_, by rw [he]; exact List.getElem_mem hk'⟩
  have m := List.getElem_mem hk
  unfold partnersOf at m
  exact ((List.nodup_range' ..).mem_erase_iff.1 m).1
omit X in
theorem keys_partnersOf_nodup (t : MoulinMajority.Task G) (p : ℕ) : (partnersOf t p).Nodup := by
  unfold partnersOf; exact (List.nodup_range' ..).erase _

omit X in
theorem keys_setSlice_eq {α : Type} (l w : List α) (i : ℕ) (hw : i + w.length ≤ l.length) :
    l.setSlice! i w = l.take i ++ w ++ l.drop (i + w.length) := by
  unfold List.setSlice!
  simp only [min_eq_left (by omega : w.length ≤ l.length - i), List.take_of_length_le (le_refl _)]

theorem key_run_loop_spec {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s)
    (hb : ¬ H.bare) (hn : H.l.n ≠ 0) (hk64 : ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64)
    (partners : alloc.vec.Vec Usize) (hp : nats partners.val = partnersOf H.l.task x.place.val)
    (keys : secret.Secret (alloc.vec.Vec U8)) (k : Usize) (hk : k.val ≤ (partnersOf H.l.task x.place.val).length)
    (hlen : keys.val.length = 64 * (allParties H.l.task).length)
    (hinv : ∀ k' < k.val, blockAt 64 (partnersOf H.l.task x.place.val)[k']! (bytes keys.val) =
      keyRuns H (placeParty H.l.task (partnersOf H.l.task x.place.val)[k']! H.l.party)) :
    link.Link.key_run_loop x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals
      keys partners k ⦃ r => r.val.length = 64 * (allParties H.l.task).length ∧
        ∀ k' < (partnersOf H.l.task x.place.val).length, blockAt 64 (partnersOf H.l.task x.place.val)[k']! (bytes r.val) =
          keyRuns H (placeParty H.l.task (partnersOf H.l.task x.place.val)[k']! H.l.party) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hplen : partners.val.length = (partnersOf H.l.task x.place.val).length := by
    have := congrArg List.length hp; simp only [nats, List.length_map] at this; exact this
  unfold link.Link.key_run_loop
  refine loop.spec_decr_nat (fun y => (partnersOf H.l.task x.place.val).length - y.2.val)
    (fun y => y.2.val ≤ (partnersOf H.l.task x.place.val).length ∧ y.1.val.length = 64 * (allParties H.l.task).length ∧
      ∀ k' < y.2.val, blockAt 64 (partnersOf H.l.task x.place.val)[k']! (bytes y.1.val) =
        keyRuns H (placeParty H.l.task (partnersOf H.l.task x.place.val)[k']! H.l.party)) _ _ _ ?_ ⟨hk, hlen, hinv⟩
  rintro ⟨ks, kk⟩ ⟨a1, a2, a3⟩
  unfold link.Link.key_run_loop.body
  dsimp only at *
  split
  · rename_i lt
    have lt' : kk.val < (partnersOf H.l.task x.place.val).length := by scalar_tac
    obtain ⟨hoN, hoP, hoS⟩ := keys_partnersOf_at f.task hpl lt'
    step as ⟨other, ho1⟩
    have hov : other.val = (partnersOf H.l.task x.place.val)[kk.val] := by
      have := congrArg (·[kk.val]?) hp
      simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (by omega : kk.val < partners.val.length),
        List.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq] at this
      rw [ho1]; exact this
    step with link.lower_first_spec x.place other as ⟨lf, hlf⟩
    have l2 : lf.val.length = 2 := by simp
    step as ⟨low, hlow⟩
    step as ⟨high, hhigh⟩
    have vl : low.val = min x.place.val other.val := by
      have := congrArg (·[0]?) hlf; simp only [List.getElem?_map] at this
      rw [hlow]; simpa [List.getElem?_eq_getElem (by omega : 0 < lf.val.length)] using this
    have vh : high.val = max x.place.val other.val := by
      have := congrArg (·[1]?) hlf; simp only [List.getElem?_map] at this
      rw [hhigh]; simpa [List.getElem?_eq_getElem (by omega : 1 < lf.val.length)] using this
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with quorum_part_spec f.ok f.task f.points hc low (by rw [vl]; omega) as ⟨p1, h1⟩
    step with quorum_part_spec f.ok f.task f.points hc high (by rw [vh]; omega) as ⟨p2, h2⟩
    simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    have hmax : ks.val.length ≤ Usize.max := ks.property
    step as ⟨i5, hi5⟩
    have hoN' : other.val < (allParties H.l.task).length := by rw [hov]; exact hoN
    have hkl : 64 * other.val + 64 ≤ ks.val.length := by rw [a2]; omega
    step as ⟨s2, back2, hs2, hback2, hb2⟩
    step as ⟨key1, back1, hk1, hb1, hb1'⟩
    · scalar_tac
    have erec : link.Link.mk x.line x.quorum x.place x.keys x.rid x.digest x.round x.run_keys x.seeds x.mode x.passed x.deals = x := rfl
    rw [erec]
    have hj : (allParties H.l.task)[other.val] ∈ H.l.task.partners H.l.party := by
      rw [← hseat]; simp only [hov]; exact hoS
    have hne : (allParties H.l.task)[other.val] ≠ H.l.party := by
      rw [← hseat]; intro e; exact hoP (by rw [← hov]; exact (List.Nodup.getElem_inj_iff (allParties_nodup f.task)).1 e)
    step with link.Link.key_spec hx hb other (partyOfPlace_get hoN') hne (hk64 _ hj) as ⟨s3, hs3⟩
    simp only [Std.lift, bind_tc_ok]
    step with prf_spec s3 (spells_toStr "run" (by decide +kernel)) _ as ⟨s8, hs8⟩
    step with ReadsAt.fill (Opens.at hs8) key1 (by scalar_tac) as ⟨r8, hkey2, hr8⟩
    step as ⟨k1, hk1'⟩
    have hl1 : key1.val.length = 64 := by scalar_tac
    have hl2 : hkey2.val.length = 64 := by
      have := congrArg List.length hr8
      simp only [bytes, List.length_map, Stream.read, List.length_range] at this
      rw [this, hl1]
    have hs2l : s2.val.length = ks.val.length - 64 * other.val := by rw [hs2, List.length_drop, hi5, hrk]
    have ev : (back2 (back1 hkey2)).val = ks.val.take (64 * other.val) ++ (hkey2.val ++ (ks.val.drop (64 * other.val)).drop 64) := by
      have ein : s2.val.setSlice! 0 hkey2.val = hkey2.val ++ s2.val.drop 64 := by
        rw [keys_setSlice_eq s2.val hkey2.val 0 (by rw [hl2, hs2l]; omega)]
        simp [hl2]
      have wl : (hkey2.val ++ s2.val.drop 64).length = ks.val.length - i5.val := by
        rw [List.length_append, List.length_drop, hl2, hs2l, hi5, hrk]; omega
      have hi5' : i5.val = 64 * other.val := by rw [hi5, hrk]
      have hw5 : i5.val + (hkey2.val ++ s2.val.drop 64).length ≤ ks.val.length := by rw [wl]; omega
      have hd5 : ks.val.length ≤ i5.val + (hkey2.val ++ s2.val.drop 64).length := by rw [wl]; omega
      rw [hb2, hb1', ein, keys_setSlice_eq ks.val (hkey2.val ++ s2.val.drop 64) i5.val hw5,
        List.drop_eq_nil_of_le hd5, List.append_nil, hs2, hi5']
    have elen : (back2 (back1 hkey2)).val.length = 64 * (allParties H.l.task).length := by
      rw [ev]; simp only [List.length_append, List.length_take, List.length_drop, hl2]; omega
    refine ⟨by omega, elen, ?_, by omega⟩
    intro k' hk'
    have hk'l : k' < (partnersOf H.l.task x.place.val).length := by omega
    rw [ev, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk'l, Option.getD_some,
      keys_blockAt_set _ _ _ _ hl2 hkl]
    split_ifs with e
    ·
      have kk' : k' = kk.val := by
        by_contra c
        exact c ((keys_partnersOf_nodup _ _).getElem_inj_iff.1 (e.trans hov)) |>.elim
      subst kk'
      rw [← hov, placeParty_eq _ hoN']
      have hr := hx.sid hn
      have hnum := number_lt_iff f.ok f.task hpl hoN'
      rw [hseat] at hnum
      have hne' : other.val ≠ x.place.val := by rw [hov]; exact hoP
      unfold keyRuns Link.ends
      rw [if_pos hj, hr8, hl1, hs3]
      rcases Nat.lt_or_gt_of_ne hne' with c | c
      · rw [if_neg (fun h => absurd (hnum.1 h) (by omega))]
        rw [min_eq_right c.le] at vl; rw [max_eq_left c.le] at vh
        simp only [vl] at h1; simp only [vh, hseat] at h2
        simp [parts, Array.to_slice, Array.make, pads_vec_deref_val, h1, h2, hr]
      · rw [if_pos (hnum.2 c)]
        rw [min_eq_left c.le] at vl; rw [max_eq_right c.le] at vh
        simp only [vl, hseat] at h1; simp only [vh] at h2
        simp [parts, Array.to_slice, Array.make, pads_vec_deref_val, h1, h2, hr]
    · have kk' : k' < kk.val := by
        rcases Nat.lt_or_ge k' kk.val with c | c
        · exact c
        · exfalso; exact e (by rw [hov]; congr 1; omega)
      have := a3 k' kk'
      rwa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk'l, Option.getD_some] at this
  · rename_i ge
    have e : kk.val = (partnersOf H.l.task x.place.val).length := by scalar_tac
    simp only [spec_ok]
    exact ⟨a2, fun k' hk' => a3 k' (by omega)⟩

theorem key_run_full {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (hk : ¬ H.bare → ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64) :
    x.key_run ⦃ x' => x'.line = x.line ∧ x'.passed = x.passed ∧ x'.keys = x.keys ∧ (H.bare → x' = x) ∧
      (¬ H.bare → LinkIs x' { H with runs := keyRuns H } s) ⦄ := by
  obtain ⟨hpl, hseat⟩ := place_of hx
  have hc := hx.group
  have hm := hx.mode
  have hrk : link.RUN_KEY.val = 64 := by simp [link.RUN_KEY]
  have hN := allParties_length_le f.ok f.task
  have hbig := Code.usize_big
  unfold link.Link.key_run
  split
  · rename_i e
    have hbare : H.bare := by
      by_contra c
      have : x.mode.val = 2 := by rw [e]; simp [link.REPLAYS]
      rw [hm] at this; unfold modeOf at this; split_ifs at this; simp_all
    simp [hbare]
  · rename_i e
    have hb : ¬ H.bare := by
      intro c
      apply e
      have h2 : x.mode.val = 2 := by rw [hm]; simp [modeOf, c]
      have h3 : link.REPLAYS.val = 2 := by simp [link.REPLAYS]
      exact UScalar.eq_of_val_eq (h2.trans h3.symm)
    simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step with quorum_len_spec hc f.small as ⟨n, hnl⟩
    have hnl' : n.val = (allParties H.l.task).length := by simp [allParties, hnl]
    step as ⟨i1, hi1⟩
    step as ⟨v, hv⟩
    simp only [secret.Secret.new, bind_tc_ok]
    step with quorum_partners_spec hc f.small x.place as ⟨ps, hps⟩
    step with key_run_loop_spec f hx hb hn (hk hb) ps hps v 0#usize (by simp) (by simp [hv, hi1, hrk, hnl']) (by simp) as ⟨keys1, hk1, hk2⟩
    refine ⟨fun c => absurd c hb, fun _ => ⟨hx.group, hx.place, hx.keys, hx.sid, hx.digest, hx.round, ?_,
      fun c => absurd c hl, hx.early, hx.seeds, hx.mode, hx.showing⟩⟩
    intro _ _ p j hpj hj
    dsimp only at hpj hj ⊢
    have e := partnersOf_parties f.task hpl
    rw [hseat] at e
    obtain ⟨k', hk', hkj⟩ := List.getElem_of_mem hj
    have hl' : (partnersOf H.l.task x.place.val).length = (H.l.task.partners H.l.party).length := by
      have := congrArg List.length e; simpa using this
    have hk'' : k' < (partnersOf H.l.task x.place.val).length := by omega
    have e2 := congrArg (·[k']?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk'', List.getElem?_eq_getElem hk', Option.map_some, hkj] at e2
    have hpj' : (allParties H.l.task)[p]? = some j := hpj
    obtain ⟨hpl', hpv⟩ := List.getElem?_eq_some_iff.1 hpj'
    have hpe : (partnersOf H.l.task x.place.val)[k'] = p := by
      rw [← hpj'] at e2
      obtain ⟨h1, _⟩ := List.getElem?_eq_some_iff.1 hpj'
      have h2 : (partnersOf H.l.task x.place.val)[k'] < (allParties H.l.task).length := by
        rcases h : (allParties H.l.task)[(partnersOf H.l.task x.place.val)[k']]? with _ | y
        · rw [h] at e2; simp [List.getElem?_eq_getElem h1] at e2
        · exact (List.getElem?_eq_some_iff.1 h).1
      rw [List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h1, Option.some.injEq] at e2
      exact (List.Nodup.getElem_inj_iff (allParties_nodup f.task)).1 (Option.some.inj e2)
    have := hk2 k' hk''
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk'', Option.getD_some, hpe] at this
    rw [this, placeParty_eq _ hpl', hpv]
theorem key_run_main {x : link.Link} {H : Here G} {s : Stage} (f : LinkFits H.l.task) (hx : LinkIs x H s) (hl : s ≠ .committed) (hn : H.l.n ≠ 0)
    (hk : ¬ H.bare → ∀ j ∈ H.l.task.partners H.l.party, (H.keys j).length = 64) :
    x.key_run ⦃ x' => x'.line = x.line ∧ x'.passed = x.passed ∧ (H.bare → x' = x) ∧
      (¬ H.bare → LinkIs x' { H with runs := keyRuns H } s) ⦄ :=
  spec_mono (key_run_full f hx hl hn hk) fun _ h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
omit X in
theorem seeds_flatten_block (L : List Bytes) (h : ∀ y ∈ L, y.length = 64) (c : ℕ) (hc : c < L.length) :
    (L.flatten.drop (64 * c)).take 64 = L[c] := by
  induction L generalizing c with
  | nil => simp at hc
  | cons y L ih =>
    have hy := h y (by simp)
    cases c with
    | zero => simp [List.take_append_of_le_length (by omega : 64 ≤ y.length), List.take_of_length_le (by omega : y.length ≤ 64)]
    | succ c =>
      rw [List.flatten_cons, show 64 * (c + 1) = y.length + 64 * c by rw [hy]; ring, List.drop_append]
      simp only [List.drop_eq_nil_of_le (by omega : y.length ≤ y.length + 64 * c), List.nil_append, Nat.add_sub_cancel_left]
      simpa using ih (fun z hz => h z (by simp [hz])) c (by simpa using hc)
omit X in
theorem seeds_flatten_length (L : List Bytes) (h : ∀ y ∈ L, y.length = 64) : L.flatten.length = 64 * L.length := by
  induction L with
  | nil => simp
  | cons y L ih => simp [h y (by simp), ih (fun z hz => h z (by simp [hz]))]; ring

end Refine.MoulinMajorityFull
