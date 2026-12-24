import Refine.MoulinSealedBound.Inner.Early
open Common MoulinMajority
/-! # The three rounds past the commit point -/
noncomputable section
namespace Refine.Moulin.Shut
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Prep Refine.Moulin.Circ Refine.Moulin.Pts
variable {G : Setup} {X : Tables} {H H' : Here G} {x : Cut G} {key : KeyInfo} {share : Vals} {s : prepare.Prepare prepare.Either}
  {early : Bool} {skew : ℕ} {ch : channel.Channel} {keep : OutputShares} {word : Vals} {told : ℕ → Option (ℕ → Moulin.Fp)} {o : prepare.Outputs} {n : ℕ}

/-- A reply on a channel whose fields are those of an unsealed batch. -/
theorem take_late (hc : ChannelIs .live early skew (bareCh ch) H) (hw : Waits X .live (bareCh ch) H) (hf : Flies .live H) (hn : H.l.n ≠ 0)
    (ht : ch.tail.val ≠ []) (y : Slice U8) : ∃ r c, channel.Channel.take (X := X.ext) ch y = ok (r, c) ∧
      match H.testAt X (unframe (bytes y.val)).1 (unframe (bytes y.val)).2 with
      | .error (a, w) => ∃ b, r = .Err b ∧ ∀ l : Line, Names b a (w.elim l fun v => { l with left := some (some v) })
      | .ok x => ∃ d, r = .Ok d ∧ LandedIs .live H.l d x (unframe (bytes y.val)).1 ∧
        ChannelIs .live early skew (bareCh c) (shutAfter X H [] x (unframe (bytes y.val)).1 (bytes ch.tail.val)) := by
  obtain ⟨⟨r, c⟩, et, q, rfl⟩ := spec_imp_exists (test_shut hc hf hw y)
  simp only [Takes] at q
  split at q <;> rename_i u <;> simp only [u]
  · obtain ⟨d, rfl, hd, -⟩ := q
    obtain ⟨a, n, e, -, c1⟩ := take_shut hc hn (hf.ok.rounds hw.2) ht et hd.all_spec
    exact ⟨_, _, e, d, rfl, hd, c1 _ _⟩
  · obtain ⟨b, rfl, q⟩ := q
    exact ⟨_, _, take_err et, b, rfl, q⟩
theorem shut_more {common tail : Bytes} (hn : 11 ≤ H.l.n) : let H' := shutAfter X H [] x common tail
    H'.own = H.own ∧ H'.l.attempts = H.l.attempts ∧ H'.l.runBelow = H.l.runBelow := by
  have T := took_afterAt X H idle x common
  have ow : (H.afterAt X idle x common).own = H.own := by
    simp only [Here.own, (T.kept (by omega)).1, T.handed, hands_late _ hn, T.dith (by omega)]
  exact ⟨ow, (congrArg (·.attempts) T.link :), (congrArg (·.runBelow) T.link :)⟩
theorem Lately.shut (h : Lately X .live key keep word told (bare s) o H n) (hn : 11 ≤ n) {c : channel.Channel} {common tail}
    (hc : ChannelIs .live false skew (bareCh c) (shutAfter X H [] x common tail)) (st : prepare.Stage prepare.Either) :
    Lately X .live key keep word told (bare { s with early := { s.early with ch := c }, stage := st }) o (shutAfter X H [] x common tail) (n + 1) := by
  have n0 : 11 ≤ H.l.n := h.link.1 ▸ hn
  obtain ⟨f1, f2, f3, -, f5, f6, -⟩ := shut_facts (X := X) (H := H) (secret := []) (x := x) (common := common) (tail := tail) (by omega)
  obtain ⟨-, g2, g3⟩ := shut_more (X := X) (x := x) (common := common) (tail := tail) n0
  exact ⟨f1 ▸ h.task, ⟨by rw [f3, h.link.1], f5.trans h.link.2.1, g2.trans h.link.2.2.1, g3 ▸ h.link.2.2.2⟩, ⟨skew, hc⟩,
    fun r j hj hn => by rw [f6]; exact h.keyed r j (f1 ▸ hj) (f2 ▸ hn), h.key, f1 ▸ h.params, h.share, h.shareQ, f1 ▸ h.made⟩
theorem locked_turn {κ} (h : LockedAt X .live key share (bare s) H κ) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H (.locked κ) y ⦄ := by
  obtain ⟨o, hs, ho⟩ := h.outputs
  replace hs : s.stage = .Committed o := hs
  have nl := h.link.1
  have n16 : 16 ≤ H.l.n := by rw [nl]; unfold lockAt; split <;> omega
  obtain ⟨r, c, et, q⟩ := take_late h.ch h.waits h.flies (by omega) ht y
  unfold prepare.Prepare.step Turns
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok]
  generalize unframe (bytes y.val) = w at q ⊢
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
  | ok x =>
  simp only [u] at q ⊢
  obtain ⟨d, rfl, -, hc'⟩ := q
  simp only [Goes', try_ok, bind_tc_ok]
  obtain ⟨tt, ts, tn, -, t0, ks, -⟩ := shut_facts (X := X) (H := H) (secret := []) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) (by omega)
  obtain ⟨ow, ta, -⟩ := shut_more (X := X) (H := H) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) (by omega)
  generalize shutAfter X H [] x w.1 (bytes s.early.ch.tail.val) = H' at *
  have e2 : (passedAt H').keys = H.keys := by rw [← ks]; unfold passedAt; split <;> rfl
  obtain ⟨a1, a2, a3, a4, a5⟩ := after_facts h.batch
  have l1 : (passedAt H').l = { H'.l with runBelow := .inr 0, task := H.l.task.afterCommit, n := 17 } := by
    rw [passedAt]; split
    · next z => have z' := tt ▸ z; rw [a5 z', ← tt, show 17 = H'.l.n by rw [tn, nl, lockAt, if_pos z']]
    · rw [tt]
  generalize passedAt H' = H₁ at *
  have t1 : H₁.l.task = H.l.task.afterCommit := by rw [l1]
  have s1 : H₁.l.party = H.l.party := by rw [l1]; exact ts
  have sk : 17 + (if H.l.task.slots = 0 then 0 else 1) = H'.l.n := by rw [tn, nl, lockAt]; split <;> rfl
  obtain ⟨c1, ec, hc1, -⟩ := spec_imp_exists (hc'.narrow_spec (H' := H₁) (skew := if H.l.task.slots = 0 then 0 else 1) (fun _ => tt ▸ ts ▸ h.keeper) (tt ▸ t1)
    (mem_partiesOf.2 (.inl (by rw [t1, a3, s1]; exact h.keeper))) (fun _ => s1.trans ts.symm) (by rw [l1]; exact sk) (by rw [l1]; simp) (by split <;> omega)
    (by rw [l1]) (by rw [l1]) (by rw [l1]) (e2.trans ks.symm) (tt ▸ h.batch.new))
  have kp : ∀ n, n ≠ .key → n ≠ .pad → keepOf H' κ share n = κ.out H.l.party H.own n := fun n b c => by rw [← ow, ← ts]; exact keepOf_eq _ _ _ b c
  have kk : keepOf H' κ share .key = share := Function.update_self ..
  generalize keepOf H' κ share = keep at *
  have sh := h.core.share
  refine spec_bind (transfer (load_bare (E := X.ext) _ { s with early := { s.early with ch := c }, stage := .Ended } o)
    (load_spec (role := .live) (s := bare { s with early := { s.early with ch := c }, stage := .Ended }) (key := key) (word := H.images) (told := κ.revealed) nofun ec
    ⟨t1 ▸ h.batch.after h.ch.group.sound, by rw [l1]; exact ⟨rfl, t0.trans h.link.2.1, ta.trans h.link.2.2.1, by simp⟩, ⟨_, hc1⟩, fun r j hj hn => ?_, h.core.key,
      by rw [t1, a1]; exact h.params, ?_, ?_, by rw [t1, a2]; exact ho.count, by rw [t1, a2]; exact ho.beyond, fun τ hτ => ?_⟩
    (kp .keyMask (by simp) (by simp) ▸ ho.mask))) fun ⟨v, s2⟩ ⟨b1, _, o', own, b3⟩ => (spec_ok _).2 ⟨v, rfl, b1, o', own, b3⟩
  · rw [e2]
    refine h.keyed r j (mem_partiesOf.2 (.inl ?_)) (s1 ▸ hn)
    rw [t1] at hj
    rcases mem_partiesOf.1 hj with m | m
    · rw [a3] at m; exact Task.keepers_subset _ m
    · obtain ⟨S, K, e⟩ := h.batch.after h.ch.group.sound; rw [e] at m; simp [Task.receivers] at m
  · rw [kk]; exact sh.1
  · rw [kk]; exact sh.2
  · have := ho.attempts τ hτ
    generalize κ.revealed τ = w at this
    generalize o.attempts.val[τ] = b at this
    cases this with
    | none => exact .none
    | some q => exact .some ⟨q.image, q.told, kp (.nonce τ) (by simp) (by simp) ▸ q.nonce, kp (.cross τ) (by simp) (by simp) ▸ q.correlation,
        kp (.noise τ) (by simp) (by simp) ▸ q.coin, kp (.nonce τ) (by simp) (by simp) ▸ q.mask⟩
theorem spread_turn {own} (h : Lately X .live key keep word told (bare s) o H 17) (hw : Prep.Holding X .live (bare s).early.ch H) (ho : OwnSymbols .live own H)
    (hs : s.stage = .Spread o own) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H (.spread keep word told) y ⦄ := by
  let _ := X.ext
  obtain ⟨skew, hch⟩ := h.ch
  have n17 := h.link.1
  obtain ⟨r, c, et, q⟩ := take_late hch hw.waits hw.flies (by omega) ht y
  unfold prepare.Prepare.step Turns
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok]
  generalize unframe (bytes y.val) = w at q ⊢
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
  | ok x =>
  simp only [u] at q ⊢
  obtain ⟨d, rfl, hd, hc⟩ := q
  simp only [Goes', try_ok, bind_tc_ok, secret_deref, Std.lift]
  have f0 := h.fields.1 rfl
  have cd := Plain.coords
  have g := (groups_bounds H.l.task 2816).1
  have h1 := Lately.shut h (by omega) hc .Ended
  obtain ⟨et', es', -⟩ := shut_facts (X := X) (H := H) (secret := []) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) (by omega)
  generalize shutAfter X H [] x w.1 (bytes s.early.ch.tail.val) = H' at *
  have el : (H.landingAt X x w.1).lst = H.l.received x false := by simp only [Here.landingAt, ho.1, if_true]; rfl
  rw [el, ← symbols_bare]
  refine spec_bind (Pₘ := fun z => (MoulinMajority.fit G.point H.l.task.parties H.l.task.f (H.l.received x false) = none ∧ z = .Err .Inconsistent) ∨ ∃ a, ∃ v : alloc.vec.Vec U64,
    MoulinMajority.fit G.point H.l.task.parties H.l.task.f (H.l.received x false) = some a ∧ z = .Ok v ∧
      HoldsIn (m := MoulinMajority.modulus false) fpLaws false v.val (H.l.task.groups 2816) (a 0)) ?_ ?_
  · refine spec_mono (own_symbols_spec (h := false) (L := fpLaws) h.sound.wide side_p copies_p hc hd et'.symm es'.symm h.plain.1 h.plain.2.1 f0 (by omega) _
      fun r => by rw [deref_val]; exact holdsIn_p.2 (ho.2 r).1) fun z hz => ?_
    rw [if_neg nofun] at hz
    exact Sign.opened_cases (spread_cut hd h.plain.1 f0 (ho.2 nofun).2 h.old) hz
  rintro _ (⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩) <;> simp only [ea, try_ok, try_err, residual_eq, bind_tc_ok]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  let S := listedSent H.l.task H.l.party a
  have fs : (sentL H' keep S).l.fields = [.echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]] :=
    et' ▸ h1.fields.2 rfl
  have p0 : H.l.task.groups 0 = 0 := by have := (groups_bounds H.l.task 0).1; omega
  have own' (j) : (S.body keep).entry j = MoulinMajority.cat (H.l.task.groups 2816, 0) (a 0) 0 := by
    show (if _ ∈ _ then _ else _) = _
    rw [if_pos h.old, p0]
  have hg : GroupIs c.group H.l.task := et' ▸ hc.group
  refine spec_bind (symbol_form_spec (h := false) (L := fpLaws) side_p hg _) fun form hform => ?_
  rw [cd] at hform
  refine spec_bind (echo_spec (l := (sentL H' keep S).l) (w := "loaded") hc.group (show _ = MoulinMajority.text "loaded" ++ [] by decide +kernel)
    (by rw [one_slice]; exact .cons hform .nil)) fun f hf => ?_
  refine spec_bind (entry_role (h := false) (L := fpLaws) side_p (role := .live) (z := MoulinMajority.cat (H.l.task.groups 2816, 0) (a 0) 0) (by
    rw [deref_val, if_neg nofun]
    exact HoldsIn.congr hv fun k hk => by rw [half_cat, if_pos (by simpa using hk)]) (by omega)) fun z ez => ?_
  have hf' : FieldIs (sentL H' keep S).l f (.echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]) := by
    have e1 : (sentL H' keep S).l.task = H.l.task := et'
    rwa [e1, h.plain.2.2] at hf
  refine spec_bind (message_one X fs hf' (b := S.body keep) fun r _ => by rw [ez r, Here.entryAt, echo_entry, own']) fun m hm => ?_
  have ok' : RoundOk (sentL H' keep S).l := roundOk_session h1.sound h1.link.2.2.1
  have fl : Flies .live (sentL H' keep S) := ⟨ok', fun r _ => ⟨by
      show H'.l.n ≠ 0
      rw [h1.link.1]; omega, h1.keyed r⟩, fun f m _ j hj => by
      rw [fs, List.mem_singleton] at m; subst m; exact mem_olds.1 (List.mem_filter.1 hj).1, fun _ w y m => by rw [fs] at m; simp at m⟩
  have ch2 : ChannelIs .live false skew (bareCh c) (sentL H' keep S) := hc.sending ..
  refine spec_bind (transfer (send_bare c m) (ch2.send_spec fl (fun _ => sized_of_values fun f m => by rw [fs, List.mem_singleton] at m; subst m; simp) hm))
    fun ⟨w, c1⟩ ⟨e1, e2⟩ => (spec_ok _).2 ?_
  dsimp only at e2
  have h2 := h1.sent S m.1 m.2 (.Listed o)
  refine ⟨w, rfl, e1, o, rfl, ?_, ⟨?_, fl, fun _ => back_of_cut X ok' rfl
    (f := .echo "loaded" H.l.task.partyList H.l.task.partyList [(false, H.l.task.groups 2816)]) (fs ▸ List.mem_singleton_self _) rfl nofun
    (by show H'.l.party ∈ _; rw [es']; exact mem_olds.2 h.old) ?_⟩, rfl⟩
  · exact ⟨h2.task, h2.link, ⟨skew, by show ChannelIs _ _ _ (bareCh c1) _; rw [e2]; exact ch2.fields _ _⟩, h2.keyed, h2.key, h2.params, h2.share, h2.shareQ, h2.made⟩
  · show Waits X .live (bareCh c1) _
    rw [e2]; exact ⟨hm, by rw [fs]; simp⟩
  rw [echo_entry, Sign.span_one]
  show (S.body keep).entry _ = MoulinMajority.cut _ ((S.body keep).entry _)
  rw [own']; funext k; simp only [MoulinMajority.cut, MoulinMajority.cat, MoulinMajority.span]; by_cases c : k < H.l.task.groups 2816 <;> simp [c]
theorem ready_rest {d lst} (h : Lately X .live key keep word told s o H 19) (rows : RowsAre (h := false) fpLaws d 0#usize 0#usize H.l.task H.l.task.partyList (H.l.task.groups 2816) lst)
    (cuts : ∀ j ∈ H.l.task.parties, lst j = MoulinMajority.cut (MoulinMajority.span (false, H.l.task.groups 2816)) (lst j)) :
    prepare.Prepare.ready (either X) s o d ⦃ r => r.2.stage = s.stage ∧ match MoulinMajority.fit G.point H.l.task.parties H.l.task.f lst with
      | none => r.1 = .Err .Inconsistent
      | some a => ∃ b, r.1 = .Ok b ∧ Sign.Ready b H keep (poolAt H.l.task key word told (X.ora (.a key.rho)) a) ⦄ := by
  let _ := X.ext
  obtain ⟨skew, hc⟩ := h.ch
  have cd := Plain.coords
  unfold prepare.Prepare.ready
  simp only [Std.uncurry_apply_pair, bind_tc_ok, secret_deref, secret_new, Std.lift, bind_assoc_eq]
  refine spec_bind (gathered_spec h.sound.wide (t := H.l.task) hc.group _ (by omega) (cd ▸ rows)) fun z hz => ?_
  rw [cd] at hz
  rcases Sign.opened_cases cuts hz with ⟨ea, rfl⟩ | ⟨a, v, ea, rfl, hv⟩ <;>
    simp only [ea, try_ok, try_err, residual_eq, bind_tc_ok, bind_assoc_eq, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut]
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  obtain ⟨S, K, etk⟩ := h.task
  have h32 : H.l.task.attempts ≤ 32 := (IsBatch.attempts ⟨S, _, etk⟩ h.sound).2
  refine spec_bind (forward_each_spec _ (256 * 11) _ (holdsIn_p.1 hv).fps) fun s1 hs1 =>
    spec_bind (ready_loop_spec (s := s) h.key h.params rfl h.made h32) fun at' ⟨l1, ha⟩ => ?_
  step as ⟨i2, h2⟩
  have sh := h.share; have sq := h.shareQ
  refine spec_bind (vec_from s.share i2 (by rw [h2]; simp)) fun s2 e2 => spec_bind (fp_to_vec s2) fun gram eg => ?_
  simp only [Eng.take_secret, bind_tc_ok, Std.uncurry_apply_pair, bind_assoc_eq]
  refine spec_bind hc.rest_spec fun ch ⟨q1, _⟩ => ?_
  simp only [fips.PublicKey.impl.matrix, bind_tc_ok]
  refine spec_bind (Steer.new_spec h.key.1) fun table ht => ?_
  simp only [Fips.key_clone, bind_tc_ok, try_ok, Std.uncurry_apply_pair]
  refine (spec_ok _).2 ⟨rfl, _, rfl, fun τ => (told τ).elim 0 (pubOf H.l.task), ⟨q1, h.task, by rw [h.link.1]; omega, h.keyed, h.key, ht, h.params, ?_, fun r => ?_,
    fun r => (if_neg r).mp sq⟩, l1, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have a1 : Fps s1.val 2816 _ := Plain.slots_at (n := 11) hs1
    refine (Sign.holdsP_tab.1 (Fps.holds (x := MoulinMajority.ofP fun g => MoulinMajority.slot (poolAt H.l.task key word told (X.ora (.a key.rho)) a).maskedKey (g / 256) (g % 256))
      (a1.congr fun g hg => ?_))).below
    simp only [MoulinMajority.ofP, MoulinMajority.slot, poolAt]
    refine congrArg (_root_.Moulin.Proof.ntt · _) (funext fun j => ?_)
    have := j.isLt
    simp only [MoulinMajority.cut]; rw [if_pos (by omega)]
  · have k := ((if_neg r).mp sh).fps
    have : i2.val = 2816 := by rw [h2]; have := k.1; scalar_tac
    show HoldsP gram.val _ _
    rw [eg, e2, this]; exact Fps.holds (((k.drop 2816).cast (by norm_num)).congr fun _ _ => rfl)
  · simp only [poolAt, h.made.beyond τ hτ, Option.map_none]
  · have := ha τ hτ
    simp only [poolAt]
    generalize told τ = w at this
    generalize at'.val[τ] = b at this
    cases this with
    | none => exact .none
    | some q => exact .some q
theorem listed_turn (h : Lately X .live key keep word told (bare s) o H 18) (hw : Prep.Holding X .live (bare s).early.ch H) (hq : H.spread = false)
    (hs : s.stage = .Listed o) (ht : s.early.ch.tail.val ≠ []) (y : Slice U8) :
    prepare.Prepare.step (X := X.ext) (either X) s y ⦃ Turns X key share s H (.listed keep word told) y ⦄ := by
  obtain ⟨skew, hch⟩ := h.ch
  have n18 := h.link.1
  obtain ⟨r, c, et, q⟩ := take_late hch hw.waits hw.flies (by omega) ht y
  unfold prepare.Prepare.step Turns
  simp only [hs, core.mem.replace, Std.uncurry_apply_pair, et, bind_tc_ok]
  generalize unframe (bytes y.val) = w at q ⊢
  cases u : H.testAt X w.1 w.2 with
  | error a =>
    obtain ⟨a, v⟩ := a
    simp only [u] at q ⊢
    obtain ⟨b, rfl, q⟩ := q
    simp only [try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, b, rfl, q⟩
  | ok x =>
  simp only [u] at q ⊢
  obtain ⟨d, rfl, hd, hc⟩ := q
  simp only [Goes', try_ok, bind_tc_ok]
  obtain ⟨rows, cuts⟩ := Sign.echo_rows (X := X) (h := false) (L := fpLaws) side_p hd hq (h.fields.2 rfl)
  have h1 := Lately.shut h (by omega) hc .Ended
  obtain ⟨et', -⟩ := shut_facts (X := X) (H := H) (secret := []) (x := x) (common := w.1) (tail := bytes s.early.ch.tail.val) (by omega)
  generalize shutAfter X H [] x w.1 (bytes s.early.ch.tail.val) = H' at *
  rw [← et'] at rows cuts ⊢
  refine spec_bind (transfer (ready_bare (E := X.ext) _ _ o d) (ready_rest h1 rows cuts)) fun ⟨r, s1⟩ ⟨st, q⟩ => ?_
  dsimp only at st q
  split at q <;> rename_i ea <;> simp only [ea]
  · subst q
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, rfl⟩
  · obtain ⟨b, rfl, q⟩ := q
    simp only [Std.uncurry_apply_pair, try_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨st, b, _, rfl, rfl, q⟩
end Refine.Moulin.Shut
