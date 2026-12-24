import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveFrames
open Common MoulinMajority MoulinHelped
/-! # The pair keys of a resharing whose task has nine parts -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare Refine.Helped.Code
attribute [-simp] List.ofFn_succ
open Moulin.Engine (nth)
open Refine.Helped.Shut (bareCh viewCh rehash shutView)
open Refine.Helped.ShutKey (host keyAfter greeting)
variable {G : Setup} (X : Tables)
/-- The pair keys and session keys from the first reply, for a task whose context is known. -/
theorem finish_by {role : Role} (hrole : role ≠ .replay) {c : committee.Task} {H : Here G} 
    (hc : committee.Task.context (X := X.ext) c ⦃ r => bytes r.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else hashed X "task" H.l.parts ⦄)
    (ht : H.l.task.attempts = 0) (hn : H.l.n = 0) (h0 : H.l.attempts = 0) {g : pairs.Greeting} {h : Host} (hg : role = .live → GreetingIs g h.seed H)
    (hk : role = .live → ∀ i ∈ partyList H.l.task, i ≠ H.l.party → i ∉ greeted H.l.task H.l.party → H.keys i ≠ [])
    {ch : channel.Channel} {x : Cut G} {common : Bytes} (hch : ChannelIs role false 0 ch { H with l := H.linkAt X x common })
    {d : wire.Landed} (hd : LandedIs role H.l d x common) :
    pairs.Greeting.finish (X := X.ext) g ch c d ⦃ r => r.1 = .Ok () ∧ ChannelIs role true 0 r.2 (H.afterAt X h x common) ∧
      r.2.fields = ch.fields ∧ r.2.listed = ch.listed ∧ (role = .live → (H.afterAt X h x common).Keyed) ⦄ := by
  have := usize_big
  have hgr : GroupIs ch.group H.l.task := hch.group
  have hs := hgr.sound; have hj : H.l.party ∈ partyList H.l.task := hch.member
  have hf := round_one hn h0
  obtain ⟨priv, hx, -⟩ := hd.cut
  have two : 2 ≤ H.l.fields.length ∧ (ch.group.new > 0#usize → H.l.fields.length = 3) := by
    rcases keying_cases ht hs with ⟨ρ, e⟩ | ⟨S, key, ρ, e⟩
    · exact ⟨by rw [hf, e]; exact le_rfl, fun u => absurd u (new_zero hgr e)⟩
    · exact ⟨by rw [hf, e]; exact Nat.le_succ _, fun _ => by rw [hf, e]; rfl⟩
  have move {role early c} (hc : ChannelIs role early 0 c (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x)) :
      ChannelIs role early 0 c (H.afterAt X h x common) := by
    refine hc.congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun _ => ?_ <;> simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]
  have ek : (H.afterAt X h x common).keys = (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x).keys := keys_afterAt X hn h x common
  unfold pairs.Greeting.finish pairs.Greeting.finish_loop
  by_cases hr : role = .follower
  · subst hr
    refine spec_bind (hd.private_follower rfl (by simp; omega)) fun s e => ?_
    simp only [to_vec_eq, bind_tc_ok]
    refine spec_bind hc fun ctx _ => spec_bind (Pₘ := fun _ => True) ?_ fun got _ => spec_bind hch.is_party fun b hb => ?_
    · split
      · exact spec_bind (hd.private_follower rfl (by rw [two.2 ‹_›]; simp)) fun s1 e1 => spec_mono (extend_spec _ _ (by simp [e, e1])) fun _ _ => trivial
      · exact (spec_ok _).2 trivial
    subst hb
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (Pₘ := fun c => c = ch) (index_loop _ (fun _ c => c = ch) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => absurd hi (by simp)) ?_) ?_
    · rintro it it' _ e rfl
      simp only [pairs.Greeting.finish_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rintro _ rfl
    rw [hch.derive_other (by simp), bind_tc_ok, spec_ok]
    exact ⟨rfl, move ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, hch.keys, nofun, fun u => absurd rfl u,
      fun _ => hch.erased (.inl rfl), hch.tail⟩, rfl, rfl, nofun⟩
  obtain rfl : role = .live := by cases role <;> simp_all
  have hg := hg rfl; have hk := hk rfl
  have hps := first_ps hs hj hn h0 hx
  have hct := first_sized (roundOk_session hs h0 (.inr (by omega))) { X.K with ct := fun y => y.length = 1568 } (fun _ => Iff.rfl) hn h0 x hx
  have hnd := greeted_nodup (j := H.l.party) hs
  have hafter := keys_first X hs hj hn h0 hx h
  have h2 : (greeted H.l.task H.l.party).length ≤ 256 := (hnd.1.subperm greeted_sub).length_le.trans hs.size_le
  have hlen : x.ps.length = (greeted H.l.task H.l.party).length := by simpa using congrArg List.length hps
  have flat : (x.ps.flatMap (·.2)).length = 1568 * x.ps.length := by rw [List.length_flatMap, List.map_congr_left hct]; simp; omega
  have whole : x.ps.flatMap (·.2) = H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).flatMap (x.pieceOf f) := by
    conv_lhs => rw [cut_ps hd.ok hx]
    simp [List.flatMap_assoc, List.flatMap_map]
  have none0 : (Field.nonces : MoulinHelped.Field G).sources H.l.task H.l.party = [] := by simp [Field.sources, Field.targets]
  obtain ⟨f1, hf1⟩ : ∃ f, H.l.fields[1]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine spec_bind (hd.private_at (by simp) (n := 1#usize) hf1) fun s e => ?_
  simp only [to_vec_eq, bind_tc_ok]
  refine spec_bind hc fun ctx hctx => spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = x.ps.flatMap (·.2)) ?_
    fun got hgot => spec_bind hch.is_party fun b hb => ?_
  · rcases keying_cases ht hs with ⟨ρ, e'⟩ | ⟨S, key, ρ, e'⟩
    · have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.partyList] := by rw [hf, e']; rfl
      rw [hf'] at hf1 whole
      obtain rfl := Option.some.inj hf1
      rw [if_neg (new_zero hgr e'), spec_ok, whole]; simpa [none0] using e
    · have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (partyList H.l.task)] := by rw [hf, e']; rfl
      rw [if_pos (reshare_new hgr e')]
      refine spec_bind (hd.private_at (by simp) (n := 2#usize) (by rw [hf']; rfl)) fun s1 e1 => ?_
      rw [hf'] at hf1 whole
      obtain rfl := Option.some.inj hf1
      have w : x.ps.flatMap (·.2) = bytes s.val ++ bytes s1.val := by rw [whole, e, e1]; simp [none0]
      have wl := congrArg List.length w
      simp only [flat, List.length_append, bytes_length] at wl
      exact spec_mono (extend_spec _ _ (by simp; omega)) fun r hr => by rw [hr, w]; simp
  have lgot : got.val.length = 1568 * x.ps.length := by rw [← bytes_length, hgot, flat]
  subst hb
  have hme : ch.me.val = placeOf H.l.task H.l.party := hch.me_eq (by simp)
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]
  refine spec_bind (targets_spec hgr ht hj hme) fun tos hto => ?_
  have ltos : tos.val.length = x.ps.length := by simpa [placesOf, hlen] using congrArg List.length hto
  obtain ⟨kl, kb⟩ : ch.pair_keys.val.length = 64 * (partyList H.l.task).length ∧ ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ [] →
    blockAt 64 (placeOf H.l.task j) (bytes ch.pair_keys.val) = H.keys j := (if_pos rfl).mp hch.keys
  have seat (m : ℕ) (hm : m < x.ps.length) : (greeted H.l.task H.l.party)[m] = x.ps[m].1.2 := by simp only [← hps, List.getElem_map]
  let I (k : ℕ) (c : channel.Channel) : Prop := ∃ keys : alloc.vec.Vec U8, c = { ch with pair_keys := keys } ∧ keys.val.length = ch.pair_keys.val.length ∧
    (∀ m (hm : m < x.ps.length), m < k → blockAt 64 (placeOf H.l.task x.ps[m].1.2) (bytes keys.val) =
      Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed x.ps[m].1.2 x.ps[m].2) ∧
    ∀ i ∈ partyList H.l.task, i ∉ greeted H.l.task H.l.party → blockAt 64 (placeOf H.l.task i) (bytes keys.val) = blockAt 64 (placeOf H.l.task i) (bytes ch.pair_keys.val)
  refine spec_bind (Pₘ := I x.ps.length) (index_loop _ I _ _ _ _ (by simp) ⟨ch.pair_keys, rfl, rfl, by simp, fun _ _ _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' _ hk' e' ⟨keys, rfl, a1, a2, a3⟩
    have hk' : k.val < x.ps.length := by simpa [ltos] using hk'
    simp only [pairs.Greeting.finish_loop.body, e', bind_tc_ok, uncurry_apply_pair, committee.KEM_KEY]
    step as ⟨p, hp⟩
    have hp : p.val = placeOf H.l.task (greeted H.l.task H.l.party)[k.val] := by
      rw [hp]; simpa [nats, placesOf, ← hlen, ltos, hk'] using congrArg (·[k.val]?) hto
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨ct, hct', lct⟩
    have ect : bytes ct.val = x.ps[k.val].2 := by
      rw [hct', List.slice, bytes_take, bytes_drop, hgot, show i3.val - i1.val = 1568 by omega, e1, ← blockAt_eq, blockAt_flat hct _ hk']
    refine spec_bind (greet_pair X (H' := { H with l := H.linkAt X x common }) (ch := { ch with pair_keys := keys }) hg ⟨rfl, rfl, rfl⟩ hgr hj hme
      (a1.trans kl) _ (by rw [deref_val]; exact hctx) k p (by omega) hp ct (by scalar_tac)) fun r ⟨keys', z, b1, b2, b3⟩ => (spec_ok _).2 ⟨_, rfl, keys', b1, ?_, ?_, ?_⟩
    all_goals have lz : z.length = 64 := by rw [← bytes_length, b3, pairKey_length]
    all_goals have hmem : (greeted H.l.task H.l.party)[k.val] ∈ partyList H.l.task := greeted_sub (List.getElem_mem _)
    all_goals have := placeOf_lt hmem
    · rw [b2]; simpa using a1
    · intro m hm lt
      rw [b2, block_written lz (by dsimp only; omega), hp, ← seat m hm]
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with u | rfl
      · rw [if_neg fun v => by have := (List.Nodup.getElem_inj_iff hnd.1).1 (placeOf_inj (greeted_sub (List.getElem_mem _)) v); omega, seat m hm]
        exact a2 m hm u
      · rw [if_pos rfl, b3, ect]
    · intro i hi hn'
      rw [b2, block_written lz (by dsimp only; omega), hp, if_neg fun v => hn' (by rw [placeOf_inj hi v]; exact List.getElem_mem _)]
      exact a3 i hi hn'
  · rintro it it' c e' hc'
    simp only [pairs.Greeting.finish_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ltos] using hc'⟩
  rintro _ ⟨keys, rfl, a1, a2, a3⟩
  have keyed : ∀ i ∈ partyList H.l.task, i ≠ H.l.party → (H.afterAt X h x common).keys i ≠ [] := fun i hi hne => by
    have := hafter i
    split at this
    · intro u; rw [u] at this; simp at this
    · rw [this]; exact hk i hi hne ‹_›
  have mid : ChannelIs .live false 0 { ch with pair_keys := keys } (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x) := by
    refine ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, ?_, fun _ u => ?_, nofun, hch.erased, hch.tail⟩
    · refine (if_pos rfl).mpr ⟨a1.trans kl, fun i hi hne hz => ?_⟩
      rw [← ek] at hz ⊢
      by_cases hin : i ∈ greeted H.l.task H.l.party
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hin
        have := lookup_get (·.1.2) (fun p => Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed p.1.2 p.2) x.ps (hps ▸ hnd.1) m (by omega)
        rw [keys_afterAt X hn, seat m (by omega)]
        simp only [this, Option.getD_some]
        exact a2 m (by omega) (by omega)
      · have e := hafter i
        rw [if_neg hin] at e
        rw [e] at hz ⊢
        exact (a3 i hi hin).trans (kb i hi hne hz)
    · have e := hafter H.l.party
      rw [if_neg hnd.2, ek] at e
      exact (a3 _ hj hnd.2).trans (hch.own rfl (e.symm.trans u))
  refine spec_bind (mid.derive_live (X := X) (Nat.succ_ne_zero _) fun i hi => ⟨ek ▸ keyed i (partners_sub hi) fun u => hs.partners_nodup.2 (u ▸ hi),
    if_pos hi⟩) fun r ⟨c1, k, c2⟩ => (spec_ok _).2 ⟨rfl, move c1, by rw [c2], by rw [c2], fun _ => ?_⟩
  have e1 : (H.afterAt X h x common).l.task = H.l.task := by simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]; rfl
  have e2 : (H.afterAt X h x common).l.party = H.l.party := by simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]; rfl
  rw [Here.Keyed, e1, e2]; exact keyed
/-- The same on a channel whose hash is w. -/
theorem finish_shut {c : committee.Task} {H : Here G}
    (hc : committee.Task.context (X := X.ext) c ⦃ r => bytes r.val = if H.l.task.receivers = ∅ then H.l.parts.getD 3 [] else hashed X "task" H.l.parts ⦄)
    (ht : H.l.task.attempts = 0) (hn : H.l.n = 0) (h0 : H.l.attempts = 0) {g : pairs.Greeting} {h : Host} (hg : GreetingIs g h.seed H)
    (hk : ∀ i ∈ partyList H.l.task, i ≠ H.l.party → i ∉ greeted H.l.task H.l.party → H.keys i ≠ [])
    {ch : channel.Channel} {x : Cut G} {common w : Bytes} (hch : ChannelIs .live false 0 (bareCh ch) (rehash { H with l := H.linkAt X x common } w))
    {d : wire.Landed} (hd : LandedIs .live H.l d x common) :
    pairs.Greeting.finish (X := X.ext) g ch c d ⦃ r => r.1 = .Ok () ∧ ChannelIs .live true 0 (bareCh r.2) (rehash (H.afterAt X h x common) w) ⦄ := by
  obtain ⟨a, ea⟩ : ∃ a : Array U8 64#usize, bytes a.val = (H.linkAt X x common).digest := Shut.hashed_array _ _
  have v : bytes ch.view.val = w := hch.view (Nat.succ_ne_zero _)
  obtain ⟨z, ez, r1, r2, -⟩ := spec_imp_exists (Shut.transfer (finish_view (E := X.ext) ch a c g d)
    (finish_by X (role := .live) nofun hc ht hn h0 (fun _ => hg) (fun _ => hk) (ch := viewCh ch a) (x := x) (common := common) (Shut.ChannelIs.rehash hch ea) hd))
  have k := (ShutKey.finish_put (E := X.ext) (ch := ch) (a := ch.view) (T := ch.tail) (c := c) (b := c.sealed) g d).symm.trans ez
  rw [ez, Shut.map_ok] at k
  have e : ch.view = z.2.view := congrArg (·.2.view) (Result.ok_injective k)
  rw [ez, spec_ok]
  exact ⟨r1, Shut.ChannelIs.rehash r2 (e ▸ v)⟩
theorem context_nine {c : committee.Task} {t : MoulinHelped.Task G} {parts : List Bytes} (hg : GroupIs c.group t) (ne : t.receivers ≠ ∅) (h : owned c.parts.val = parts) :
    committee.Task.context (X := X.ext) c ⦃ r => bytes r.val = if t.receivers = ∅ then parts.getD 3 [] else hashed X "task" parts ⦄ := by
  have hn := hg.new
  rw [if_neg ne]
  unfold committee.Task.context
  split
  · exact absurd (card_eq_zero.1 (by scalar_tac)) ne
  · refine spec_bind (X.hash_owned_spec label_task _) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok, to_vec_eq, spec_ok]
    rw [ha]; simp [h, hashed]
end Refine.Helped.ShutMove
