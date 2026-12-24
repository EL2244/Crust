import Refine.Mqom.Proof.Game
import Refine.Mqom.Proof.Prf
import Refine.Mqom.Proof.Tree
/-! The two rounds -/
namespace Refine.Mqom
open Faest hiding Params PK byte
open Selection.Protocol hiding K Rule
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom_threshold
variable {P : Params} {seeded : Bool} [DecidableEq (PK P)] {n t : Nat} {corrupt : List (Fin n)}
variable {p : mqom.params.Params} {id : Digest} {s : sharing.Sharing} {sid : Sid (protocol P seeded n t corrupt)}

attribute [local irreducible] tagged keyLabel sampleChallenge row

theorem SidOf.ones (h : SidOf id s sid) : ones s.holders = sid.signers.map (·.val) := by
  obtain ⟨Q, hQ, e⟩ := h.signers
  rw [hQ.ones, e]; rfl
theorem SidOf.nodup (h : SidOf id s sid) : sid.signers.Nodup ∧ t ≤ sid.signers.length ∧ sid.signers.length ≤ 32 := by
  have := h.wellFormed
  have := length_ones s.holders
  simp_all [Sid.wellFormed, h.ones]

theorem slot_idx {l : List (Fin n)} (b : Nat) {j : Fin n} (hj : j ∈ l) : slot l b j = l.idxOf j := by
  have : (l.map (·.val)).idxOf j.val = l.idxOf j := by
    clear hj; induction l <;> simp_all [List.idxOf_cons, Fin.val_inj]
  simp [slot, this, hj, Fin.val_inj]

theorem flatMap_idxOf {β : Type} {l : List (Fin n)} (h : l.Nodup) (f : Nat → List β) :
    l.flatMap (fun j => f (l.idxOf j)) = (List.range l.length).flatMap f := by
  conv => lhs; rw [← List.flatMap_map (f := fun j => l.idxOf j)]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp [h.idxOf_getElem]

theorem range_triples {β : Type} (f : Nat → β) (m : Nat) :
    (List.range m).flatMap (fun i => [f (3 * i), f (3 * i + 1), f (3 * i + 2)]) = tab (3 * m) f := by
  induction m <;> simp_all [tab, List.range_succ, Nat.mul_succ]

theorem ticket_coins (h : sid.signers.Nodup) (seed pk i) : Rounds.ticketOf sid.signers (prf.coins seed (pk, sid, i)).s =
    tab (4 + 3 * sid.signers.length) fun r => row seed pk sid.name i.val (7 + r) := by
  rw [tab, List.range_add, List.map_append, List.map_map, ← tab, ← tab, ← range_triples, ← flatMap_idxOf h, Rounds.ticketOf]
  congr 1
  · exact List.map_congr_left fun c hc => by
      have : c < 4 := by simpa using hc
      simp [prf, Vector.getD, this, show c < 4 + n + n + n by omega]
  · refine List.flatMap_congr fun j hj => ?_
    have : j.val < n := j.isLt
    have e (k : Nat) : (4 + j.val + k - 4) = j.val + k := by omega
    simp [prf, Vector.getD, e, Nat.add_assoc (4 + j.val), show 4 + j.val + (n + n) < 4 + n + n + n by omega,
      show 4 + j.val + n < 4 + n + n + n by omega, show 4 + j.val < 4 + n + n + n by omega, Nat.mod_eq_of_lt this,
      ← Nat.add_assoc j.val, slot_idx _ hj, Nat.div_eq_of_lt this, show ¬ 4 + j.val + n < 4 by omega,
      show ¬ 4 + j.val + (n + n) < 4 by omega, Nat.add_div_right _ (show 0 < n by omega)]
    refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega

theorem word_mask (h : sid.signers.Nodup) (x pk Q Y) : wordOf sid.signers (prf.mask x (pk, sid, Q, Y)) =
    tab (4 + sid.signers.length) (blockAt (tagged "tmqom pair PRF" [toBits x, keyLabel pk, sid.name,
      sid.signers.flatMap (byte ·.val), tab 32 (Q.getD · false), vecBits Y] (128 * (4 + sid.signers.length + n)))) := by
  rw [tab, List.range_add, List.map_append, List.map_map, wordOf]
  congr 1
  · exact List.map_congr_left fun c hc => by
      have : c < 4 := by simpa using hc
      simp [prf, Vector.getD, this, show c < 4 + n by omega]
  · refine List.ext_getElem (by simp) fun c h1 _ => ?_
    have hc : c < sid.signers.length := by simpa using h1
    simp [prf, Vector.getD, slot_idx _ (List.getElem_mem hc), h.idxOf_getElem]

theorem check_spec (h : SidOf id s sid) {r ρ q Q} (hr : RuleOf id s r ρ) (hq : SetOf q Q) (i Y) :
    r.check id s q ⦃ o => (value o).isSome = (isQuorum _ sid Q && approves _ ρ [] sid i Q Y) ⦄ := by
  obtain ⟨H, hH, e⟩ := h.signers
  have := h.nodup; have := h.sizes; have := usize_big
  have l1 : (ones q).length = (Protocol.members (protocol P seeded n t corrupt) Q).length := by rw [hq.ones, List.length_map]; rfl
  have l2 : (ones s.holders).length = sid.signers.length := by simp [h.ones]
  unfold rule.Rule.check sharing.Sharing.check
  step with is_subset_spec hq hH as ⟨b, hb⟩
  replace hb : b = (Protocol.members (protocol P seeded n t corrupt) Q).all (· ∈ sid.signers) := by rw [hb, e]; rfl
  simp only [isQuorum, ← hb]
  cases b
  · simp [value, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [ite_true, bind_assoc]
  step as ⟨c, hc⟩
  split
  · have : t ≤ (Protocol.members (protocol P seeded n t corrupt) Q).length := by scalar_tac
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (Pₘ := (· = approves _ ρ [] sid i Q Y)) ?_ fun b hb => ?_
    · cases hr with
      | overlap => simp only [rule.Rule.allows]; step*; simp [approves]; scalar_tac
      | allot e' hq' =>
        simp only [rule.Rule.allows, e', bind_tc_ok]
        exact spec_mono (set_eq_spec hq hq') fun _ h => by simp [h, approves]
      | external => simp [rule.Rule.allows, approves]
    cases b <;> simp [value, ← hb, this]
  · have : ¬ t ≤ (Protocol.members (protocol P seeded n t corrupt) Q).length := by scalar_tac
    simp [value, this, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem ticket_pads_spec (s : sharing.Sharing) :
    record.ticket_pads s ⦃ r => r.start.val = 7 ∧ r.end.val = 11 + 3 * (ones s.holders).length ⦄ := by
  have := usize_big
  unfold record.ticket_pads record.MAC_KEY
  step with Rounds.a_spec; step; step with Rounds.a_spec; step*

theorem wipe_spec (l : Slice K) : tf_core.ct.wipe mqom_threshold.tf_core.gf128.Gf128.Insts.CoreMarkerCopy
    mqom_threshold.tf_core.gf128.Gf128.Insts.CoreDefaultDefault l ⦃ _ => True ⦄ := by
  simp [tf_core.ct.wipe, tf_core.gf128.Gf128.Insts.CoreDefaultDefault.default]

theorem table_coins (seed pk i) : TableOf (tab P.entries fun r =>
    row seed pk sid.name i.val (11 + 3 * sid.signers.length + r)) (prf.coins seed (pk, sid, i)).p := by
  have e {β : Type} (m : Nat) (f : Nat → β) :
      (List.ofFn fun c : Fin (1 + m) => f ((c + (1 + m) - 1) % (1 + m))).rotateLeft = tab (1 + m) f := by
    have : (List.ofFn fun c : Fin (1 + m) => f ((c + (1 + m) - 1) % (1 + m))) = f m :: tab m f := by
      refine List.ext_getElem (by simp [tab]; omega) fun c h _ => ?_
      have : c < 1 + m := by simpa using h
      cases c with
      | zero => simp [Nat.mod_eq_of_lt (show m < 1 + m by omega)]
      | succ c => simp [tab, show c + 1 + (1 + m) - 1 = c + (1 + m) by omega, Nat.mod_eq_of_lt (show c < 1 + m by omega)]
    rw [this, Nat.add_comm, tab, tab, List.range_succ, List.map_append]
    cases m <;> simp [List.rotateLeft]
  rw [TableOf, ← e]
  simp [prf, Vector.toList_ofFn]

theorem key_coins (seed pk i) : (prf.coins seed (pk, sid, i)).δ.toList ++ [(prf.coins seed (pk, sid, i)).β] =
    tab 7 (row seed pk sid.name i.val) := by
  simp [prf, tab, List.range_succ, Vector.toList_ofFn, List.ofFn_succ]

theorem expands' : Expands := by
  intro P seeded _ n t corrupt k seed id s sid i h hs hme c
  have ⟨nd, _, _⟩ := hs.nodup
  have := usize_big
  have := h.sizes
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  have lo : (ones s.holders).length = sid.signers.length := by simp [hs.ones]
  obtain ⟨a, ea, h1, h2⟩ := spec_imp_exists (ticket_pads_spec s)
  have : record.table_pads s k.public_key.params ⦃ b => a.end = b.start ∧ b.end.val = b.start.val + P.entries ⦄ := by
    simp only [record.table_pads, ea, bind_tc_ok]
    step with table_rows_spec h; step
    simp [*, Mqom.Params.entries]; omega
  obtain ⟨b, eb, h3, h4⟩ := spec_imp_exists this
  have h5 : b.end.val = 7 + (4 + 3 * sid.signers.length) + P.entries := by rw [h4, ← h3, h2, lo]; omega
  obtain ⟨rows, e, hr⟩ := spec_imp_exists (seed_expand_spec h seed id 0#usize b.end (by simp)
    (by simp [h5, Mqom.Params.entries]; omega))
  refine ⟨a, b, rows, ea, eb, h1, h3, h4, e, ?_⟩
  have ht : pick (tableRows P) c.p = c.p.toList.rotateLeft := by
    rw [toList_eq_tab c.p 0]
    simp [pick, tableRows, tab, List.rotateLeft, apply_ite (List.map _), -List.take_range]
  rw [ht, ← (table_coins ..), Rounds.pick_ticketRows, ticket_coins nd, key_coins, hr, h5, hme, hs.named]
  rw [show (0#usize).val = 0 from rfl, Nat.sub_zero, tab, List.range_add, List.range_add, List.map_append, List.map_append,
    List.map_map, List.map_map]
  simp [tab, Function.comp_def, ← Nat.add_assoc]

theorem masks_sum {G : Protocol} (c : Coins G) {i : G.Party} (hi : i ∉ G.corrupt) (Q Y) (M : G.Party → G.Word) :
    G.answer c i Q Y ((((G.members Q).filter (· ∈ G.corrupt)).map M).foldr plus zeros :: (G.peers Q i).map M) =
      G.answer c i Q Y (((G.members Q).filter (· ≠ i)).map M) := by
  refine Thr.vext fun e => ?_
  simp only [Protocol.answer, List.foldr_cons, Thr.plus_get, Thr.foldr_get, Thr.zeros_get, GF.add_zero, peers, Thr.sumL_filter,
    ← GF.add_assoc, ← Faest.Thr.Shamir.sumL_add]
  congr 1
  refine Thr.sumL_congr fun j _ => ?_
  by_cases h : j ∈ G.corrupt
  · have : j ≠ i := fun e => hi (e ▸ h)
    simp [h, this, GF.add_zero]
  · by_cases h' : j = i <;> simp [h, h', hi, GF.zero_add]

theorem consents' : Consents := by
  intro P seeded _ n t corrupt D w G S inst k store sources id r ring s sid i rule q Q msg Y y bind pk known
    hl hh hr hq hY hy hb
  obtain ⟨pub, rest, coins, hs, -, hc⟩ := hh.coins
  obtain ⟨hme, -, hi⟩ := hh.me
  have ⟨nd, _, _⟩ := hh.session.nodup
  replace hY : ev (fns P D) (bound pk (bits msg.val)) = Y := by
    rw [← ev_others]; exact (gives_iff (det_others (det_bound _ _))).1 hY
  have reply := replies_round1 (D := D) (pk := pk) (w := w) (ring := ring) hs (fun j => dig k.pair_keys.val[j.val]!) (Q := Q)
    (bits msg.val) known hi fun j hj h1 h2 => by
      obtain ⟨x, e, h⟩ := hh.pairs j hj
      simp [h h1 h2, List.getElem!_eq_getElem?_getD, e]
  simp only [hY] at reply
  suffices sign.consent inst k store sources id q msg ⦃ o => _ ⦄ by
    obtain ⟨o, e, h⟩ := spec_imp_exists this
    exact ⟨o, _, e, reply, h⟩
  unfold sign.consent
  simp only [hl, core.result.Result.Insts.CoreOpsTry.branch, key.KeyShare.impl.public_key, key.KeyShare.impl.me, bind_tc_ok]
  step with digests_spec hh.set as ⟨Y', d, hd⟩
  obtain rfl : Y' = Y := (hd.gives D).symm.trans hY
  obtain rfl : d.bound = y := Std.Array.ext _ _ (bits_injective (hd.bound.trans hy.symm))
  step with check_spec hh.session hr hq i Y' as ⟨o, ho⟩
  cases o with
  | Err e =>
    have : ¬ (G.isQuorum sid Q ∧ G.approves rule [] sid i Q Y') := by simpa [value] using ho.symm
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    simp only [core.convert.FromSame, spec_ok, bind_tc_ok]
    split
    · rw [ite_eq_right fun h => this ⟨h.2, ‹_ ∧ _›.1⟩]; rfl
    · rfl
  | Ok _ =>
    obtain ⟨hQ, hA⟩ : G.isQuorum sid Q ∧ G.approves rule [] sid i Q Y' := by simpa [value] using ho.symm
    simp only [bind_tc_ok]
    step as ⟨b, hb'⟩
    rw [hme, hq.get] at hb'
    split
    swap
    · simp_all [value]
    simp only [hb ⟨hA, by simp_all, hQ⟩]
    cases bind with
    | Err e => simp [value, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok _ =>
      have hsub := (Thr.quorum_iff.1 hQ).2
      have lo : (ones r.sharing.holders).length = sid.signers.length := by simp [hh.session.ones]
      simp only [bind_tc_ok]
      step with ticket_pads_spec as ⟨range, ha, hb⟩
      obtain ⟨a, b⟩ := range
      dsimp only at ha hb
      step with seed_expand_spec hh.set as ⟨pads, hp⟩
      step as ⟨signers, hsig⟩
      have ls : signers.val.length = sid.signers.length := by simpa [lo] using congrArg List.length hsig
      step with masks_spec hh.set (len := 128 * (4 + sid.signers.length + n)) as ⟨masks, hm⟩
      · rw [deref_val]; omega
      · intro j hj
        rw [hq.ones] at hj
        obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
        obtain ⟨x, e, -⟩ := hh.pairs j' (hsub j' hj')
        exact (List.getElem?_eq_some_iff.1 e).1
      · rw [deref_val]; omega
      step with halves_spec hd as ⟨y, hy⟩
      step as ⟨v, hv⟩
      have hbits : bits signers.val = sid.signers.flatMap (byte ·.val) := by
        rw [← List.flatMap_map (f := fun j : Fin n => j.val), ← hh.session.ones, ← hsig, List.flatMap_map]
        exact List.flatMap_congr fun x _ => (List.append_nil _).symm.trans (bits_byte x)
      obtain ⟨out, e, hout⟩ := answersFirst P seeded n t corrupt sid.signers coins[i] i Q Y'
        (((G.members Q).filter (· ≠ i)).map fun j => prf.mask (dig k.pair_keys.val[j.val]!) (pk, sid, Q, Y'))
        pads.deref y v.deref k.me masks.deref
        (by rw [hc, ticket_coins nd, deref_val, hp, hme, hh.session.named, ha, hb, lo]; congr 1; omega) hy
        (by rw [deref_val, hv, hq.ones]; rfl) hme (by
          rw [deref_val, hm, hq.ones, List.filter_map, List.flatMap_map, List.flatMap_map, hme, deref_val, ls, hbits,
            hq.bits, hd.bound, ← hh.session.named]
          simp only [word_mask nd]
          congr 2; funext j; simp [Fin.val_inj])
      simp only [e, Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      step with wipe_spec; step with wipe_spec
      have : Q[i] = true := by simp_all
      rw [ite_eq_left ⟨hA, rfl⟩, ite_eq_left ⟨this, hQ⟩, masks_sum (G := G) _ hi]
      simp only [value, Option.map_some, hout]
      rfl

theorem releases' : Releases := by
  intro P seeded _ n t corrupt D w G S inst k store sources id r ring s sid i msg ticket a hl hh ha
  obtain ⟨pub, rest, coins, hs, hpre, hc⟩ := hh.coins
  obtain ⟨hme, hi', hi⟩ := hh.me
  have ⟨nd, _, _⟩ := hh.session.nodup
  have reply := replies_round2 (D := D) (pk := pkOf P k.public_key) (w := w) (ring := ring) hs (bits msg.val) a ticket.mac hi hi'
  suffices sign.release inst k store sources id msg ticket ⦃ o => _ ⦄ by
    obtain ⟨o, e, h⟩ := spec_imp_exists this
    exact ⟨o, _, e, reply, h⟩
  have := usize_big
  have := hh.set.sizes
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  unfold sign.release record.MAC_KEY
  simp only [hl, core.result.Result.Insts.CoreOpsTry.branch, key.KeyShare.impl.public_key, key.KeyShare.impl.me, bind_tc_ok,
    bind_assoc, Std.lift]
  step with digests_spec hh.set as ⟨Y, d, hd⟩
  step with Rounds.a_spec as ⟨four, h4⟩
  step as ⟨m, hm⟩
  step with seed_expand_spec hh.set as ⟨rows, hrows⟩
  step as ⟨zero⟩
  replace hrows : rows.val = coins[i].δ.toList ++ [coins[i].β] := by
    rw [hrows, hc, show m.val = 7 by scalar_tac, hme, ← hh.session.named, key_coins]
    simp
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut]
  step as ⟨key, hkey⟩
  · simp [hrows]
  step with wipe_spec
  step with halves_spec hd as ⟨y, hy⟩
  rw [checksMac P seeded n t corrupt coins[i] a Y ticket.mac _ _ y
    (by rw [Array.from_slice_val _ _ (by simp [hkey, hrows]), hkey, deref_val, hrows]) ha hy, hd.gives D]
  simp only [bind_tc_ok, sign.ensure_mac, ensure, decide_eq_true_eq]
  by_cases hmac : ticket.mac = (protocol P seeded n t corrupt).mac coins[i] a Y
  swap
  · simp only [ite_eq_right hmac]
    simp [value, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [ite_eq_left hmac, bind_tc_ok, sign.Digests.challenge, mqom.keys.PublicKey.set, bind_assoc]
  step with signature_id_spec (D := D) hpre ha as ⟨x, hx⟩
  step with find_spec (D := D) hh.set as ⟨c, hc'⟩
  rw [← hd.mu, toBits_dig, ← hx]
  generalize ev (fns P D) (sampleChallenge (dig x)) = ch at hc'
  match c, ch, hc' with
  | none, none, _ => simp [core.option.Option.ok_or, value, Scheme.phi,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some c, some ch, hc' =>
    simp only [core.option.Option.ok_or, bind_tc_ok, record.table_pads, bind_assoc, mqom.challenge.Challenge.leaves]
    have lo : (ones r.sharing.holders).length = sid.signers.length := by simp [hh.session.ones]
    step with ticket_pads_spec as ⟨range, _, hb⟩
    step with table_rows_spec hh.set as ⟨l, hl⟩
    step as ⟨e, he⟩
    step with seed_expand_spec hh.set as ⟨pads, hp⟩
    have ht : TableOf pads.deref.val coins[i].p := by
      rw [hc, deref_val, hp, he, hb, lo, hme, ← hh.session.named, hl, Nat.add_sub_cancel_left, Nat.add_comm _ 1]
      exact table_coins ..
    step with select_spec hh.set (by rw [deref_val, hc'.2.2]) ht as ⟨v, hv⟩
    step with wipe_spec
    have : (scheme P).phi (some ch) coins[i].p ≠ [] := by
      rw [ht.phi]; simp [tab]; omega
    simpa [value, hv, Option.filter] using this

end Refine.Mqom
