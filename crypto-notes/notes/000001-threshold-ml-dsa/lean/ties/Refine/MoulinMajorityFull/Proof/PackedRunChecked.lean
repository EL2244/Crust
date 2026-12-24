import Refine.MoulinMajorityFull.Proof.BatchCheckedFields
import Refine.MoulinMajorityFull.Proof.BatchCheckedTail
import Refine.MoulinMajorityFull.Proof.PackedRun
import Refine.MoulinMajorityFull.Proof.PackedRunCommit
import Refine.MoulinMajorityFull.Proof.PackedRunParty
open Common Rust MoulinMajority.Packed
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open Refine.MoulinMajorityFull.Batch
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem bind_inv {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = .ok r) : ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h
theorem key_run_deals {x x' : link.Link} (h : x.key_run = ok x') : x'.deals = x.deals := by
  unfold link.Link.key_run at h
  split at h
  · obtain rfl : x = x' := by simpa using h
    rfl
  · iterate 8 obtain ⟨_, -, h⟩ := bind_inv h
    rw [← show _ = x' by simpa using h]
omit X in
theorem may_show_deals {x x' : link.Link} {s} (h : x.may_disclose s = ok x') : x'.deals = x.deals := by
  unfold link.Link.may_disclose at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_inv h
  split at h <;> rw [← show _ = x' by simpa using h]

structure CheckedAt (H : Here G) (c : Params) (outs : batch.Outputs) (x : link.Link) (γ : ℕ → Broadcast G) (H' : Here G) : Prop where
  commit : AtCommit x H'
  (t : H'.l.task = H.l.task) (party : H'.l.party = H.l.party) (start : H'.l.start = 0) (keys : H'.keys = H.keys) (seeds : H'.seeds = H.seeds)
  (runs : ∀ j ∈ H'.l.task.partners H'.l.party, (H'.runs j).length = 64) (past : H'.past.length = 17)
  (word : (γ 7).word = (H'.reply 7).word)
  outs : ∃ x₀ H₀, H₀.l.task = H.l.task ∧ H₀.l.party = H.l.party ∧ OutputsAt (partySetting x₀ H₀ c) H' γ outs

theorem checked_packed {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task} {c : Params}
    {nonce : alloc.vec.Vec U8} {seeds : secret.Secret (alloc.vec.Vec U8)}
    (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = false) (hdeals : L.deals = none)
    (hseeds : bytes seeds.val = H.seeds.flatten) (h64 : ∀ y ∈ H.seeds, y.length = 64) (hsl : H.seeds.length ≤ H.l.task.candidates)
    (hslen : H.l.party ∈ H.l.task.rounders → H.seeds.length = H.l.task.candidates)
    (ok' : MoulinMajority.Packed.Ok H.l.task) (hnp : NewPoints H.l.task) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (ht : H.l.task = .batch S key K)
    (htask : task.attempts.val = H.l.task.attempts) (hkind : task.kind = .Packed) (htr : H.l.attempts = 0) (hstart : H.l.start = 0)
    (hnonce : bytes nonce.val = H.l.nonce) (hnl : nonce.val.length = 64) (hshort : ShortLine L.line) (hat : H.l.runBelow.isLeft)
    (hrk : ∀ (p : ℕ) (j : Party G), partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party →
      blockAt 64 p (bytes L.run_keys.val) = H.runs j)
    (hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hpast0 : H.past = []) (hw : System.Platform.numBits = 64) (hc : ClassReads c (G.params H.l.task.committee)) (laws : ring.HeldLaws X)
    (hi : H.l.party ∈ H.l.task.parties) (hkeys : ∀ j ∈ H.l.task.partyList.erase H.l.party, (H.keys j).length = 64)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (batch.checked L task c nonce seeds)
      ((earlyP (partyRole X.K) (.send {} fun _ _ => piece H.l.task H.l.party)).run H) L.line
      fun r x' v => ∃ outs γ, r = .Ok outs ∧ v.1 = .done γ ∧ CheckedAt H c outs x' γ v.2 := by
  have big := wide_max hw
  obtain ⟨hsmall, hnew, s1, s2⟩ := small_of ok'
  have hG := ok'.setup; have htOk := ok'.task
  have hfits : LinkFits H.l.task := ⟨hG, htOk, hnp, hsmall⟩
  have c40 := (MoulinMajority.Packed.sizes G _ ok').units.2.2.2.2.2.2
  have t32 := MoulinMajorityFull.Packed.attempts_bounds ok'
  have parts : H.l.task.partners H.l.party = H.l.task.partyList.erase H.l.party := by
    rw [Task.partners, if_pos (.inr ok'.packed), Task.receiverList, hnew]; simp
  have kd : task.kind = kindOf H.l.task := hkind.trans (kindOf_packed.2 ok'.packed).symm
  unfold batch.checked
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  obtain ⟨hp, hseat⟩ : ∃ h : L.place.val < (allParties H.l.task).length, (allParties H.l.task)[L.place.val] = H.l.party :=
    List.getElem?_eq_some_iff.1 hL.place
  refine meets_pre (quorum_number_spec hG htOk hnp hL.group L.place hp) fun u hu => ?_
  rw [hseat] at hu
  refine meets_pre (seed_hashes_spec _ _ u H.seeds (by rw [Audit.deref_val]; exact hseeds) h64 (by omega)) fun hashes hh => ?_
  simp only [alloc.vec.Vec.with_capacity]
  refine meets_pre (alloc.vec.Vec.push_spec _ nonce (by simp; omega)) fun d1 e1 => ?_
  refine meets_pre (alloc.vec.Vec.push_spec d1 hashes (by simp [e1]; omega)) fun d2 e2 => ?_
  simp only [Std.lift, bind_tc_ok, kd]
  have htt : (UScalar.cast UScalarTy.Usize task.attempts).val = H.l.task.attempts := by rw [← htask]; scalar_tac
  refine meets_pre (first_spec H.l.task _ htt t32.2) fun fs hfs => ?_
  have hfl0 : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by
    rw [ht]; exact batch_rounds_zero S key K
  have hdt : d2.val = [nonce, hashes] := by rw [e2, e1]; rfl
  rw [Audit.deref_val] at hh
  refine first_meets hG hL hn hbare htr (fun f hf a => by rw [hfl0] at hf; simp at hf; rcases hf with rfl | rfl <;> simp [Field.sources, Field.targets])
    htOk hnp hsmall task (s := {}) (first_round hn htr hfl0 hfs hdt hnonce hnl (fun _ => by rw [hh, hnonce, hu]) fun hr => by
      have := congrArg List.length hh
      rw [bytes, List.length_map, seedHashes_length, hslen hr] at this; omega)
    (first_roundOk hn htr hfl0) (first_formFits hn htr hfl0 hfs hnew (by omega) (by omega))
    (first_tradeFits hn htr hfl0 hfs hnew (List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hp))
      (by have : (H.l.task.partyList ++ H.l.task.receiverList).length ≤ 128 := s2; omega) hshows) hshort (fun _ => hrk) hstart
    (by simp only [Here.staged, Link.fields, htr, hn, if_true]; rw [hfl0]; rfl) hrid ?_
    fun e L' => by simp only [Std.uncurry, branch_err', residual_err', bind_tc_ok]
  intro ld x' y H' hx' hsl' hfr hout hkept hps harcs
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  have hn' : H'.l.n ≠ 0 := by rw [hfr.next]; omega
  obtain ⟨x3, e3, hk3⟩ := spec_imp_exists (link.Link.key_run_spec (hfr.t ▸ hfits) hx' (by decide) hn'
    fun _ => by rw [hfr.keys, hfr.t, hfr.party, parts]; exact hkeys)
  have hx3 := linkIs_tailOf y hps (hk3.2.2.2 (by rw [hfr.bare, hbare]; decide))
  have eT : (tailOf H' y []).l.task = H.l.task := hfr.t
  have eS : (tailOf H' y []).l.party = H.l.party := hfr.party
  have eK : (tailOf H' y []).keys = H.keys := (keyedKeys_nil H' y.x hps).trans hfr.keys
  have eD : (tailOf H' y []).seeds = H.seeds := hfr.seeds
  have eN : (tailOf H' y []).l.n = 1 := by show H'.l.n = 1; rw [hfr.next, hfr.n, hn]
  obtain ⟨x4, e4, hk4⟩ := spec_imp_exists (link.Link.may_show_spec hx3 (by rw [eT]; omega) (hkept.at' ▸ hat) eN (hfr.start.trans hstart)
    (.inr (by rw [hx3.group.kind, eT]; exact kindOf_packed.2 ok'.packed)) seeds (by rw [eD]; exact hseeds))
  have hrT : ∀ j ∈ (tailOf H' y []).l.task.partners (tailOf H' y []).l.party, ((tailOf H' y []).runs j).length = 64 := by
    intro j hj
    simp only [tailOf]; rw [keyedKeys_nil H' y.x hps, keyedRuns_eq]; unfold keyRuns
    rw [if_pos (by simpa [tailOf] using hj)]; simp [Stream.read]
  have shows : ((tailOf H' y []).seeds.flatten ++ ((tailOf H' y []).l.task.partners (tailOf H' y []).l.party).flatMap
      (tailOf H' y []).runs).length ≤ Usize.max := by
    rw [List.length_append, List.length_flatMap, List.map_congr_left (g := fun _ => 64) hrT, eD, List.length_flatten,
      List.map_congr_left (g := fun _ => 64) h64, eT, eS, parts]
    have := List.length_erase_le (l := H.l.task.partyList) (a := H.l.party)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega
  have st : Party.Start x4 (tailOf H' y []) := ⟨hk4.2, by rw [hk4.1, hk3.1]; exact hsl', eN,
    by show (y.r :: H'.past).length = 1; rw [hfr.past, hpast0]; rfl, hfr.start.trans hstart, hfr.attempts.trans htr, eT ▸ hfits, eT ▸ ok',
    by rw [eT, eS]; exact hi, harcs, named_tailOf H' y, hrT, shows,
    fun hr => ⟨by rw [eD, eT]; exact hslen (by rwa [eT, eS] at hr), eD ▸ h64⟩, fun _ => by rw [eT, eS, eK]; exact hkeys,
    by rw [may_show_deals e4, key_run_deals e3, hkept.deals, hdeals]; nofun, hw⟩
  have pm := prepare_meets (party_ok laws st (eT ▸ hc)) st.at (tries := UScalar.cast .Usize task.attempts) (htt.trans (congrArg _ eT.symm))
  simp only [e3, e4, bind_tc_ok, moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq, kindOf_packed.2 ok'.packed, decide_true, if_true]
  rw [← hk3.1, ← hk4.1, ← eT, ← eS]
  refine meets_weaken pm (fun _ _ h => h) ?_
  rintro _ x5 ⟨_, H5⟩ ⟨outs, γ, rfl, rfl, h18, -, hw7, -, ho⟩
  have F := h18.frame
  have t5 : H5.l.task = H.l.task := F.t.trans eT
  have n5 : H5.l.n = 17 := by have := h18.count.1; dsimp only at this; omega
  exact ⟨outs, γ, rfl, rfl, ⟨h18.link, F.bare.trans (hfr.bare.trans hbare), n5, F.attempts.trans (hfr.attempts.trans htr), t5 ▸ ok', t5 ▸ hnp,
    by rw [t5, F.party, eS]; exact hi, h18.short, by rw [t5, F.party, eS, F.keys, eK]; exact hkeys,
    by rw [F.seeds, F.t, F.party, F.runs]; exact shows, hw⟩, t5, F.party.trans eS, F.start.trans (hfr.start.trans hstart), F.keys.trans eK,
    F.seeds.trans eD, by rw [F.t, F.party, F.runs]; exact hrT, h18.past.trans n5, hw7, x4, _, eT, eS, ho⟩
end Refine.MoulinMajorityFull.PackedRun
