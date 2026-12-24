import Refine.MoulinMajorityFull.Proof.BatchBareKem
import Refine.MoulinMajorityFull.Proof.BatchBareRounder
import Refine.MoulinMajorityFull.Proof.BatchCheckedEarly
import Refine.MoulinMajorityFull.Proof.BatchCheckedFields
import Refine.MoulinMajorityFull.Proof.BatchCheckedFlow
import Refine.MoulinMajorityFull.Proof.CheckPads
import Refine.MoulinMajorityFull.Proof.LinkNamed
import Refine.MoulinMajorityFull.Proof.PackedRun
import Refine.MoulinMajorityFull.Proof.PackedRunParty
open Common Refine.MoulinMajorityFull.PackedRun Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem tail_bare (K : Kem) {y : Landing G} {H : Here G} (hn : y.n = 0) (hb : H.bare = true) (l : Line) :
    exec X.toTables ((Here.takeTail K y).run H).run l = (.ok (.ok ((y.r, y.lst), firstState y H)), l) := by
  rw [takeTail_rest]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, if_neg (show ¬ (y.n = 0 ∧ H.bare = false) by simp [hb]), lift, StateT.run_lift]
  exact (tailRest_first y H H hn l).1
theorem named_bare {y : Landing G} (H : Here G) (hn : y.n = 0) : let H' := firstState y H
    ∀ j ∈ (H'.l.task.partyList ++ H'.l.task.receiverList).erase H'.l.party, H'.streams j = some (arcOf H' j H'.l.party j, arcOf H' j j H'.l.party) := by
  intro H' j hj
  have e (o a b : Party G) : arcAt H o a b = arcOf H' o a b := by
    have u := (arc_ends H o a b ({ past := [], host := none } : Line)).1
    have v := (Here.arc_gives H o a b ({ past := [], host := none } : Line)).1
    exact Except.ok.inj (Exit.ok.inj (Prod.mk.inj (u.symm.trans v)).1)
  show (if y.n = 0 then _ else H.streams) j = _
  rw [if_pos hn]
  exact (lookup_graph (fun j => (arcAt H j H.l.party j, arcAt H j j H.l.party)) _ j hj).trans (by rw [e, e]; rfl)
theorem first_bare (K : Kem) (hG : G.Ok) {x : link.Link} {H : Here G} (hx : LinkIs x H .early) (hn : H.l.n = 0) (hb : H.bare = true)
    (hruns : ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party → blockAt 64 p (bytes x.run_keys.val) = H.runs j)
    (ht : H.l.task.Ok) (hnp : NewPoints H.l.task) (hs : Small H.l.task) (task : task.Task)
    {fs : alloc.vec.Vec wire.Field} {dt : alloc.vec.Vec (alloc.vec.Vec U8)} {s : Outgoing G (PartyState G)}
    (hstart : H.l.start = 0) (hnon : (H.staged s.step).l.fields.head? = some .nonces)
    (hF : Round X.toTables fs dt H (s.body H.own) s.echo s.lists s.spread s.step)
    (hok : RoundOk H .early (s.body H.own) s.echo s.lists s.spread s.step) (hfit : FormFits fs H s.step)
    (htf : TradeFits fs H .early s.step) (hshort : ShortLine x.line)
    (hrid : ∀ (c : Slice U8) (ns : List Bytes), bytes c.val = ns.flatten → (∀ y ∈ ns, y.length = 64) →
      ns.length = (allParties H.l.task).length → task.rid c ⦃ r => bytes r.val = List.ofFn (X.hashOf "rid" (H.l.parts ++ ns)) ⦄)
    {β γ : Type} {κ : Broadcast G → (Party G → Vals) → PreCommit G β} {R : core.result.Result γ End → link.Link → Last β × Here G → Prop}
    {Kc : core.result.Result link.received.Received End × link.Link → Result (core.result.Result γ End × link.Link)}
    (hk : ∀ ld x' y H', LinkIs x' H' .early → ShortLine x'.line → HeadFrame H H' s.spread y → H'.l.runBelow = H.l.runBelow → x'.deals = x.deals → ArcsGood (firstState y H') →
      Meets X.toTables (·.line) endKind (Kc (.Ok ld, x')) ((earlyP (partyRole X.K) (κ y.r y.lst)).run (firstState y H')) x'.line R)
    (herr : ∀ e L', Kc (.Err e, L') = ok (.Err e, L')) :
    Meets X.toTables (·.line) endKind (x.open task fs dt >>= Kc) ((earlyP (partyRole K) (.send s κ)).run H) x.line R := by
  have head := Link.open_kept_spec hG hx hn ht hnp hs task hF hok hfit htf hshort hrid (fun _ => hruns) hstart hnon
  rw [show (earlyP (partyRole K) (.send s κ)).run H = (Here.sendHead (s.body H.own) s.echo s.lists s.spread s.step).run H >>= fun v => match v.1 with
      | .last m => pure (.last m, v.2)
      | .done y => (Here.takeTail K y).run v.2 >>= fun u => (earlyP (partyRole K) (κ u.1.1 u.1.2)).run u.2 by
    simp only [earlyP, Role.oneRound, partyRole, StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
    refine bind_congr ?_
    rintro ⟨y | m, H'⟩
    · simp only [StateT.run_map, bind_map_left]
    · rfl]
  refine meets_bind_fun head ?_ fun r L' h he => ?_
  · rintro _ x' ⟨_, H'⟩ ⟨hx', hsl, ld, y, rfl, rfl, -, hfr, -, hkept⟩
    have y0 : y.n = 0 := hfr.n.trans hn
    have b' : H'.bare = true := hfr.bare.trans hb
    refine meets_exec_bind_asked (tail_bare K y0 b' _) fun good => ?_
    refine (Bare.early_kem K X.K (κ y.r y.lst) (firstState y H') (show H'.l.n ≠ 0 by rw [hfr.next]; omega)).meets ?_
    exact hk ld x' y H' hx' hsl hfr hkept.at' hkept.deals (learns_tail K y0 H' _ good _ _ (tail_bare K y0 b' _))
  · obtain ⟨e, rfl⟩ := endKind_err he
    exact ⟨_, herr e L', by cases e <;> first | exact he | (rename_i u; cases u <;> exact he)⟩
omit X in
theorem err_keeps {T : Type} {h : Halt} {e : End} {U : Type} (he : endKind (.Err e : core.result.Result T End) h) :
    endKind (.Err e : core.result.Result U End) h := by cases e <;> first | exact he | (rename_i u; cases u <;> exact he)
omit X in
theorem with_deals {x : link.Link} {s} {P : link.Link → Prop} (h : x.may_disclose s ⦃ P ⦄) : x.may_disclose s ⦃ a => P a ∧ a.deals = x.deals ⦄ := by
  obtain ⟨a, e, p⟩ := WP.spec_imp_exists h
  rw [e]
  refine (WP.spec_ok _).2 ⟨p, ?_⟩
  unfold link.Link.may_disclose at e
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, massert] at e
  obtain ⟨b, eb⟩ : ∃ b, x.quorum.val.kind.is_batch = ok b := by cases x.quorum.val.kind <;> exact ⟨_, by simp only [task.Kind.is_batch]; rfl⟩
  simp only [eb, bind_tc_ok] at e
  split_ifs at e <;> first | (simp at e; done) | (simp only [bind_tc_ok, Result.ok.injEq] at e; rw [← e])
theorem checked_bare (K : Kem) (laws : ring.HeldLaws X) (wide : Usize.max = 2 ^ 64 - 1) {H : Here G} {L : link.Link} {task : moulin_majority_full.task.Task}
    {c : params.Params} {nonce : alloc.vec.Vec U8} {seeds : secret.Secret (alloc.vec.Vec U8)} {S : Finset (Party G)} {key : KeyInfo} {n : Size}
    (hL : LinkIs L H .early) (hn : H.l.n = 0) (hbare : H.bare = true) (ht : H.l.task = .batch S key n) (hfits : LinkFits H.l.task)
    (hruns : ∀ p j, partyOfPlace H.l.task p = some j → j ∈ H.l.task.partners H.l.party → blockAt 64 p (bytes L.run_keys.val) = H.runs j)
    (r64 : ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
    (hseeds : bytes seeds.val = H.seeds.flatten) (h64 : ∀ y ∈ H.seeds, y.length = 64)
    (hslen : H.seeds.length = if H.l.party ∈ H.l.task.rounders then H.l.task.candidates else 0) (hkind : task.kind = kindOf H.l.task)
    (hdeals : ∀ d ∈ L.deals, MoulinMajorityFull.Packed.DealsIs d.val H.l.task)
    (htask : task.attempts.val = n.attempts) (hparts : (asked task).parts = H.l.parts) (few : task.parties.val.length ≤ 128)
    (htr : H.l.attempts = 0) (hstart : H.l.start = 0) (hpast : H.past = []) (hat : H.l.runBelow.isLeft) (hnonce : bytes nonce.val = H.l.nonce) (hnl : nonce.val.length = 64)
    (hshort : ShortLine L.line) (hc : ClassReads c (G.params H.l.task.committee)) :
    Meets X.toTables (fun L : link.Link => (L.line : Line)) endKind (batch.checked L task c nonce seeds)
      ((early K (.send {} fun _ _ => if H.l.task.slots ≠ 0 then piece H.l.task H.l.party >>= fun _ => .done () else
        batchShows H.l.task H.l.party >>= fun y => H.l.task.plan.check H.l.task H.l.party y.2.1 y.2.2.1)).run H) L.line fun r _ _ => ∃ outs, r = .Ok outs := by
  have hG := hfits.ok
  have htOk := hfits.task
  have hsmall := hfits.small
  have hnew : H.l.task.receivers = ∅ := by rw [ht]; rfl
  have hnp : NewPoints H.l.task := fun k h => by simp [Task.receiverList, hnew] at h
  obtain ⟨k4, k32, kd, -⟩ : 4 ≤ n.attempts ∧ n.attempts ≤ 32 ∧ 4 ∣ n.attempts ∧ _ := by have := htOk; rw [ht] at this; exact this.2.2.2
  have etr : H.l.task.attempts = n.attempts := by rw [ht]; rfl
  have hcands : H.l.task.candidates ≤ 64 := by unfold Task.candidates Task.audits; split_ifs <;> omega
  have hN := allParties_length_le hG htOk
  have hsl : H.seeds.length ≤ 64 := by rw [hslen]; split_ifs <;> omega
  obtain ⟨hp, hseat⟩ : ∃ hp : L.place.val < (allParties H.l.task).length, (allParties H.l.task)[L.place.val] = H.l.party :=
    List.getElem?_eq_some_iff.1 hL.place
  have hi : H.l.party ∈ H.l.task.parties := by
    have : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := hseat ▸ List.getElem_mem hp
    simpa [Task.receiverList, hnew, Task.partyList] using this
  have plen : (H.l.task.partners H.l.party).length ≤ (allParties H.l.task).length :=
    (List.subperm_of_subset (by
      unfold Task.partners; split_ifs
      exacts [(allParties_nodup htOk).erase _, (dealers_nodup _).erase _]) fun j u => List.mem_of_mem_erase (Linking.Step.partners_sub u)).length_le
  have hshows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max := by
    rw [List.length_append, seeds_flatten_length _ h64, List.length_flatMap, List.map_congr_left (g := fun _ => 64) r64]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]; omega
  unfold batch.checked
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Check.meets_step (quorum_number_spec hG htOk hnp hL.group L.place hp) fun u hu => ?_
  rw [hseat] at hu
  refine Check.meets_step (seed_hashes_spec _ _ u H.seeds (by simpa [alloc.vec.Vec.deref] using hseeds) h64 (by omega)) fun hashes hh => ?_
  simp only [alloc.vec.Vec.with_capacity]
  refine Check.meets_step (alloc.vec.Vec.push_spec _ nonce (by simp [alloc.vec.Vec.new]; scalar_tac)) fun d1 e1 => ?_
  refine Check.meets_step (alloc.vec.Vec.push_spec d1 hashes (by rw [e1]; simp [alloc.vec.Vec.new]; scalar_tac)) fun d2 e2 => ?_
  simp only [Std.lift, bind_tc_ok]
  have htt : (UScalar.cast UScalarTy.Usize task.attempts).val = H.l.task.attempts := by rw [etr, ← htask]; scalar_tac
  rw [hkind]
  refine Check.meets_step (first_spec H.l.task _ htt (by omega)) fun fs hfs => ?_
  have hfl0 : H.l.task.rounds.getD 0 [] = [.nonces, .octets (H.l.task.rounders.sort (· ≤ ·))] := by rw [ht]; exact batch_rounds_zero S key n
  have hdt : d2.val = [nonce, hashes] := by rw [e2, e1]; rfl
  have hnd : bytes nonce.deref.val = H.l.nonce := by simpa [alloc.vec.Vec.deref] using hnonce
  have hhl : H.l.party ∈ H.l.task.rounders → hashes.val.length = 192 * H.l.task.candidates := fun hr => by
    have := congrArg List.length hh
    simp only [bytes, List.length_map] at this
    rw [this, seedHashes_length, hslen, if_pos hr]
  unfold early
  refine first_bare K hG hL hn hbare hruns htOk hnp hsmall task (s := {}) hstart
    (by simp only [Here.staged, Link.fields, htr, hn, if_true]; rw [hfl0]; rfl)
    (first_round hn htr hfl0 hfs hdt hnonce hnl (fun _ => by rw [hh, hnd, hu]) hhl) (first_roundOk hn htr hfl0)
    (first_formFits hn htr hfl0 hfs hnew (by omega) (by omega))
    (first_tradeFits hn htr hfl0 hfs hnew (List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) hp))
      (by show 8 * (64 * (allParties H.l.task).length) + 64 ≤ _; omega) hshows) hshort
    (fun s ns e l64 _ => spec_mono (task_sid_spec task (by omega) s) fun r er => by rw [er, hparts, e, sixties_flatten l64]; rfl) ?_ ?_
  swap
  · intro e L'; simp [Check.branch_err, Check.residual_err]
  intro ld x' y H' hx' hsl' hfr hat' hdl good
  have y0 : y.n = 0 := hfr.n.trans hn
  have n1 : H'.l.n = 1 := by rw [hfr.next, y0]
  have b' : H'.bare = true := hfr.bare.trans hbare
  simp only [uncurry_apply_pair, Check.branch_ok, bind_tc_ok]
  refine Check.meets_step (link.Link.key_run_spec (hfr.t ▸ hfits) hx' (by decide) (by omega) fun u => (u b').elim) fun x3 hk3 => ?_
  obtain rfl := hk3.2.2.1 b'
  set H₁ := firstState y H' with e₁
  have eT : H₁.l.task = H.l.task := hfr.t
  have eS : H₁.l.party = H.l.party := hfr.party
  have hx1 : LinkIs x3 H₁ .early := ⟨hx'.group, hx'.place, hx'.keys, hx'.sid, hx'.digest, hx'.round, hx'.runs, hx'.erased, hx'.early,
    hx'.seeds, hx'.mode, hx'.showing⟩
  refine Check.meets_step (with_deals (link.Link.may_show_spec hx1 (by rw [eT]; omega) (show H'.l.runBelow.isLeft from hat' ▸ hat) n1
    (hfr.start.trans hstart) (by rw [hx1.group.kind, eT, ht]; rcases n with ⟨_, _ | _, _⟩ <;> simp [kindOf]) seeds (hseeds.trans (congrArg _ hfr.seeds.symm)))) fun x4 ⟨hk4, dl4⟩ => ?_
  have r1 : ∀ j ∈ H₁.l.task.partners H₁.l.party, (H₁.runs j).length = 64 := by
    rw [eT, eS, show H₁.runs = H.runs from hfr.runs]; exact r64
  have ol : H.l.task.partyList.length ≤ (allParties H.l.task).length := by simp [allParties]
  have w64 : System.Platform.numBits = 64 := by
    rcases System.Platform.numBits_eq with u | u
    · simp [Usize.max, Usize.numBits, u] at wide
    · exact u
  have seeded : H₁.l.party ∈ H₁.l.task.rounders → Audit.Seeded H₁ := fun hr => by
    rw [eT, eS] at hr; rw [Audit.Seeded, eT, show H₁.seeds = H.seeds from hfr.seeds, hslen, if_pos hr]; exact ⟨rfl, h64⟩
  by_cases k0 : H.l.task.slots = 0
  swap
  · rw [kindOf_packed.2 k0, show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq .Packed .Packed = .ok true by
      simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq], if_pos k0]
    simp only [bind_tc_ok, if_true]
    have st : Party.Start x4 H₁ := ⟨hk4.2, hk4.1 ▸ hsl', n1, by show (y.r :: H'.past).length = 1; rw [hfr.past, hpast]; rfl,
      hfr.start.trans hstart, hfr.attempts.trans htr, eT ▸ hfits, eT ▸ ⟨hG, htOk, k0⟩, by rw [eT, eS]; exact hi, good, named_bare H' y0, r1,
      by rw [eT, eS, show H₁.seeds = H.seeds from hfr.seeds, show H₁.runs = H.runs from hfr.runs]; exact hshows, seeded,
      fun u => (by cases b'.symm.trans u), by rw [dl4, hdl, eT]; exact hdeals, w64⟩
    have pm := prepare_meets (party_ok laws st (eT ▸ hc)) st.at (htt.trans (by rw [← eT]; rfl))
    simp only [partySetting, eT, eS, hk4.1] at pm
    refine meets_of_eq (earlyP_bind (partyRole X.K) _ (piece H.l.task H.l.party) H₁).symm ?_
    rw [← bind_pure (packed.prepare.prepare_packed ..)]
    refine meets_st_bind_fun pm ?_ fun r L₁ h he => ⟨r, rfl, he⟩
    rintro _ x5 _ H5 ⟨outs, γ, rfl, rfl, -⟩
    exact meets_pure rfl rfl ⟨outs, rfl⟩
  have hC : Check.Checks H.l.task 11 := by have := Check.checks_of hG htOk hnew hsmall k0; rwa [if_neg (by omega)] at this
  have ht' : H.l.task = .batch S key H.l.task.attempts := by
    rw [ht] at k0 htOk ⊢
    obtain ⟨a, b, c⟩ := n
    obtain rfl : b = 0 := k0
    obtain ⟨-, rfl⟩ | ⟨u, -⟩ := htOk.2.2.2.2.2.2
    exacts [rfl, by omega]
  rw [show moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq (kindOf H.l.task) .Packed = .ok false by
    rw [ht']; simp [moulin_majority_full.task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, moulin_majority_full.task.Kind.read_discriminant, kindOf], if_neg (not_not.2 k0)]
  simp only [bind_tc_ok, Bool.false_eq_true, if_false]
  have es : EarlyStart H₁ :=
    { n := n1, past := by show (y.r :: H'.past).length = 1; rw [hfr.past, hpast]; rfl
      start := hfr.start.trans hstart, attempts := hfr.attempts.trans htr, fits := eT ▸ hfits, arcs := good, runs := r1
      showArcs := fun _ f hf => showArcs_of_named hG H₁ f hf (named_of_tail (named_bare H' y0) rfl rfl rfl rfl rfl rfl)
      showLen := by rw [eT, eS, show H₁.seeds = H.seeds from hfr.seeds, show H₁.runs = H.runs from hfr.runs]; exact hshows
      rounder := fun hr => rounder_start good hr (by rw [eT]; omega)
        (seeded hr)
        (fun j m => List.mem_toFinset.1 (rounders_subset hG (eT ▸ htOk) m)) r1 (named_bare H' y0)
      keys := fun u => by cases b'.symm.trans u
      dealKeys := dealArcs_of (named_first K y H' y0 _ x3.line _ _ (tail_bare K y0 b' _))
      wide := w64 }
  have hem := early_party hG (H := H₁) (bare := true) ⟨hk4.2, by show H'.l.n ≠ 0; omega, b', hk4.1 ▸ hsl'⟩ es
    (htt.trans (by rw [eT])) (eT ▸ hc) (S₀ := S) (kr := key) (by rw [eT]; exact ht') (by rw [eT, etr]; omega)
    (by rw [eT]; exact List.length_pos_of_mem ((Finset.mem_sort _).2 hi)) (by rw [eT]; omega)
  rw [eT, eS, hk4.1] at hem
  refine meets_of_eq (earlyP_bind (partyRole X.K) _ (batchShows H.l.task H.l.party) H₁).symm (meets_st_bind_fun hem ?_ fun r L₁ h he => ?_)
  swap
  · obtain ⟨e, rfl⟩ := endKind_err he; exact ⟨.Err e, by simp, err_keeps he⟩
  rintro r x5 (⟨out, seen, nn, r3⟩ | m) H5 ⟨hrel, fr, -, ha⟩
  swap; · exact ha.elim
  obtain ⟨rfl, cnt, prog, pts, outs, rfl, hleft, hready, -⟩ := ha
  dsimp only at hrel fr cnt hleft hready
  simp only [Check.branch_ok, bind_tc_ok, uncurry_apply_pair]
  have t5 : H5.l.task = H.l.task := fr.t.trans eT
  have r5 : ∀ j ∈ H5.l.task.partners H5.l.party, (H5.runs j).length = 64 := by rw [fr.t, fr.party, fr.runs]; exact r1
  have nb : ¬ H5.bare = false := by rw [fr.bare]; show ¬ H'.bare = false; simp [b']
  have hon : Check.OnLink H.l.task H.l.party 11 H5.own .shows (fun _ => True) 0 x5 H5 :=
    ⟨hrel.1, t5, fr.party.trans eS, cnt, fr.attempts.trans (hfr.attempts.trans htr), rfl, fun u => (nb u).elim, fun _ _ => rfl,
      fr.start.trans (hfr.start.trans hstart), by decide, fun f hf => Check.padReady_of (t5 ▸ htOk) (good.keep fr.keys fr.runs fr.sid fr.t fr.party) hf
        (fun _ => showArcs_of_named hG H5 f hf (named_of_tail (named_bare H' y0) fr.named fr.keys fr.runs fr.t fr.party fr.sid)) r5,
      by decide, hrel.2.2.2, trivial, by
        rw [t5, fr.party, eS, fr.seeds, fr.runs, show H₁.seeds = H.seeds from hfr.seeds, show H₁.runs = H.runs from hfr.runs]; exact hshows,
      fun _ => r5⟩
  rw [show afterLast (partyRole X.K) _ (.done (out, seen, 11, r3)) = earlyP (partyRole X.K) (Plan.check H.l.task H.l.task.plan H.l.party seen 11) >>= pure from
    (bind_pure _).symm]
  refine meets_st_bind_fun (Check.run_spec (K := X.K) laws hC (fun _ _ _ _ _ => trivial) hi hon hready hleft) ?_ fun r L₁ h he => ?_
  · rintro _ x6 _ H6 ⟨rfl, rfl, -⟩
    simp only [uncurry_apply_pair, Check.branch_ok, bind_tc_ok]
    exact meets_pure rfl rfl ⟨outs, rfl⟩
  · obtain ⟨e, rfl⟩ := endKind_err he; exact ⟨.Err e, by simp, err_keeps he⟩
end Refine.MoulinMajorityFull.Batch
