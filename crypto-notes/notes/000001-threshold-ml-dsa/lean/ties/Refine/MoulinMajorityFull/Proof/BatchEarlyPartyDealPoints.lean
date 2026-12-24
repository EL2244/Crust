import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDeal
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealReceived
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealRun
open Common MoulinMajority MoulinMajority.Check
open moulin_majority_full.link.Link.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem tabP_of_map {l : List U64} {n : ℕ} {f : ℕ → Moulin.Fp} (h : l.map fpLaws.val = (List.range n).map f)
    (hg : ∀ a ∈ l, fpLaws.good a) : Check.Tab Check.IsP l n f := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun k hk => ⟨hg _ (List.getElem_mem hk), ?_⟩⟩
  have := congrArg (·[k]?) h
  simp [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range (hl ▸ hk)] at this
  simpa using this

omit X in
theorem tabQ_of_map {l : List U32} {n : ℕ} {f : ℕ → Fq} (h : l.map fqLaws.val = (List.range n).map f)
    (hg : ∀ a ∈ l, fqLaws.good a) : Check.Tab Check.IsQ l n f := by
  have hl : l.length = n := by simpa using congrArg List.length h
  refine ⟨hl, fun k hk => ⟨hg _ (List.getElem_mem hk), ?_⟩⟩
  have := congrArg (·[k]?) h
  simp [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range (hl ▸ hk)] at this
  simpa using this

theorem party_dealt (hG : G.Ok) (h64 : System.Platform.numBits = 64) {s : Stage} (hl : s ≠ .committed) {bare : Bool} {t : MoulinMajority.Task G} {i : Party G}
    (hnew : t.receivers = ∅) (hk0 : t.slots = 0) {x : link.Link} {H : Here G} (hR : MRel s bare t i x H) (hk : ∀ b, DealKeys H b)
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width < 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width < 2 ^ 21)
    (hcap : ∀ b, (t.plan.count t b).1 ≤ 4194302 ∧ (t.plan.count t b).2 ≤ 4194302)
    {deals : dealt.Deals} (hds : DealsAre deals t) {o : DealOwn} {dl : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hsend : deals.send x = ok (o, dl))
    {f more fs' : alloc.vec.Vec wire.Field} (hf : List.Forall₂ (FieldIs t 1 false) f.val [.deal false, .deal true])
    (hmk : ∀ c ∈ more.val, c.kind.val = 5 ∨ c.kind.val = 7) (hfs' : fs'.val = f.val ++ more.val)
    {x' : link.Link} {H' : Here G} {y : Landing G} {ld : link.received.Received} {n : Usize} {pts0 : dealt.Points}
    (hR' : MRel s bare t i x' H') (hK : Kept H H') (hnm : H'.streams = H.streams) (hO : MOut fs' ld H' y)
    (hn' : H'.l.n ≠ 0) (hy1 : y.n = 1) (htk : deals.take_at x' o ld n = ok pts0)
    (hroom : (t.plan.count t false).1 + n.val ≤ Usize.max) :
    Key.DealtAt t i (tailOneX H' y).own pts0 := by
  obtain ⟨⟨hx', -, -, -⟩, ht', hi', -, hfit, hA', -, hr64', -, -⟩ := hR'
  obtain ⟨⟨hx, hn0, -, -⟩, ht, hi, -, -, hA, -, hr64, -, -⟩ := hR
  obtain ⟨⟨kept, common, private', hL, hld, hpl, hcut⟩, -, -⟩ := hO
  subst ht' hi'
  obtain ⟨c0, c1, hc01, hc0, hc1⟩ : ∃ c0 c1, f.val = [c0, c1] ∧ FieldIs H'.l.task 1 false c0 (.deal false) ∧
      FieldIs H'.l.task 1 false c1 (.deal true) := by
    generalize f.val = u at hf
    rcases hf with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
    cases hnil
    exact ⟨_, _, rfl, h0, h1⟩
  have hF := hL.fields
  rw [hld, hfs', hc01] at hF
  obtain ⟨g0, u0, hg0, hF, e0⟩ := List.forall₂_cons_left_iff.1 hF
  obtain ⟨g1, rest', hg1, hrest', e1⟩ := List.forall₂_cons_left_iff.1 hF
  subst e1
  have eg0 : g0 = .deal false := ((fieldIs_deal_any hc0).unique hg0).symm
  have eg1 : g1 = .deal true := ((fieldIs_deal_any hc1).unique hg1).symm
  subst eg0 eg1
  change List.Forall₂ _ more.val rest' at hrest'
  have hsrc : ∀ g ∈ rest', g.sources H'.l.task H'.l.party = [] ∧ ∀ w by' to' x m, g ≠ .echo w by' to' x m := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk' : k < more.val.length := by rw [hrest'.length_eq]; exact hk
    have hc : FieldIs H'.l.task y.n kept more.val[k] rest'[k] := List.Forall₂.get hrest' hk' hk
    have hkd := hmk _ (List.getElem_mem hk')
    generalize more.val[k] = c at hc hkd
    generalize rest'[k] = g at hc
    cases g <;> first
      | (have := hc.2.2.1; omega)
      | (have := hc.2.2.1; split at this <;> omega)
      | (simp [Field.sources, Field.targets]; done)
      | exact hc.2.2.elim
  set l0 : Link G := { H'.l with n := y.n } with hl0
  have hnoe : ∀ g ∈ l0.fields, ∀ w by' to' x m, g ≠ .echo w by' to' x m := by
    rw [e0]; intro g hg w b' t' xx m he
    simp only [List.mem_cons] at hg
    rcases hg with rfl | rfl | hg
    · cases he
    · cases he
    · exact (hsrc g hg).2 w b' t' xx m he
  rw [cutAt_noEcho hnoe] at hcut
  have hp : PrivateFits H'.l.task H'.l.party l0.fields private' := privateFits_of_cut hcut
  have hx2 : LinkIs x' (tailOneX H' y) s := linkIs_tail hx' _ _ _ _ _ _
  have hpl' : ld.place = x'.place := by
    have h1 : (allParties H'.l.task)[ld.place.val]? = some H'.l.party := by rw [← partyOfPlace_eq]; exact hpl
    have h2 : (allParties H'.l.task)[x'.place.val]? = some H'.l.party := by rw [← partyOfPlace_eq]; exact hx'.place
    obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 h2
    have := ((allParties_nodup hfit.task).getElem_inj_iff).1 (g1.trans g2.symm)
    scalar_tac
  have hnd : ∀ b', ((Field.deal b').sources l0.task l0.party).Nodup := fun b' => (dealers_nodup _).filter _
  have ho : ReceivedIs (tailOneX H' y).own (tailOneX H' y) l0.fields private' := by
    refine ⟨rfl, fun b d hdm => ?_⟩
    have hne : d ≠ l0.party := by
      intro e
      have := (List.mem_filter.1 hdm).2
      simp only [Field.targets, decide_eq_true_eq, List.mem_filter] at this
      exact this.2.2.2.1 e.symm
    rw [e0, show (tailOneX H' y).own.received = l0.received y.x by
      show H'.l.task.receives y.n _ _ = _
      rw [Task.hands_plain hk0, if_pos hy1]; rfl]
    exact received_deal_rest l0 hk0 e0 (fun f hf => (hsrc f hf).1) hcut b hdm hnd hne
  have hfitH : LinkFits H.l.task := ht ▸ hfit
  have hc21H : ∀ b, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧
      ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21 := fun b => by rw [ht]; exact ⟨(hc21 b).1.le, (hc21 b).2.le⟩
  have huH : ∀ b, DealUnspent H b := fun b => hA.deal hfitH.task b fun f => by
    rw [ht]
    cases f
    · simp only [Bool.false_eq_true, if_false]; exact (hc21 b).1
    · simp only [if_true]; exact (hc21 b).2
  obtain ⟨r0, er0, -, hdeal, -⟩ := spec_imp_exists (dealt_send_spec hG hfitH hx hl hn0 hfitH.task hfitH.small
    hfitH.points (ht ▸ hds) hk huH (by rw [ht, hi]; exact hr64) hc21H h64)
  rw [hsend] at er0; simp only [Result.ok.injEq] at er0; subst er0
  have hkeys' : (tailOneX H' y).own.streams = H.own.streams := by
    funext j; show (H'.streams j).getD 0 = (H.streams j).getD 0; rw [hnm]
  have hcurve : ∀ b a g, PartyState.curve H'.l.task H'.l.party (tailOneX H' y).own b a g = PartyState.curve H'.l.task H'.l.party H.own b a g :=
    fun b a g => by unfold PartyState.curve; rw [hkeys']
  have hown : H'.l.party ∈ H'.l.task.dealers → ∀ b : Bool, let w := if b then o.2 else o.1
      w.1.val.map fpLaws.val = (List.range (ceilDiv (H'.l.task.plan.count H'.l.task b).1 H'.l.task.width)).map (fun g =>
        ((tailOneX H' y).own.curve H'.l.task H'.l.party b
          (if H'.l.party ∈ H'.l.task.holders b then G.point H'.l.party else 0) g).1) ∧
      w.2.val.map fqLaws.val = (List.range (ceilDiv (H'.l.task.plan.count H'.l.task b).2 H'.l.task.width)).map (fun g =>
        ((tailOneX H' y).own.curve H'.l.task H'.l.party b
          (if H'.l.party ∈ H'.l.task.holders b then G.point H'.l.party else 0) g).2) ∧
      (∀ y ∈ w.1.val, fpLaws.good y) ∧ (∀ y ∈ w.2.val, fqLaws.good y) := by
    intro hdl b
    simp only [hcurve]
    rw [← ht, ← hi] at hdl ⊢
    obtain ⟨a1, a2, a3, a4, -⟩ := hdeal hdl b
    cases b
    · exact ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4⟩
    · exact ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4⟩
  have hspec := dealt_take_at_spec (H := tailOneX H' y) hG hfit hx2 hl hn' hfit.task hfit.small hfit.points hds
    (fun b => dealKeys_congr (hk b) ht.symm hi.symm hnm hK.runs)
    (fun b => dealUnspent_congr (huH b) ht.symm hi.symm hK.runs)
    hL (by rw [e0]; rfl) hpl' hp _ ho o hown hr64' hcap n hroom
  rw [htk] at hspec
  obtain ⟨hpP, hkP, hnP, hnK, g1, g2, g3, g4⟩ := (spec_ok _).1 hspec
  have hold : H'.l.party ∈ H'.l.task.holders true := by
    obtain ⟨hme, hseat⟩ := place_party hx'.place
    have hm : H'.l.party ∈ allParties H'.l.task := hseat ▸ List.getElem_mem hme
    simp only [Task.holders, hnew, if_pos]
    simpa [allParties, Task.receiverList, hnew, Task.partyList] using hm
  obtain ⟨k1, k2⟩ := hkP hold
  refine ⟨tabP_of_map k1 g3, tabQ_of_map k2 g4, ?_⟩
  split_ifs with hdl
  · have hs0 : H'.l.party ∈ H'.l.task.holders false := by simpa [Task.holders] using hdl
    obtain ⟨p1, p2⟩ := hpP hs0
    exact ⟨tabP_of_map p1 g1, tabQ_of_map p2 g2⟩
  · exact (hnP (by show H'.l.party ∉ H'.l.task.holders false; simpa [Task.holders] using hdl)).1

theorem partyDealMeets (hG : G.Ok) (h64 : System.Platform.numBits = 64) {s : Stage} (hl : s ≠ .committed) {bare : Bool}
    {t : MoulinMajority.Task G} {i : Party G} {x : link.Link} {H : Here G} (hR : MRel s bare t i x H) (hn : H.l.n = 1)
    (hnh : ∀ S k ρ, t ≠ .reshare S k ρ) {sz : dealt.Sizes} (hsz : SizesIs sz t.plan) (hsized : Check.Sized t.plan)
    (hpre : Prog.PreStart sz.signs.val (sizesDealt sz)) {rest : List (MoulinMajority.Field G)}
    (hfl : t.rounds.getD 1 [] = .deal false :: .deal true :: rest)
    {more : alloc.vec.Vec wire.Field} (hmore : List.Forall₂ (FieldIs t 1 false) more.val rest)
    (hthin : Batch.ThinFields more) {data : alloc.vec.Vec (alloc.vec.Vec U8)} (hlen : data.val.length = rest.length)
    (hsent : ∀ k (hk : k < rest.length), i ∈ rest[k].senders t →
      Yields X.toTables (H.entry (dealBody t i H.own) rest[k]) (Rust.bytes (data.val[k]'(hlen ▸ hk)).val))
    (hunsent : ∀ k (hk : k < rest.length), i ∉ rest[k].senders t → (data.val[k]'(hlen ▸ hk)).val = [])
    (hk : ∀ b, DealKeys H b) (hmade : sz.made.val ≤ 2 ^ 40)
    (hc21 : ∀ b, ceilDiv (t.plan.count t b).1 t.width < 2 ^ 21 ∧ ceilDiv (t.plan.count t b).2 t.width < 2 ^ 21)
    (hsh : t.attempts ≠ 0 → bare = false → s = .shows)
    (hcap : ∀ b, (t.plan.count t b).1 ≤ 4194302 ∧ (t.plan.count t b).2 ≤ 4194302) :
    Meets X.toTables (·.line) endKind (prep.deal Moulin_majority_fullPrepRunning x sz more data)
      ((Batch.sendAfter (partyRole X.K) (dealBody t i H.own) ∅ false false .other).run H) x.line
      fun r x' v => ∃ pts c ld y H' pts0, r = .Ok (pts, c, ld) ∧ v.1 = .done (y.r, y.lst) ∧ v.2 = tailOneX H' y ∧
        MRel s bare t i x' H' ∧ (∃ fs', MOut fs' ld H' y) ∧ Kept H H' ∧ y.n = H.l.n ∧ H'.l.n = H.l.n + 1 ∧
        H'.streams = H.streams ∧ H'.past = H.past ∧ H'.l.ditherSalt = y.x.word ∧ SizesMade sz pts0 c pts ∧
        Key.DealtAt t i (tailOneX H' y).own pts0 := by
  obtain ⟨deals, own, dl, f, n, hds, ⟨o, rfl, hsend⟩, hd⟩ := partyDealOk hG h64 hl hR hn hnh hsz hsized hfl hmore hthin hlen hsent hunsent hk
    hmade hc21 hsh hcap
  have hI := partyRunning (X := X) hG s hl bare t i
  have hh := deal_meets hI h64 hR sz hpre more data hd
  obtain ⟨a, ea, ef⟩ := hd.fields
  have hea : a = x.quorum := by simpa [Moulin_majority_fullPrepRunning.quorum] using ea.symm
  subst hea
  have hR0 := hR
  obtain ⟨⟨hx, -, -, -⟩, ht, hi, -, hfit, -, -, -, -, -⟩ := hR0
  have hf : List.Forall₂ (FieldIs t 1 false) f.val [.deal false, .deal true] := by
    have := (spec_ok _).1 (ef ▸ dealt_fields_spec hG (ht ▸ hfit.task) (ht ▸ hfit.small) (ht ▸ hds) hx.group 1 false)
    rwa [ht] at this
  have hrest : rest = [] ∨ rest = [.octets t.partyList, .word 64] := (deal_rest hnh hfl).2
  have hmk : ∀ c ∈ more.val, c.kind.val = 5 ∨ c.kind.val = 7 := by
    intro c hc
    rcases hrest with rfl | rfl
    · rw [List.forall₂_nil_right_iff.1 hmore] at hc; simp at hc
    · obtain ⟨m0, m1, hv, h0, h1⟩ : ∃ m0 m1, more.val = [m0, m1] ∧
          FieldIs t 1 false m0 (.octets t.partyList) ∧ FieldIs t 1 false m1 (.word 64) := by
        generalize more.val = u at hmore
        rcases hmore with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
        cases hnil
        exact ⟨_, _, rfl, h0, h1⟩
      rw [hv] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inl h0.2.2.1
      · exact .inr h1.2.2.1
  have hnew : t.receivers = ∅ := by
    cases t with
    | reshare S k ρ => exact absurd rfl (hnh S k ρ)
    | _ => rfl
  have hroom : (t.plan.count t false).1 + n.val ≤ Usize.max := by
    have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
    obtain ⟨p1, p2, p3, p4⟩ := plan_small t hsized
    have := (hcap false).1
    have hr := (spec_ok _).1 (hd.room ▸ dealt_room_spec sz (by rw [umax, hsz.2.2.1]; omega))
    rw [umax, hr, hsz.2.2.1]; omega
  refine meets_weaken (meets_party_send_one X.K (Q := fun d L' y H' => MRel s bare t i L' H' ∧
      ∃ fs' pts0, fs'.val = f.val ++ more.val ∧ MOut fs' d.2.2 H' y ∧
        prep.taking Moulin_majority_fullPrepRunning L' deals (some o) d.2.2 n = ok pts0 ∧
        SizesMade sz pts0 d.2.1 d.1) ?_ hn) (fun _ _ h => h) ?_
  · refine meets_weaken hh (fun _ _ h => h) ?_
    rintro r x' ⟨v, H'⟩ ⟨hR', fs', pts0, pts, c, ld, y, hfs', rfl, hv, hO, htk, hsm⟩
    exact ⟨(pts, c, ld), y, rfl, hv, hR', fs', pts0, hfs', hO, htk, hsm⟩
  · rintro r x' ⟨v, H2⟩ ⟨⟨pts, c, ld⟩, y, H', rfl, hv, ⟨hR', fs', pts0, hfs', hO, htk, hsm⟩, hv2, hK, hyn, hnx, hnm, hpa, hnu⟩
    simp only [prep.taking, Moulin_majority_fullPrepRunning.link, bind_tc_ok] at htk
    exact ⟨pts, c, ld, y, H', pts0, rfl, hv, hv2, hR', ⟨fs', hO⟩, hK, hyn, hnx, hnm, hpa, hnu, hsm,
      party_dealt hG h64 hl hnew (deal_rest hnh hfl).1 hR hk hc21 hcap hds hsend hf hmk hfs' hR' hK hnm hO (by omega) (by omega) htk hroom⟩
end Refine.MoulinMajorityFull
