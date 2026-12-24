import Refine.MoulinMajorityFull.Proof.ReshareDealParty
import Refine.MoulinMajorityFull.Proof.ReshareDealPartySend
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyTake
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyTrade
import Refine.MoulinMajorityFull.Proof.ReshareFields
open Common MoulinMajority MoulinMajority.Check
open moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Check (Lands)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem privateFits_of_cut {l : Link G} {common private' : Bytes} {x : Cut G} (hx : l.cut common private' = some x) :
    PrivateFits l.task l.party l.fields private' := by
  unfold Link.cut at hx
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨z1, -, z2, h2, -⟩ := hx
  have := (Check.cutBy_pieces h2).2
  rw [cut_private_forms] at this
  exact this

theorem dealKeys_congr {H H' : Here G} {b : Bool} (h : DealKeys H b) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hn : H'.streams = H.streams) (hr : H'.runs = H.runs) : DealKeys H' b := by
  unfold DealKeys Here.own at *
  rw [ht, hs, hn, hr]; exact h

theorem dealUnspent_congr {H H' : Here G} {b : Bool} (h : DealUnspent H b) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hr : H'.runs = H.runs) : DealUnspent H' b := by
  unfold DealUnspent at *
  rw [ht, hs, hr]; exact h

def tailOne (H : Here G) (y : Landing G) : Here G := { H with
  l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z =>
    (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }, streams := H.streams, received := H.l.received y.x,
  dither := fun c => ([] : List Pair).getD c 0, wide := H.wide, past := y.r :: H.past }

def tailQuiet (H : Here G) (y : Landing G) : Here G := { H with
  l := { H.l with taken := (fit G.point H.l.task.parties H.l.task.f y.r.list).elim 0 fun z =>
    (List.range H.l.live).countP fun n => (z 0 n).1 = 1 }, past := y.r :: H.past }

theorem deal_lands (gok : G.Ok) {x0 : link.Link} {H0 : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (hk : H0.l.task = .reshare S key ρ) (hx : LinkIs x0 H0 .early) (hn : H0.l.n = 1) (hshort : ShortLine x0.line)
    (ht : H0.l.task.Ok) (hs : Small H0.l.task) (hnp : NewPoints H0.l.task) (f : LinkFits H0.l.task) (hb : H0.bare = false)
    (htries : H0.l.attempts = 0) (hseeds : H0.seeds = []) (hkeys : ∀ b, DealKeys H0 b) (hu : ∀ b, DealUnspent H0 b)
    (hruns : ∀ j ∈ H0.l.task.partners H0.l.party, (H0.runs j).length = 64) (h64 : System.Platform.numBits = 64)
    {ds : dealt.Deals} (hd : DealsAre ds H0.l.task)
    {own : ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq))) ×
      ((secret.Secret (alloc.vec.Vec field.Fp)) × (secret.Secret (alloc.vec.Vec field.Fq)))}
    {data : alloc.vec.Vec (alloc.vec.Vec U8)} (hsend : ds.send x0 = ok (own, data))
    {fs : alloc.vec.Vec wire.Field} (hfs : ds.fields x0.quorum.val = ok fs) :
    Lands (partyRole X.K) (·.line) X.toTables (x0.exchange fs data) (dealSent H0.l.task H0.l.party) H0 x0.line fun ld x' _ _ H' =>
      dealAt x0 H0 1 x' H' ∧ ∃ pts, ds.take_at x' own ld 0#usize = ok pts ∧ dealPts pts H' := by
  obtain ⟨hF, hok, hfit⟩ := deal_round_ok gok hk hx hn htries ht hs hnp f hkeys hu hruns h64 hd hsend hfs
  obtain ⟨fs', ef, hfs'⟩ := spec_imp_exists (dealt_fields_spec gok ht hs hd hx.group H0.l.n false)
  rw [hfs] at ef; simp only [Result.ok.injEq] at ef; subst ef
  have htf := deal_trade gok hk htries hn ht hseeds hruns hfs'
  have hL := lands_party_head gok hx (by omega) ht hnp hs hF hok hfit htf hshort (T := tailOne)
    (fun y H'' hH => party_tail_one X.K y H'' (by rw [hH.n, hn]) (by rw [hH.seeds, hseeds]) (by rw [hH.t, hk]; rfl))
    (fun H'' y x' h => linkIs_tail h _ _ _ _ _ _)
  refine meets_weaken hL (fun _ _ h => h) ?_
  rintro r x' ⟨v1, H'⟩ ⟨ld, z, rfl, hv, hLk, hS, hP, hKk, y, H'', hO, hH, rfl⟩
  refine ⟨ld, z, rfl, hv, ?_⟩
  have e1 : (tailOne H'' y).l.task = H0.l.task := hH.t
  have e2 : (tailOne H'' y).l.party = H0.l.party := hH.party
  refine ⟨⟨hLk, hS, ⟨hH.t, hH.party, by show H''.l.n = _; rw [hH.next, hH.n], hH.attempts, hH.start, hH.bare, hH.keys,
    hH.named, hH.runs, hH.seeds, by show H''.l.sid = _; exact hH.sid (by omega)⟩, hP, hKk⟩, ?_⟩
  obtain ⟨kept, common, private', hLd, -, hpo, hcut⟩ := hO
  set l0 : Link G := { H''.l with n := y.n } with hl0
  have hfl0 : l0.fields = [.deal false, .deal true] := by
    rw [Coordinator.Again.fields_of (show l0.attempts = 0 from hH.attempts.trans htries)]
    show H''.l.task.rounds.getD y.n [] = _
    rw [hH.t, hk, hH.n, hn]; rfl
  have hb'' : H''.bare = false := hH.bare.trans hb
  rw [hb'', cutAt_false] at hcut
  rw [hfl0] at hLd
  have f' : LinkFits (tailOne H'' y).l.task := by rw [e1]; exact f
  have ht' : (tailOne H'' y).l.task.Ok := by rw [e1]; exact ht
  have hs' : Small (tailOne H'' y).l.task := by rw [e1]; exact hs
  have hnp' : NewPoints (tailOne H'' y).l.task := by rw [e1]; exact hnp
  have hd' : DealsAre ds (tailOne H'' y).l.task := by rw [e1]; exact hd
  have hn' : (tailOne H'' y).l.n ≠ 0 := by show H''.l.n ≠ 0; rw [hH.next]; omega
  have hpl : ld.place = x'.place := by
    have h1 : (allParties H0.l.task)[ld.place.val]? = some H0.l.party := by
      have := hpo; rw [hH.t, hH.party] at this; simpa [partyOfPlace, allParties] using this
    have h2 : (allParties H0.l.task)[x'.place.val]? = some H0.l.party := by
      have := hLk.place; rw [e1, e2] at this; simpa [partyOfPlace, allParties] using this
    obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 h1
    obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 h2
    have := ((allParties_nodup ht).getElem_inj_iff).1 (g1.trans g2.symm)
    scalar_tac
  have hp : PrivateFits (tailOne H'' y).l.task (tailOne H'' y).l.party [.deal false, .deal true] private' := by
    have := privateFits_of_cut hcut; rw [hfl0] at this; exact this
  have hnd : ∀ b', ((Field.deal b').sources l0.task l0.party).Nodup := fun b' =>
    (dealers_nodup _).filter _
  have ho : ReceivedIs (tailOne H'' y).own (tailOne H'' y) [.deal false, .deal true] private' := by
    refine ⟨rfl, fun b d hdm => ?_⟩
    have hne : d ≠ l0.party := by
      intro e
      have := (List.mem_filter.1 hdm).2
      simp only [Field.targets, decide_eq_true_eq, List.mem_filter] at this
      exact this.2.2.2.1 e.symm
    exact received_deal l0 (by show H''.l.task.slots = 0; rw [hH.t, hk]; rfl) hfl0 hcut b hdm hnd hne
  obtain ⟨r0, er0, -, hdeal, -⟩ := spec_imp_exists (dealt_send_spec gok f hx (by decide) (by omega) ht hs hnp hd hkeys hu hruns
    (reshare_per_le gok ht hk) h64)
  rw [hsend] at er0; simp only [Result.ok.injEq] at er0; subst er0
  have hkeys' : (tailOne H'' y).own.streams = H0.own.streams := by
    funext j; show (H''.streams j).getD 0 = (H0.streams j).getD 0; rw [hH.named]
  have hcurve : ∀ b a g, PartyState.curve H0.l.task H0.l.party (tailOne H'' y).own b a g = PartyState.curve H0.l.task H0.l.party H0.own b a g :=
    fun b a g => by unfold PartyState.curve; rw [hkeys']
  have hown : (tailOne H'' y).l.party ∈ (tailOne H'' y).l.task.dealers → ∀ b : Bool, let w := if b then own.2 else own.1
      w.1.val.map fpLaws.val = (List.range (ceilDiv ((tailOne H'' y).l.task.plan.count (tailOne H'' y).l.task b).1
        (tailOne H'' y).l.task.width)).map (fun g => ((tailOne H'' y).own.curve (tailOne H'' y).l.task (tailOne H'' y).l.party b
          (if (tailOne H'' y).l.party ∈ (tailOne H'' y).l.task.holders b then G.point (tailOne H'' y).l.party else 0) g).1) ∧
      w.2.val.map fqLaws.val = (List.range (ceilDiv ((tailOne H'' y).l.task.plan.count (tailOne H'' y).l.task b).2
        (tailOne H'' y).l.task.width)).map (fun g => ((tailOne H'' y).own.curve (tailOne H'' y).l.task (tailOne H'' y).l.party b
          (if (tailOne H'' y).l.party ∈ (tailOne H'' y).l.task.holders b then G.point (tailOne H'' y).l.party else 0) g).2) ∧
      (∀ y ∈ w.1.val, fpLaws.good y) ∧ (∀ y ∈ w.2.val, fqLaws.good y) := by
    intro hdl b
    simp only [e1, e2] at hdl ⊢
    simp only [hcurve]
    obtain ⟨a1, a2, a3, a4, -⟩ := hdeal hdl b
    cases b
    · exact ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4⟩
    · exact ⟨by simpa using a1, by simpa using a2, by simpa using a3, by simpa using a4⟩
  obtain ⟨pts, ept, hpts⟩ := spec_imp_exists (dealt_take_at_spec gok f' hLk (by decide) hn' ht' hs' hnp' hd'
    (fun b => dealKeys_congr (hkeys b) e1 e2 hH.named hH.runs) (fun b => dealUnspent_congr (hu b) e1 e2 hH.runs)
    hLd (by rfl) hpl hp _ ho own hown (fun j hj => by
      show (H''.runs j).length = 64; rw [hH.runs]; rw [e1, e2] at hj; exact hruns j hj)
    (fun b => by rw [e1, hk]; cases b <;> simp [Plan.count]) 0#usize (by rw [e1, hk]; simp [Plan.count]; scalar_tac))
  exact ⟨pts, ept, hpts⟩

theorem commit_lands (gok : G.Ok) {x0 : link.Link} {H0 : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (hk : H0.l.task = .reshare S key ρ) (hn0 : H0.l.n = 1) (htries : H0.l.attempts = 0) (ht : H0.l.task.Ok) (hs : Small H0.l.task)
    (hnp : NewPoints H0.l.task) (hseat : H0.l.party ∈ H0.l.task.partyList ++ H0.l.task.receiverList)
    (htags : H0.bare = false → ∀ j ∈ (H0.l.task.partyList ++ H0.l.task.receiverList).erase H0.l.party, (H0.keys j).length = 64)
    (hb : H0.bare = false) (hseeds : H0.seeds = []) (hruns : ∀ j ∈ H0.l.task.partners H0.l.party, (H0.runs j).length = 64)
    {x : link.Link} {H : Here G} (hA : dealAt x0 H0 2 x H) {fs : alloc.vec.Vec wire.Field}
    (hfsv : dealt = ok fs) :
    Lands (partyRole X.K) (·.line) X.toTables (x.exchange fs (vecOne (alloc.vec.Vec.new U8))) (commitSent H0.l.task) H x.line
      fun _ x' _ _ H' => dealAt x0 H0 3 x' H' ∧ ∀ pts, dealPts pts H → dealPts pts H' := by
  obtain ⟨hx, hsh, hD, hP0, hK0⟩ := hA
  obtain ⟨v, hv1, c, hcv, hcf⟩ := spec_imp_exists (reshare_dealt_spec (G := G))
  rw [hfsv] at hv1; simp only [Result.ok.injEq] at hv1; subst hv1
  have hkH : H.l.task = .reshare S key ρ := hD.t.trans hk
  have hnH : H.l.n = 2 := by rw [hD.n, hn0]
  have htrH : H.l.attempts = 0 := hD.attempts.trans htries
  have htH : H.l.task.Ok := hD.t ▸ ht
  have hseatH : H.l.party ∈ H.l.task.partyList ++ H.l.task.receiverList := by rw [hD.t, hD.party]; exact hseat
  have htagsH : H.bare = false → ∀ j ∈ (H.l.task.partyList ++ H.l.task.receiverList).erase H.l.party, (H.keys j).length = 64 := by
    rw [hD.t, hD.party, hD.keys, hD.bare]; exact htags
  have hls : commitSent H0.l.task = commitSent H.l.task := by rw [hD.t]
  rw [hls]
  obtain ⟨hF, hok, hfit⟩ := commit_round_ok (s := .committed) gok hkH hnH htrH (by decide) htH hseatH htagsH hcv hcf
  have hbH : H.bare = false := hD.bare.trans hb
  have htf := commit_trade gok hkH htrH hnH htH hbH (hD.seeds.trans hseeds)
    (by rw [hD.t, hD.party, hD.runs]; exact hruns) htagsH hcv (hcf H.l.task H.l.n false (by rw [hkH]; rfl))
  have hL := lands_party_head gok hx (by omega) htH (by rw [hD.t]; exact hnp) (by rw [hD.t]; exact hs) hF hok hfit htf hsh
    (T := tailQuiet)
    (fun y H'' hH => (party_quiet X.K y H'' (by rw [hH.n, hnH]) fun h => by
      have := h.2; rw [hH.t, hkH] at this; cases this).trans (by
        rw [Task.receives, if_pos (by rw [hH.t, hkH]; rfl), if_neg (by rw [hH.n, hnH]; decide)]; rfl))
    (fun H'' y x' h => linkIs_tail h _ H''.streams H''.received H''.dither H''.wide _)
  refine meets_weaken hL (fun _ _ h => h) ?_
  rintro r x' ⟨v1, H'⟩ ⟨ld, z, rfl, hv, hLk, hS, hP, hKk, y, H'', -, hH, rfl⟩
  refine ⟨ld, z, rfl, hv, ⟨hLk, hS, ⟨hH.t.trans hD.t, hH.party.trans hD.party, ?_, hH.attempts.trans hD.attempts,
    hH.start.trans hD.start, hH.bare.trans hD.bare, hH.keys.trans hD.keys, hH.named.trans hD.named,
    hH.runs.trans hD.runs, hH.seeds.trans hD.seeds, ?_⟩, hP.trans hP0, hKk.trans hK0⟩, fun pts hp => ?_⟩
  · show H''.l.n = _; rw [hH.next, hH.n, hD.n]
  · show H''.l.sid = _; exact (hH.sid (by omega)).trans hD.sid
  · have eo : (tailQuiet H'' y).own = H.own := by
      show (⟨fun j => (H''.streams j).getD 0, H''.received, H''.dither⟩ : PartyState G) = ⟨fun j => (H.streams j).getD 0, H.received, H.dither⟩
      rw [hH.named, hH.received, hH.dither]
    have et : (tailQuiet H'' y).l.task = H.l.task := hH.t
    have es : (tailQuiet H'' y).l.party = H.l.party := hH.party
    unfold dealPts at hp ⊢
    rw [eo, et, es]; exact hp

omit X in
theorem resharing_deals_are (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (hnew : (Task.reshare S key ρ : MoulinMajority.Task G).receivers ≠ ∅) :
    deals ⦃ ds => DealsAre ds (Task.reshare S key ρ : MoulinMajority.Task G) ⦄ := by
  unfold deals key_share.SHARE_Q
  step with Fips.len_l_spec as ⟨i1, hi1⟩
  refine spec_mono (dealt_resharing_spec (P := (Task.reshare S key ρ : MoulinMajority.Task G).plan) S key ρ _ ?_) ?_
  · simp [Array.make, hi1, key_share.SHARE]
  · rintro ds ⟨d0, d1, hv, k0, t0, c0, k1, t1, c1⟩
    refine ⟨d0, d1, hv, ⟨k0, by rw [t0]; rfl, c0⟩, ⟨k1, by rw [t1]; simp [hnew], c1⟩⟩

theorem reshare_deal_party (ok : G.Ok) {x0 : link.Link} {H0 : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
    (hk : H0.l.task = .reshare S key ρ) (hnew : H0.l.task.receivers ≠ ∅) (hx : LinkIs x0 H0 .early) (hn : H0.l.n = 1)
    (hshort : ShortLine x0.line) (ht : H0.l.task.Ok) (hs : Small H0.l.task) (hnp : NewPoints H0.l.task) (f : LinkFits H0.l.task)
    (hb : H0.bare = false) (htries : H0.l.attempts = 0) (hseeds : H0.seeds = [])
    (hkeys : ∀ b, DealKeys H0 b) (hu : ∀ b, DealUnspent H0 b) (hseat : H0.l.party ∈ H0.l.task.partyList ++ H0.l.task.receiverList)
    (htags : H0.bare = false → ∀ j ∈ (H0.l.task.partyList ++ H0.l.task.receiverList).erase H0.l.party, (H0.keys j).length = 64)
    (hruns : ∀ j ∈ H0.l.task.partners H0.l.party, (H0.runs j).length = 64) (h64 : System.Platform.numBits = 64) :
    ∃ parts, ReshareDeal H0.l.task H0.l.party (dealAt x0 H0) dealPts parts ∧ DealParts H0 parts := by
  obtain ⟨ds, hds, hdA⟩ := spec_imp_exists (resharing_deals_are (G := G) S key ρ (by rw [← hk]; exact hnew))
  have hd : DealsAre ds H0.l.task := by rw [hk]; exact hdA
  obtain ⟨r, er, -, hdeal, hnon⟩ := spec_imp_exists (dealt_send_spec ok f hx (by decide) (by omega) ht hs hnp hd hkeys hu hruns
    (reshare_per_le ok ht hk) h64)
  rcases r with ⟨own, data⟩
  obtain ⟨fs, efs, -⟩ := spec_imp_exists (dealt_fields_spec ok ht hs hd hx.group H0.l.n false)
  obtain ⟨d0, d1, hv, -, h1⟩ := id hd
  have hidx : Array.index_usize ds 1#usize = Result.ok d1 := by
    obtain ⟨z, ez, hz⟩ := spec_imp_exists (Array.index_usize_spec ds 1#usize (by simp [hv]))
    rw [ez, hz]; simp [hv]
  have g2 : Goods fpLaws own.2.1.val ∧ Goods fqLaws own.2.2.val := by
    by_cases hdl : H0.l.party ∈ H0.l.task.dealers
    · obtain ⟨-, -, a3, a4, -⟩ := hdeal hdl true
      exact ⟨by simpa [Goods] using a3, by simpa [Goods] using a4⟩
    · obtain ⟨a1, a2, -⟩ := hnon hdl 1 (by omega)
      simp at a1 a2
      exact ⟨by simp [Goods, a1], by simp [Goods, a2]⟩
  have hw : H0.l.task.width ≤ 256 := by
    have h1 := allParties_length_le ok ht
    rw [hk] at h1 ⊢
    unfold Task.width
    simp only [allParties, List.length_append, Task.dealers] at h1 ⊢
    have : (Task.reshare S key ρ : MoulinMajority.Task G).partyList = S.sort (· ≤ ·) := rfl
    rw [this] at h1
    omega
  have hol : own.2.1.val.length * H0.l.task.width ≤ Usize.max ∧ own.2.2.val.length * H0.l.task.width ≤ Usize.max := by
    have hbig := Code.usize_big
    by_cases hdl : H0.l.party ∈ H0.l.task.dealers
    · obtain ⟨a1, a2, -⟩ := hdeal hdl true
      have l1 := congrArg List.length a1
      have l2 := congrArg List.length a2
      simp at l1 l2
      have c1 : (H0.l.task.plan.count H0.l.task true).1 = 2960 := by rw [hk]; rfl
      have c2 : (H0.l.task.plan.count H0.l.task true).2 = 1312 := by rw [hk]; rfl
      have m1 := Nat.div_mul_le_self ((H0.l.task.plan.count H0.l.task true).1 + H0.l.task.width - 1) H0.l.task.width
      have m2 := Nat.div_mul_le_self ((H0.l.task.plan.count H0.l.task true).2 + H0.l.task.width - 1) H0.l.task.width
      rw [l1, l2]
      simp only [ceilDiv] at m1 m2 ⊢
      simp only [c1, c2] at m1 m2 ⊢
      constructor <;> scalar_tac
    · obtain ⟨a1, a2, -⟩ := hnon hdl 1 (by omega)
      simp at a1 a2
      simp [a1, a2]
  obtain ⟨p1, ep1, gp1, vp1⟩ := spec_imp_exists (deal_totals_spec fpLaws ok hx ht hs hnp h1
    (alloc.vec.Vec.deref own.2.1) (by simpa [alloc.vec.Vec.deref] using g2.1) (.inl rfl) (by simpa [alloc.vec.Vec.deref] using hol.1))
  obtain ⟨p2, ep2, gp2, vp2⟩ := spec_imp_exists (deal_totals_spec fqLaws ok hx ht hs hnp h1
    (alloc.vec.Vec.deref own.2.2) (by simpa [alloc.vec.Vec.deref] using g2.2) (.inr rfl) (by simpa [alloc.vec.Vec.deref] using hol.2))
  refine ⟨(p1, p2), ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro x H ⟨rfl, rfl⟩
    exact ⟨ds, own, data, fs, hds, er, ⟨d1, hidx, ep1, ep2⟩, efs,
      deal_lands ok hk hx hn hshort ht hs hnp f hb htries hseeds hkeys hu hruns h64 hd er efs⟩
  · rintro x H ⟨hx1, hs1, hD1, hP1, hK1⟩
    obtain ⟨x', ex', hx'⟩ := spec_imp_exists (link.Link.drop_run_keys_spec (x := x))
    subst hx'
    exact ⟨_, ex', rfl, linkIs_dropped hx1, hs1, hD1, hP1, hK1⟩
  · intro x H hA
    obtain ⟨fs3, e3, -⟩ := spec_imp_exists (reshare_dealt_spec (G := G))
    exact ⟨fs3, e3, commit_lands ok hk hn htries ht hs hnp hseat htags hb hseeds hruns hA e3⟩
  · intro hdl
    obtain ⟨a1, a2, -⟩ := hdeal hdl true
    simp only [if_true] at a1 a2
    refine ⟨by simpa using gp1, ?_, by simpa using gp2, ?_⟩
    · simp only at vp1 ⊢; rw [vp1]; simp only [alloc.vec.Vec.deref]; congr 1; simpa using a1
    · simp only at vp2 ⊢; rw [vp2]; simp only [alloc.vec.Vec.deref]; congr 1; simpa using a2

end Refine.MoulinMajorityFull
