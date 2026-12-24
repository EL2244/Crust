import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartLedger
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Free
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Opens
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Tests
open Refine.MoulinMajorityFull.Words MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Finset
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → Approvals.D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest) {M : ℕ}

theorem any_parts {D B' : Type} {rd : AdmitReads} {X : Tables} {q : PartyQ D B' ApprovalsQ} {dd : Bytes} {tk : Asked} {new : Bool}
    {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk) (h : q.admitAny rd X dd tk new = some (place, need, true)) :
    ∃ roster seat fits, (q.needOf X tk new = some need ∨ new = false ∧ tk.kind = 4 ∧ ∃ nm r b, tk.keyShare = some nm ∧
      q.keyShareOf X tk.committee nm = some (r, b) ∧ need = .batch r b) ∧ q.partyFits X tk need = some (roster, seat, fits) ∧
      placeIn tk new seat = some place ∧ fits = true ∧ tk.committee = X.hashed "cohort" [roster] := by
  by_cases h4 : tk.kind = 4
  · rw [PartyQ.admitAny, if_pos ((packedTask_iff htk).2 h4)] at h
    obtain ⟨rfl, nm, r, b, a, c, rfl, e, -, f, -, -, g⟩ := admitPacked_iff.1 h
    exact ⟨_, _, _, .inr ⟨rfl, h4, nm, r, b, a, c, rfl⟩, rfl, e, decide_eq_true f, g⟩
  · rw [PartyQ.admitAny, if_neg fun e => h4 ((packedTask_iff htk).1 e)] at h
    simp only [PartyQ.admit, Option.bind_eq_some_iff] at h
    obtain ⟨_, hn, ⟨roster, seat, fits⟩, hsf, _, hpl, hif⟩ := h
    split_ifs at hif
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    obtain ⟨rfl, rfl, hp⟩ := hif
    simp only [PartyQ.passes, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨roster, seat, fits, .inl hn, hsf, hpl, hp.1.1.1.1, hp.1.2⟩

theorem world_stored_st {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) {nm old key : Bytes}
    (hs : w.Stored k nm old key) : t.st.Stored k nm old key := by
  obtain ⟨h', a, b, r', hh', hb, hr, hold, hkey⟩ := hs
  obtain ⟨e, he, e1, -, e3, r'', hr'', hro, hrho, hT, -⟩ := (ht.disks h').toStored a b hb
  obtain ⟨f1, c1, n1, b1⟩ := savedIn_eq_some.1 hr
  obtain ⟨f2, c2, n2, b2⟩ := savedIn_eq_some.1 hr''
  have er : r' = r'' := Saved.bytes_inj f1 f2 c1 c2 (b1.trans b2.symm)
  subst er
  refine ⟨e, he, n2.symm.trans n1, ?_, ?_, by rw [e1]; exact hh'⟩
  · rw [← hro]; exact hold
  · rw [ht.stored.keys e he, ← hrho, ← hT]; exact hkey

theorem admit_newN_joinS (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (hpass : w.Passes k N h (if new then .join dd else .start dd)) {tk : Asked}
    (htk : taskIn dd = some tk) {x : TaskOf} (hx : readTask dd = some x)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) :
    (x.kind = 3 → ∀ ρ' d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.new = some (ρ', d') → 1 ≤ committeeSize d') ∧
    (x.kind = 3 → new = true → ∃ e ∈ t.st.stored, e.called = x.keyShare ∧ e.committee = x.committee ∧
      some e.key = ((decodeParts dd).bind fun q => q[7]?)) := by
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  have hnewN : x.kind = 3 → ∀ ρ' d', (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.new = some (ρ', d') →
      1 ≤ committeeSize d' := by
    intro hk3 ρ' d' hρ'
    have hk3' : tk.kind = 3 := Fin.ext (by have e0 := hk3; rw [hxe] at e0; simpa using e0)
    obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact Option.isSome_iff_exists.1 h3
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact Option.isSome_iff_exists.1 h3
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
    have hxr : x.keyShare = nm := by rw [hxe, hnm]; rfl
    have hxn : x.new = nw := by rw [hxe, hnw, hk3']; rfl
    rw [hxn] at hρ'
    have hρ0 : t.st.committeeBy nw = some (ρ', d') := hρ'
    have htq := ht.takes h q hq
    have hfits : ∀ dr, committeeTakes (Tables.of k r d) dr → 1 ≤ committeeSize dr := fun dr hd => by
      have := hd.1.three; have := hd.1.le; omega
    cases new
    · have hap : 0 < (p.resharing.lookup (nm, nw)).getD 0 := by
        simpa [Proc.Approves, hk3, hxr, hxn] using happ
      have hrun : 0 < runsAt q.party.approvals.old (digOf nm, digOf nw) := by
        rw [runsAt, (hpt.mem.resharing nm nw lnm lnw).1]; exact hap
      obtain ⟨⟨d0, m0⟩, hq0⟩ : ∃ v, q.party.approvals.old (digOf nm, digOf nw) = some v := by
        cases hv : q.party.approvals.old (digOf nm, digOf nw) with
        | none => rw [runsAt, hv] at hrun; simp at hrun
        | some v => exact ⟨v, rfl⟩
      have hd' : d' = d0 := (hpt.mem.resharing nm nw lnm lnw).2 d0 m0 hq0 ρ' d' hρ0
      rw [hd']
      exact hfits d0 (htq.2.1 _ _ hq0)
    · have hap : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1) := by
        simpa [Proc.Approves, hk3, hxr, hxn] using happ
      have hrun : 0 < runsAt q.party.approvals.new (digOf nm, digOf nw) := by
        rw [runsAt, (hpt.mem.joining nm nw lnm lnw).1]; exact hap
      obtain ⟨⟨jq, m0⟩, hq0⟩ : ∃ v, q.party.approvals.new (digOf nm, digOf nw) = some v := by
        cases hv : q.party.approvals.new (digOf nm, digOf nw) with
        | none => rw [runsAt, hv] at hrun; simp at hrun
        | some v => exact ⟨v, rfl⟩
      have hd' : d' = jq.new := ((hpt.mem.joining nm nw lnm lnw).2 jq m0 hq0).1 ρ' d' hρ0
      rw [hd']
      exact hfits jq.new (htq.2.2 _ _ hq0).2
  have hjoinS : x.kind = 3 → new = true → ∃ e ∈ t.st.stored, e.called = x.keyShare ∧ e.committee = x.committee ∧
      some e.key = ((decodeParts dd).bind fun q => q[7]?) := by
    intro hk3 hn3
    subst hn3
    obtain ⟨pp, hpp, hst⟩ := hpass.2.2.2.2.2.2.1 dd rfl
    rw [taskIn_decode htk] at hpp
    obtain rfl := Option.some_inj.1 hpp
    obtain ⟨e, he, e1, e2, e3, -⟩ := world_stored_st k N fin out last pq ht hst
    have hk3' : tk.kind = 3 := Fin.ext (by have e0 := hk3; rw [hxe] at e0; simpa using e0)
    refine ⟨e, he, by rw [e1, hxe]; simp [Asked.parts], by rw [e2, hxe]; simp [Asked.parts], ?_⟩
    rw [taskIn_decode htk, e3]
    obtain ⟨-, -, hnw3, hkey3⟩ : tk.kind = 3 ∧ tk.keyShare.isSome ∧ tk.new.isSome ∧ tk.key.isSome := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | h3 | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact h3
    obtain ⟨nw, hnw⟩ := Option.isSome_iff_exists.1 hnw3
    obtain ⟨ky, hky⟩ := Option.isSome_iff_exists.1 hkey3
    simp [Asked.parts, hnw, hky]
  exact ⟨hnewN, hjoinS⟩

theorem t1_admit (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (hR : Reach k M) (d : Drawn) (n : ℕ)
    (hn : n < M) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    (hruns : t.below.1.2.2.1.runs.length ≤ t.st.links)
    (hleads : ∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
      if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links)
    (hrecs : ∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1)
    (hring : t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m)
    (hpk : t.below.2.1.pk = w.pk) :
    ∃ x j g rr, readTask dd = some x ∧
      (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j ∧
      ({ p with calls := p.calls + 1 } : Proc G).Approves new x ∧
      (t.st.put h { p with calls := p.calls + 1 }).Capped dd x ∧
      StartNeeds k (Tables.of k r d) t.held j dd g rr ∧
      ∃ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) ∧ task.Ok ∧
        j ∈ (task.parties ∪ task.receivers) \ G.corrupt ∧
        ∀ dty : Duty G, (∀ i ∈ openTargets task j, dty.hostKey i = committeeKey t.wires i) →
          (∀ i ∈ task.partyList ++ task.receiverList, i ≠ j → j ∈ task.parties → i ∈ task.parties → (∀ ρ, task ≠ .keygen ρ) →
            t.below.2.1.pairs.getD (keys i) [] = dty.keys i ∧ keys i < t.below.2.1.pairs.length) →
          OpensAt k t.below j task keys dty := by
  have hh : k.host h = h := hpass.1
  obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
  obtain ⟨x, j, hx, hj, happ, hpl⟩ := t1_admit_forward k N fin out last pq r d n hist w t ht h q p hq hp new dd box hbox htk hadm
    (fun _ nw hnw => hnew nw hnw)
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  have hrest := admit_rest (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new htk hadm hros hnew hx hj hpl
  have hhost : k.host j = h := admit_host k N fin out last pq r hG d n hist w t ht h hh hk p new dd hj
  obtain ⟨g, rr, hneeds⟩ := admit_needs k N fin out last pq r hG d n hist w t ht h q p hq hp new dd hx hj happ hhost hrest
  obtain ⟨hnewN, hjoinS⟩ := admit_newN_joinS k N fin out last pq r d n hist w t ht h q p hq hp new dd hpass htk hx happ
  obtain ⟨parts, task, keys, hT, hok, hjin⟩ :=
    admit_tests' k N fin out last pq r hG d n hist w t ht h hh p hp new dd hx hj hrest hk hnewN hjoinS
  have hnew' : new = true → j ∈ task.receivers := by
    intro hn3
    subst hn3
    obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, -, hcase⟩ := testsOf_some hT
    have hkv : x.kind = 3 := by
      by_contra hne
      simp [hx, St.partyFor, hne] at hj
    simp only [hx, Option.bind_some, St.partyFor, hkv] at hj
    obtain ⟨⟨ρ'', d''⟩, hρ'', hm⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨m, -, hm'⟩ := Option.bind_eq_some_iff.1 hm
    have hhome := (partyAt_point hm').1
    rcases hcase with ⟨hk1, -⟩ | ⟨y, xr, hk2, -⟩ | ⟨_, _, _, _, hk4, -⟩ | ⟨nw, y, xr, ρ', hk3, hm3, -, hρ', -, -, -, htask, -⟩
    · have := (readTask_parts hdec hx).1; rw [hkv] at this; omega
    · have := (readTask_parts hdec hx).1; rw [hkv] at this; omega
    · have := (readTask_parts hdec hx).1; rw [hkv] at this; omega
    · rw [htask]
      have hxn' : x.new = nw := by
        have := (readTask_parts hdec hx).2.2.2; rw [this, hm3, if_pos (by rw [← (readTask_parts hdec hx).1, hkv])]; rfl
      rw [ht.wire.committees] at hρ'
      have : ρ' = ρ'' := by
        simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hρ''
        obtain ⟨e, hfe, he⟩ := hρ''
        rw [← hxn'] at hρ'
        rw [hfe] at hρ'
        simp only [Option.map_some, Option.some.injEq] at hρ'
        simp only [Prod.mk.injEq] at he
        rw [← hρ', he.1]
      simp only [Task.receivers, Setup.members, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hhome, this]
  exact ⟨x, j, g, rr, hx, hj, happ, admit_carried k N fin out last pq r hpq hG hw d n hist w t ht h p new dd hx hrest, hneeds,
    parts, task, keys, hT, hok, hjin,
    admit_opens' k N fin out last pq r hG hR d n hn hist w t ht h new dd hpass hT hok hjin hhost hnew' hk hruns hleads hrecs hring hpk⟩
theorem committee_sorted_points (hG : G.Ok) {ρ : ℕ} {dr : Bytes} (hL : Laid G ρ dr)
    (hlaid : ∀ m, 1 ≤ m → m ≤ committeeSize dr → ∃ j, partyAt (G := G) ρ m = some j) :
    ((G.members ρ).sort (· ≤ ·)).map G.point = List.range' 1 #(G.members ρ) := by
  have hcard := card_on_le hG ρ
  have hN : committeeSize dr = #(G.members ρ) := laid_n hL (by omega)
  have hr : Rising (List.range' 1 #(G.members ρ)) := by
    refine ⟨by simp; omega, List.pairwise_lt_range', fun v hv => ?_⟩
    simp only [List.mem_range'_1] at hv; omega
  have hh : committeeHolds dr (List.range' 1 #(G.members ρ)) = true := by
    simp only [committeeHolds, List.all_eq_true, decide_eq_true_eq, List.mem_range'_1]
    intro v hv; rw [hN]; omega
  have hS := parties_S hG hL hlaid hr hh
  have hf : ((G.members ρ).filter fun i => G.point i ∈ List.range' 1 #(G.members ρ)) = G.members ρ := by
    apply Finset.filter_true_of_mem
    intro i hi
    simp only [List.mem_range'_1]
    have h1 := (hG.1 i).1
    have h2 := point_le_card hG hL hlaid i hi
    omega
  rw [hf] at hS; exact hS

theorem olds_at {ρ : ℕ} {S : Finset (Party G)} (hS : S ⊆ G.members ρ) (hinj : Set.InjOn G.point (G.members ρ : Set (Party G)))
    {l : List ℕ} (hl : (S.sort (· ≤ ·)).map G.point = l) {pl : ℕ} (hp : pl < l.length) {j : Party G} (hj : j ∈ G.members ρ)
    (hpt : l[pl]? = some (G.point j)) : (S.sort (· ≤ ·))[pl]? = some j := by
  have hlen : pl < (S.sort (· ≤ ·)).length := by rw [← List.length_map (f := G.point), hl]; exact hp
  obtain ⟨i, hi⟩ : ∃ i, (S.sort (· ≤ ·))[pl]? = some i := ⟨_, List.getElem?_eq_getElem hlen⟩
  have himem : i ∈ S := (Finset.mem_sort _).1 (List.mem_of_getElem? hi)
  have hpi : G.point i = G.point j := by
    rw [← hl, List.getElem?_map, hi] at hpt; simpa using hpt
  rw [hi, hinj (hS himem) hj hpi]

theorem admit_place (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (task.partyList ++ task.receiverList)[place]? = some j := by
  intro parts task keys hT
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
  obtain ⟨x', j', hx', hj', happ, hpl⟩ := t1_admit_forward k N fin out last pq r d n hist w t ht h q p hq hp new dd box hbox htk hadm
    (fun _ nw hnw => hnew nw hnw)
  rw [hx] at hx'; obtain rfl := Option.some_inj.1 hx'
  rw [hj] at hj'; obtain rfl := Option.some_inj.1 hj'
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  have hrest := admit_rest (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new htk hadm hros hnew hx hj hpl
  obtain ⟨tA, x2, ρ0, rb, htk2, hx2, hρ0, hhold, -, -, -, -, -, -, -, -⟩ := hrest
  rw [htk] at htk2; obtain rfl := Option.some_inj.1 htk2
  rw [hx] at hx2; obtain rfl := Option.some_inj.1 hx2
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  rw [taskIn_decode htk] at hdec
  simp only [Asked.parts, Option.some.injEq, List.cons.injEq, List.cons_append, List.singleton_append] at hdec
  obtain ⟨-, hkd, hkb, hros', hsts, hnm, hmore⟩ := hdec
  rw [ht.wire.committees] at hρ
  obtain ⟨e0, hfe0, he01⟩ := Option.map_eq_some_iff.1 hρ
  have he0m : e0 ∈ t.st.committees := List.mem_of_find?_eq_some hfe0
  have he02 : e0.2.2 = tk.committee := by have := List.find?_some hfe0; simp at this; rw [this, hros']
  subst he01
  have hρ0' : ρ0 = e0.1 ∧ rb = e0.2.1 := by
    have : (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (e0.1, e0.2.1) := by
      simp only [St.committeeBy, St.put, hxe]
      rw [show (t.st.committees.find? fun x => decide (x.2.2 = tk.committee)) = some e0 by rw [hros']; exact hfe0]; rfl
    rw [hρ0] at this; exact ⟨(Prod.mk.inj (Option.some_inj.1 this)).1, (Prod.mk.inj (Option.some_inj.1 this)).2⟩
  obtain ⟨rfl, rfl⟩ := hρ0'
  have hL : Laid G e0.1 e0.2.1 := ht.committees.bytes e0 he0m
  have hlaid := ht.committees.laid e0 he0m
  have hinj : Set.InjOn G.point (G.members e0.1 : Set (Party G)) := (hG.2 e0.1).1.injOn
  have hseats := parties_S hG hL hlaid fits.parties hhold
  have hSeq : ((G.members e0.1).filter fun i => sts.tail.contains (Fin.ofNat 256 (G.point i))) =
      (G.members e0.1).filter fun i => G.point i ∈ tk.parties := by
    apply Finset.filter_congr
    intro i _
    have hb := point_byte hG i
    rw [← hsts]
    split_ifs
    · rw [widened_contains fits.parties.2.2 hb.2 hb.1]; simp
    · rw [counted_contains fits.parties.2.2 hb.2]; simp
  have hold : task.parties = (G.members e0.1).filter fun i => G.point i ∈ tk.parties := by
    rcases hcase with ⟨_, _, _, _, hS, _, htask, _⟩ | ⟨y2, x2', _, _, _, _, _, htask, _⟩ |
      ⟨sl, wk, y2, x2', _, _, -, _, _, _, htask, _⟩ |
      ⟨nw3, y3, x3, ρ3, _, _, _, _, _, _, _, htask, _⟩
    · rw [htask]; simp only [Task.parties]; exact hS.symm.trans hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
  have holds : task.partyList.map G.point = tk.parties := by simp only [Task.partyList]; rw [hold]; exact hseats
  have hlen : task.partyList.length = tk.parties.length := by rw [← List.length_map (f := G.point), holds]
  obtain ⟨roster', seat, fits', hn, hsf, hpl', -⟩ := any_parts htk hadm
  cases new
  ·
    simp only [placeIn, Bool.false_eq_true, if_false] at hpl'
    obtain ⟨hplen, hpat, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hpl'
    have hseat : tk.parties[place]? = some (G.point j) := by
      rw [List.getElem?_eq_getElem hplen]
      have := hpl rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen] at this
      simpa using this
    have hjρ : j ∈ G.members e0.1 := by
      simp only [hx, Option.bind_some, St.partyFor] at hj
      by_cases hk1 : x.kind = 1
      · simp only [hk1, Bool.false_eq_true, not_false_eq_true, and_self, if_true] at hj
        obtain ⟨⟨ρ'', d''⟩, hr'', hj2⟩ := Option.bind_eq_some_iff.1 hj
        split_ifs at hj2
        obtain ⟨⟨ρ3, d3⟩, hr3, hj3⟩ := Option.bind_eq_some_iff.1 hj2
        obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hj3
        have hx0 : x.committee = tk.committee := by rw [hxe]
        have : (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (e0.1, e0.2.1) := hρ0
        rw [this] at hr3
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some_inj.1 hr3)
        simp [Setup.members, (partyAt_point hm).1]
      · have hk23 : (x.kind = 2 ∨ x.kind = 3 ∨ x.kind = 4) := (readTask_kind hx).resolve_left hk1
        simp only [hk1, false_and, if_false, hk23, Bool.false_eq_true, not_false_eq_true, and_self, if_true] at hj
        obtain ⟨e, hfe, rfl⟩ := Option.map_eq_some_iff.1 hj
        have he := List.mem_of_find?_eq_some hfe
        have hpe := List.find?_some hfe
        simp only [decide_eq_true_eq] at hpe
        obtain ⟨rep0, -, -, -, -, -, hro⟩ := ht.ledger.storedRep e he
        rw [ht.committees.duty] at hro
        obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hro
        simp only [Prod.mk.injEq] at hy'
        have hye : y = e0 := ht.committees.inj y hy e0 he0m (by rw [hy'.2, hpe.1, hxe, he02])
        subst hye
        simp [Setup.members, hy'.1]
    have hsub : task.parties ⊆ G.members e0.1 := by rw [hold]; exact Finset.filter_subset _ _
    have := olds_at hsub hinj holds hplen hjρ hseat
    rw [List.getElem?_append_left (by rw [hlen]; exact hplen)]
    exact this
  ·
    have hn := hn.resolve_right fun u => by cases u.1
    have hk3 : x.kind = 3 := by
      by_contra hne
      simp [hx, St.partyFor, hne] at hj
    have hk3' : tk.kind = 3 := Fin.ext (by have e0' := hk3; rw [hxe] at e0'; simpa using e0')
    obtain ⟨nm0, hnm0⟩ : ∃ nm0, tk.keyShare = some nm0 := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact Option.isSome_iff_exists.1 h3
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact Option.isSome_iff_exists.1 h3
    have lnm : nm0.length = 64 := fits.long nm0 (by simp [hnm0])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
    have hxn : x.new = nw := by rw [hxe, hnw, hk3']; rfl
    simp only [PartyQ.needOf, show tk.kind.val = 3 from by rw [hk3']; rfl, Option.map_eq_some_iff] at hn
    obtain ⟨jq, hjq, rfl⟩ := hn
    simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf
    obtain ⟨seat', hseat', rfl, rfl, -⟩ := hsf
    simp only [placeIn, if_true, Option.some.injEq] at hpl'
    have hpair : ApprovalsQ.pairOf tk = some (digOf nm0, digOf nw) := by simp [ApprovalsQ.pairOf, hnm0, hnw]
    simp only [ApprovalsQ.joined, hpair, Option.bind_some, Option.map_eq_some_iff] at hjq
    obtain ⟨⟨jq', n0⟩, hjn, rfl⟩ := hjq
    simp only [hx, Option.bind_some, St.partyFor, hk3] at hj
    obtain ⟨⟨ρ', d'⟩, hr', hj2⟩ := Option.bind_eq_some_iff.1 hj
    obtain ⟨m, hm, hj3⟩ := Option.bind_eq_some_iff.1 hj2
    have hd' : d' = jq'.new := ((hmt.joining nm0 nw lnm lnw).2 jq' n0 hjn).1 ρ' d' (by rw [← hxn]; exact hr')
    subst hd'
    have hseatIn : partyOf jq'.new ((t.st.put h { p with calls := p.calls + 1 }).pk h) = some seat' := by
      rw [← hmt.own]; exact hseat'
    rw [hm] at hseatIn
    obtain rfl := Option.some_inj.1 hseatIn
    obtain ⟨hhome, hpoint⟩ := partyAt_point hj3
    simp only [St.committeeBy, St.put, Option.map_eq_some_iff] at hr'
    obtain ⟨e', hfe', he'⟩ := hr'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, he'2⟩ := he'
    rw [← he'2] at hm
    have he'm : e' ∈ t.st.committees := List.mem_of_find?_eq_some hfe'
    have hL' : Laid G e'.1 e'.2.1 := ht.committees.bytes e' he'm
    have hlaid' := ht.committees.laid e' he'm
    have hcard' := card_on_le hG e'.1
    have hN' : committeeSize e'.2.1 = #(G.members e'.1) := laid_n hL' (by omega)
    have hb := partyOf_bounds hm
    have hinj' : Set.InjOn G.point (G.members e'.1 : Set (Party G)) := (hG.2 e'.1).1.injOn
    have hnews := committee_sorted_points hG hL' hlaid'
    have hnew3 : task.receiverList = (G.members e'.1).sort (· ≤ ·) := by
      rcases hcase with ⟨hk1, -⟩ | ⟨y2, x2', hk2, -⟩ | ⟨_, _, _, _, hk2, -⟩ | ⟨nw3, y3, x3, ρ3, hk3'', hm3, -, hρ3, -, -, -, htask, -⟩
      · have := hkd.1; rw [hk3'] at this; rw [← this] at hk1; simp at hk1
      · have := hkd.1; rw [hk3'] at this; rw [← this] at hk2; simp at hk2
      · have := hkd.1; rw [hk3'] at this; rw [← this] at hk2; simp at hk2
      · rw [htask]
        simp only [Task.receiverList, Task.receivers]
        rw [hnw] at hmore
        simp only [List.nil_append, Option.toList_some, List.singleton_append] at hmore
        have hn3 : nw3 = nw := by rw [hm3] at hmore; exact (List.cons.inj hmore).1.symm
        rw [hn3, ht.wire.committees, ← hxn] at hρ3
        rw [hfe'] at hρ3
        simp only [Option.map_some, Option.some.injEq] at hρ3
        rw [← hρ3]
    have hjρ' : j ∈ G.members e'.1 := by simp [Setup.members, hhome]
    have hm1 : 1 ≤ m := hb.1
    have hm2 : m ≤ #(G.members e'.1) := hN' ▸ hb.2
    have hat : ((G.members e'.1).sort (· ≤ ·))[m - 1]? = some j :=
      olds_at (subset_refl _) hinj' hnews (by simp; omega) hjρ' (by rw [hpoint, List.getElem?_range' (by omega)]; congr 1; omega)
    rw [← hpl', ← hlen, show task.partyList.length + m - 1 = task.partyList.length + (m - 1) by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hnew3]
    exact hat

theorem lookup_alone {κ ν : Type} [BEq κ] [LawfulBEq κ] {l : List (κ × ν)} {x : κ × ν} (hx : x ∈ l)
    (hu : ∀ y ∈ l, y.1 = x.1 → y = x) : l.lookup x.1 = some x.2 := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    by_cases hy : y.1 = x.1
    · have := hu y (List.mem_cons_self ..) hy
      subst this; simp [List.lookup]
    · have hb : (x.1 == y.1) = false := by simpa [beq_iff_eq] using Ne.symm hy
      rw [List.lookup_cons, hb]
      simp only
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd rfl hy
      · exact ih hx' fun z hz e => hu z (List.mem_cons_of_mem _ hz) e

theorem committeeKey_passes {X : Tables} {n : ℕ} {hist : List Point} {w : World (partyQ (G := G) pq) X}
    {t : Beside k N fin out last} (ht : Tied k N fin out last X pq n hist w t) (hG : G.Ok) (hX : ∀ b, X.valid b = decide (k.K.key b))
    {x : ℕ × Bytes × Bytes} (hx : x ∈ t.st.committees) (hT : committeeTakes X x.2.1) {i : Party G} (hi : G.committee i = x.1) :
    k.K.key (committeeKey t.wires i) := by
  have hu : ∀ y ∈ t.st.committees, y.1 = x.1 → y = x := by
    intro y hy e
    have hw := ht.ledger.committeesOnce (y.1, y.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
      (x.1, x.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨x, hx, rfl⟩) (Or.inl e)
    simp only [Prod.mk.injEq] at hw
    have h2 : y.2.2 = x.2.2 := by rw [ht.committees.hashes y hy, ht.committees.hashes x hx, hw.2]
    exact Prod.ext hw.1 (Prod.ext hw.2 h2)
  have hlk : t.wires.committees.lookup (G.committee i) = some x.2 := by
    rw [ht.wire.committees, hi]; exact lookup_alone hx hu
  have hL : Laid G x.1 x.2.1 := ht.committees.bytes x hx
  have hcard := card_on_le hG x.1
  have hN : committeeSize x.2.1 = #(G.members x.1) := laid_n hL (by omega)
  have hin : i ∈ G.members x.1 := by simp [Setup.members, hi]
  have hp : G.point i - 1 < committeeSize x.2.1 := by
    have := point_le_card hG hL (ht.committees.laid x hx) i hin
    have := (hG.1 i).1
    omega
  have hv := hT.2 _ hp
  rw [hX] at hv
  simp only [committeeKey, hlk, Option.elim_some]
  exact of_decide_eq_true hv

theorem admit_takes (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) {tk : Asked} (htk : taskIn dd = some tk) {x : TaskOf} (hx : readTask dd = some x)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x) (hk3 : x.kind = 3)
    (hjoinE : new = true → ∃ e, p.joining.lookup (x.keyShare, x.new) = some e ∧ e.2.1 = x.committee) :
    (∀ ρ' d', t.st.committeeBy x.new = some (ρ', d') → committeeTakes (Tables.of k r d) d') ∧
    (new = true → ∀ ρ d', t.st.committeeBy x.committee = some (ρ, d') → committeeTakes (Tables.of k r d) d') := by
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  have hk3' : tk.kind = 3 := Fin.ext (by have e0 := hk3; rw [hxe] at e0; simpa using e0)
  obtain ⟨nm, hnm⟩ : ∃ nm, tk.keyShare = some nm := by
    rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, h3, -⟩ | ⟨h4, -⟩
    rotate_left 3; · rw [hk3'] at h4; cases h4
    · rw [hk3'] at h1; cases h1
    · rw [hk3'] at h2; cases h2
    · exact Option.isSome_iff_exists.1 h3
  obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
    rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
    rotate_left 3; · rw [hk3'] at h4; cases h4
    · rw [hk3'] at h1; cases h1
    · rw [hk3'] at h2; cases h2
    · exact Option.isSome_iff_exists.1 h3
  have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
  have lnw : nw.length = 64 := fits.long nw (by simp [hnw])
  have hxr : x.keyShare = nm := by rw [hxe, hnm]; rfl
  have hxn : x.new = nw := by rw [hxe, hnw, hk3']; rfl
  have htq := ht.takes h q hq
  cases new
  · have hap : 0 < (p.resharing.lookup (nm, nw)).getD 0 := by simpa [Proc.Approves, hk3, hxr, hxn] using happ
    have hrun : 0 < runsAt q.party.approvals.old (digOf nm, digOf nw) := by
      rw [runsAt, (hpt.mem.resharing nm nw lnm lnw).1]; exact hap
    obtain ⟨⟨d0, m0⟩, hq0⟩ : ∃ v, q.party.approvals.old (digOf nm, digOf nw) = some v := by
      cases hv : q.party.approvals.old (digOf nm, digOf nw) with
      | none => rw [runsAt, hv] at hrun; simp at hrun
      | some v => exact ⟨v, rfl⟩
    refine ⟨fun ρ' d' hρ' => ?_, fun e => by cases e⟩
    rw [hxn] at hρ'
    rw [(hpt.mem.resharing nm nw lnm lnw).2 d0 m0 hq0 ρ' d' hρ']
    exact htq.2.1 _ _ hq0
  · have hap : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1) := by simpa [Proc.Approves, hk3, hxr, hxn] using happ
    have hrun : 0 < runsAt q.party.approvals.new (digOf nm, digOf nw) := by
      rw [runsAt, (hpt.mem.joining nm nw lnm lnw).1]; exact hap
    obtain ⟨⟨jq, m0⟩, hq0⟩ : ∃ v, q.party.approvals.new (digOf nm, digOf nw) = some v := by
      cases hv : q.party.approvals.new (digOf nm, digOf nw) with
      | none => rw [runsAt, hv] at hrun; simp at hrun
      | some v => exact ⟨v, rfl⟩
    obtain ⟨hnewd, e, he, he1, heo, -⟩ := (hpt.mem.joining nm nw lnm lnw).2 jq m0 hq0
    have htk2 := htq.2.2 _ _ hq0
    refine ⟨fun ρ' d' hρ' => ?_, fun _ ρ d' hρ => ?_⟩
    · rw [hxn] at hρ'; rw [hnewd ρ' d' hρ']; exact htk2.2
    ·
      obtain ⟨e2, he2, he21⟩ := hjoinE rfl
      rw [hxr, hxn, he] at he2
      obtain rfl := Option.some_inj.1 he2
      rw [← he21] at hρ
      rw [heo ρ d' hρ]; exact htk2.1

theorem admit_core (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) :
    ({ p with calls := p.calls + 1 } : Proc G).Approves new x ∧
    T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j ∧ task.Ok ∧ j ∈ (task.parties ∪ task.receivers) \ G.corrupt ∧ k.host j = h := by
  have hh : k.host h = h := hpass.1
  obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
  obtain ⟨x', j', hx', hj', happ, hpl⟩ := t1_admit_forward k N fin out last pq r d n hist w t ht h q p hq hp new dd box hbox htk hadm
    (fun _ nw hnw => hnew nw hnw)
  rw [hx] at hx'; obtain rfl := Option.some_inj.1 hx'
  rw [hj] at hj'; obtain rfl := Option.some_inj.1 hj'
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  have hrest := admit_rest (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new htk hadm hros hnew hx hj hpl
  have hhost : k.host j = h := admit_host k N fin out last pq r hG d n hist w t ht h hh hk p new dd hj
  obtain ⟨hnewN, hjoinS⟩ := admit_newN_joinS k N fin out last pq r d n hist w t ht h q p hq hp new dd hpass htk hx happ
  obtain ⟨parts', task', keys', hT', hok, hjin⟩ :=
    admit_tests' k N fin out last pq r hG d n hist w t ht h hh p hp new dd hx hj hrest hk hnewN hjoinS
  rw [hT] at hT'
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Option.some_inj.1 hT') |>.imp id (fun e => Prod.mk.inj e)
  exact ⟨happ, hrest, hok, hjin, hhost⟩

theorem admit_side (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) →
      (new = false → j ∈ task.parties) ∧ (new = true → j ∈ task.receivers ∧ j ∉ task.parties) := by
  intro parts task keys hT
  obtain ⟨-, hrest, hok, -, -⟩ := admit_core k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box hbox hpass hk htk hadm hx hj hT
  have hpl := admit_place k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box hbox hpass hk htk hadm hx hj parts task keys hT
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨tA, x2, ρ0, rb, htk2, hx2, hρ0, hhold, -, -, -, -, -, -, -, -⟩ := hrest
  rw [htk] at htk2; obtain rfl := Option.some_inj.1 htk2
  rw [hx] at hx2; obtain rfl := Option.some_inj.1 hx2
  have hmem : j ∈ task.partyList ++ task.receiverList := List.mem_of_getElem? hpl
  obtain ⟨roster', seat, fits', hn', hsf', hpl', -⟩ := any_parts htk hadm
  have hdisj : ∀ i, i ∈ task.receivers → i ∉ task.parties := by
    intro i hin hio
    rcases task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩
    · simp [Task.receivers] at hin
    · simp [Task.receivers] at hin
    · obtain ⟨hsub, -, -, hne, -, -⟩ := hok
      simp only [Task.receivers, Task.parties, Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at hin hio hsub
      have := hsub hio
      simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and, Task.committee] at this
      exact hne (hin.symm.trans (Finset.mem_filter.1 this).2)
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  rw [taskIn_decode htk] at hdec
  simp only [Asked.parts, Option.some.injEq, List.cons.injEq, List.cons_append] at hdec
  obtain ⟨-, hkd, hkb, hros', hsts, hnm, hmore⟩ := hdec
  rw [ht.wire.committees] at hρ
  obtain ⟨e0, hfe0, he01⟩ := Option.map_eq_some_iff.1 hρ
  have he0m : e0 ∈ t.st.committees := List.mem_of_find?_eq_some hfe0
  subst he01
  have hL : Laid G e0.1 e0.2.1 := ht.committees.bytes e0 he0m
  have hlaid := ht.committees.laid e0 he0m
  have hrb : rb = e0.2.1 := by
    have he02 : e0.2.2 = tk.committee := by have := List.find?_some hfe0; simp at this; rw [this, hros']
    have : (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (e0.1, e0.2.1) := by
      simp only [St.committeeBy, St.put, hxe]
      rw [show (t.st.committees.find? fun x => decide (x.2.2 = tk.committee)) = some e0 by rw [hros']; exact hfe0]; rfl
    rw [hρ0] at this; exact (Prod.mk.inj (Option.some_inj.1 this)).2
  subst hrb
  have hseats := parties_S hG hL hlaid fits.parties hhold
  have hSeq : ((G.members e0.1).filter fun i => sts.tail.contains (Fin.ofNat 256 (G.point i))) =
      (G.members e0.1).filter fun i => G.point i ∈ tk.parties := by
    apply Finset.filter_congr
    intro i _
    have hb := point_byte hG i
    rw [← hsts]
    split_ifs
    · rw [widened_contains fits.parties.2.2 hb.2 hb.1]; simp
    · rw [counted_contains fits.parties.2.2 hb.2]; simp
  have hold : task.parties = (G.members e0.1).filter fun i => G.point i ∈ tk.parties := by
    rcases hcase with ⟨_, _, _, _, hS, _, htask, _⟩ | ⟨y2, x2', _, _, _, _, _, htask, _⟩ |
      ⟨sl, wk, y2, x2', _, _, -, _, _, _, htask, _⟩ |
      ⟨nw3, y3, x3, ρ3, _, _, _, _, _, _, _, htask, _⟩
    · rw [htask]; simp only [Task.parties]; exact hS.symm.trans hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
    · rw [htask]; simp only [Task.parties]; exact hSeq
  have hlen : task.partyList.length = tk.parties.length := by
    rw [← List.length_map (f := G.point)]; simp only [Task.partyList]; rw [hold]; exact congrArg List.length hseats
  have hold_mem : ∀ i, i ∈ task.partyList ↔ i ∈ task.parties := fun i => by simp [Task.partyList]
  have hnew_mem : ∀ i, i ∈ task.receiverList ↔ i ∈ task.receivers := fun i => by simp [Task.receiverList]
  cases new
  · refine ⟨fun _ => ?_, fun e => by cases e⟩
    simp only [placeIn, Bool.false_eq_true, if_false] at hpl'
    obtain ⟨hplen, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hpl'
    rw [List.getElem?_append_left (by rw [hlen]; exact hplen)] at hpl
    exact (hold_mem j).1 (List.mem_of_getElem? hpl)
  · refine ⟨fun e => absurd e (by decide), fun _ => ?_⟩
    simp only [placeIn, if_true, Option.some.injEq] at hpl'
    have hb : 1 ≤ seat := by
      have hk3 : x.kind = 3 := by
        by_contra hne
        simp [hx, St.partyFor, hne] at hj
      have hk3' : tk.kind.val = 3 := by have e0 := hk3; rw [hxe] at e0; simpa using e0
      have hn' := hn'.resolve_right fun u => by cases u.1
      simp only [PartyQ.needOf, hk3', Option.map_eq_some_iff] at hn'
      obtain ⟨jq, -, rfl⟩ := hn'
      simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf'
      obtain ⟨s', hs', -, rfl, -⟩ := hsf'
      exact (partyOf_bounds hs').1
    rw [← hpl', ← hlen, show task.partyList.length + seat - 1 = task.partyList.length + (seat - 1) by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hpl
    have hjn : j ∈ task.receivers := (hnew_mem j).1 (List.mem_of_getElem? hpl)
    exact ⟨hjn, hdisj j hjn⟩

theorem admit_keys (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j) :
    ∀ parts task keys, testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → KeysReached k t.wires task j := by
  intro parts task keys hT i hi
  suffices hs : k.K.key (committeeKey t.wires i) by simpa using hs
  obtain ⟨happ, hrest, hok, -, -⟩ :=
    admit_core k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box hbox hpass hk htk hadm hx hj hT
  have hside := admit_side k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box hbox hpass hk htk hadm hx hj
    parts task keys hT
  have hmem : i ∈ Linking.Keep.targets ({ party := j, task := task, parts := [], runBelow := .inl 0, first := 0, keys := 0 } : Link G) := hi
  rw [Linking.Pure.mem_targets hok] at hmem
  obtain ⟨-, hm⟩ := hmem
  have hX : ∀ b, (Tables.of k r d).valid b = decide (k.K.key b) := fun _ => rfl
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  obtain ⟨tA, x2, ρ0, rb, htk2, hx2, hρ0, -, -, -, -, -, -, -, -, hk3n, -⟩ := hrest
  rw [htk] at htk2; obtain rfl := Option.some_inj.1 htk2
  rw [hx] at hx2; obtain rfl := Option.some_inj.1 hx2
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  rw [taskIn_decode htk] at hdec
  simp only [Asked.parts, Option.some.injEq, List.cons.injEq, List.cons_append] at hdec
  obtain ⟨-, hkd, -, hros', -, -, hmore⟩ := hdec
  rw [ht.wire.committees] at hρ
  obtain ⟨e0, hfe0, he01⟩ := Option.map_eq_some_iff.1 hρ
  have he0m : e0 ∈ t.st.committees := List.mem_of_find?_eq_some hfe0
  subst he01
  have hρx : (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (e0.1, e0.2.1) := by
    simp only [St.committeeBy, St.put, hxe]
    rw [show (t.st.committees.find? fun x => decide (x.2.2 = tk.committee)) = some e0 by rw [hros']; exact hfe0]; rfl
  rw [hρx] at hρ0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_inj.1 hρ0)
  obtain ⟨hpt, -, -, -, -⟩ := (ht.procs h).2 q p hq hp
  have htq := ht.takes h q hq
  rcases hcase with ⟨hk1, -, -, -, hS, -, htask, -⟩ | ⟨y2, x2', hk2, -, -, -, -, htask, -⟩ |
    ⟨sl, wk, y2, x2', hk2, -, -, -, -, -, htask, -⟩ |
    ⟨nw3, y3, x3, ρ3, hk3, hm3, -, hρ3, -, -, -, htask, -⟩
  ·
    subst htask
    obtain ⟨-, hio⟩ := hm
    have hkv : x.kind = 1 := by rw [hxe]; show tk.kind.val = 1; rw [hkd.1]; exact hk1
    cases new
    · simp only [hx, Option.bind_some, St.partyFor, hkv, Bool.false_eq_true, not_false_eq_true, and_true, if_true] at hj
      rw [hρx] at hj
      simp only [Option.bind_some] at hj
      split_ifs at hj with hd
      have htk1 : committeeTakes (Tables.of k r d) e0.2.1 := by rw [hd, ← hpt.mem.committee]; exact htq.1
      exact committeeKey_passes k N fin out last pq ht hG hX he0m htk1 (by simpa [Task.parties, Setup.members] using hio)
    · simp [hx, St.partyFor, hkv] at hj
  · subst htask; simp at hm
  · subst htask; simp at hm
  ·
    subst htask
    have hkv : x.kind = 3 := by rw [hxe]; show tk.kind.val = 3; rw [hkd.1]; exact hk3
    have hk3' : tk.kind = 3 := Fin.ext (by rw [hkd.1]; exact hk3)
    obtain ⟨nw, hnw⟩ : ∃ nw, tk.new = some nw := by
      rcases fits.kind with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, -, h3, -⟩ | ⟨h4, -⟩
      rotate_left 3; · rw [hk3'] at h4; cases h4
      · rw [hk3'] at h1; cases h1
      · rw [hk3'] at h2; cases h2
      · exact Option.isSome_iff_exists.1 h3
    have hxn : x.new = nw := by rw [hxe, hnw, hk3']; rfl
    have hn3 : nw3 = nw := by
      rw [hnw] at hmore; simp only [List.nil_append, Option.toList_some, List.singleton_append] at hmore
      rw [hm3] at hmore; exact (List.cons.inj hmore).1.symm
    rw [ht.wire.committees, hn3] at hρ3
    obtain ⟨e', hfe', he'1⟩ := Option.map_eq_some_iff.1 hρ3
    have he'm : e' ∈ t.st.committees := List.mem_of_find?_eq_some hfe'
    subst he'1
    have hρn : t.st.committeeBy x.new = some (e'.1, e'.2.1) := by
      simp only [St.committeeBy, hxn]; rw [hfe']; rfl
    have hjoinE : new = true → ∃ e, p.joining.lookup (x.keyShare, x.new) = some e ∧ e.2.1 = x.committee :=
      fun hn => (hk3n hk3' hn).1
    obtain ⟨hTn, hTo⟩ := admit_takes k N fin out last pq r d n hist w t ht h q p hq hp new dd htk hx happ hkv hjoinE
    have hnewkey : i ∈ G.members e'.1 → k.K.key (committeeKey t.wires i) := fun hin =>
      committeeKey_passes k N fin out last pq ht hG hX he'm (hTn _ _ hρn) (by simpa [Setup.members] using hin)
    rcases hm with ⟨-, hin⟩ | ⟨hjn, hio⟩
    · exact hnewkey (by simpa [Task.receivers] using hin)
    · rcases Finset.mem_union.1 hio with hio | hin
      · cases new
        · exfalso
          have hjo := hside.1 rfl
          obtain ⟨hsub, -, -, hne, -, -⟩ := hok
          have h1 : G.committee j = e'.1 := by simpa [Task.receivers, Setup.members] using hjn
          have h2 : G.committee j = x3.2.2.1.committee := by
            have := hsub hjo; exact (Finset.mem_filter.1 this).2
          exact hne (h1.symm.trans h2)
        · have htk0 := hTo rfl _ _ (hρx ▸ rfl : t.st.committeeBy x.committee = some (e0.1, e0.2.1))
          refine committeeKey_passes k N fin out last pq ht hG hX he0m htk0 ?_
          have := Finset.mem_filter.1 hio
          simpa [Setup.members] using this.1
      · exact hnewkey (by simpa [Task.receivers] using hin)

theorem admit_spend (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd))
    {tk : Asked} {place : ℕ} {need : NeedQ} (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd (Tables.of k r d)) (Tables.of k r d) { q.party with host := q.party.host.enter box } dd tk new =
      some (place, need, true))
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    {qs : List Bytes} (hqs : decodeParts dd = some qs) (hhj : k.host j = h) :
    (spendArgs new qs = none ∧ g = none) ∨ ∃ a, spendArgs new qs = some a ∧
      g = t.held.grants.find? (fun g0 => g0.host = h ∧ g0.joins = a.1 ∧ g0.r.name = a.2.1 ∧ g0.new = a.2.2) := by
  obtain ⟨hros, hnew⟩ := admit_committees k N fin out last pq r d n hist w t ht h p new dd hpass htk
  obtain ⟨x', j', hx', hj', happ, hpl⟩ := t1_admit_forward k N fin out last pq r d n hist w t ht h q p hq hp new dd box hbox htk hadm
    (fun _ nw hnw => hnew nw hnw)
  rw [hx] at hx'; obtain rfl := Option.some_inj.1 hx'
  rw [hj] at hj'; obtain rfl := Option.some_inj.1 hj'
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  have hrest := admit_rest (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new htk hadm hros hnew hx hj hpl
  obtain ⟨tA, x2, ρ0, rb, htk2, hx2, hρ0, -, -, -, -, -, -, -, hk3o, -⟩ := hrest
  rw [htk] at htk2; obtain rfl := Option.some_inj.1 htk2
  rw [hx] at hx2; obtain rfl := Option.some_inj.1 hx2
  have fits := (taskIn_eq_some.1 htk).1
  have hxe : x = ⟨tk.kind.val, tk.committee, tk.keyShare.getD [], if tk.kind.val = 3 then tk.new.getD [] else []⟩ := by
    have := readTask_of_taskIn htk; rw [hx] at this; exact Option.some_inj.1 this
  rw [taskIn_decode htk] at hqs
  obtain rfl := Option.some_inj.1 hqs
  obtain ⟨v, kind, K, roster, sts, nm, more, hdec, hN'⟩ := hN
  rw [taskIn_decode htk] at hdec
  simp only [Asked.parts, Option.some.injEq, List.cons.injEq, List.cons_append] at hdec
  obtain ⟨-, hkd, -, hro, -, hnm, hmore⟩ := hdec
  obtain ⟨hg, -⟩ := hN'
  have hρt : t.st.committeeBy tk.committee = some (ρ0, rb) := by rw [← hρ0, hxe]; rfl
  rcases fits.kind with ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩ | ⟨hk, hr0, hn0, hk0⟩
  rotate_left 3
  ·
    left
    have hkv : x.kind = 4 := by rw [hxe, hk]; rfl
    cases new
    · refine ⟨by simp [spendArgs, Asked.parts, hk], ?_⟩
      rw [hg, ← hkd.1, hk]; simp
    · simp [hx, St.partyFor, hkv] at hj
  ·
    have hkv : x.kind = 1 := by rw [hxe, hk]; rfl
    cases new
    · right
      refine ⟨(true, [], tk.committee), by simp [spendArgs, Asked.parts, hk, hr0], ?_⟩
      rw [hg, ← hkd.1, hk]
      simp only [show ((1 : Fin 256) = 2 ∨ (1 : Fin 256) = 4) = False from by decide, if_false, show ((1 : Fin 256) = 3) = False from by decide]
      simp only [hx, Option.bind_some, St.partyFor, hkv, Bool.false_eq_true, not_false_eq_true, and_true, if_true] at hj
      rw [show (t.st.put h { p with calls := p.calls + 1 }).committeeBy x.committee = some (ρ0, rb) from hρ0] at hj
      simp only [Option.bind_some] at hj
      split_ifs at hj
      obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.1 hj
      have hjr : (G.committee j, tk.committee) ∈ t.held.committees := by
        rw [(partyAt_point hm).1]; exact committeeBy_held_t1 k N fin out last pq ht hρt
      have hnm' : nm = [] := by rw [← hnm, hr0]; rfl
      rw [hro] at hjr
      congr 1; funext g0
      simp [hhj, hjr, hnm', hro]
    · simp [hx, St.partyFor, hkv] at hj
  ·
    left
    have hkv : x.kind = 2 := by rw [hxe, hk]; rfl
    cases new
    · refine ⟨by simp [spendArgs, Asked.parts, hk], ?_⟩
      rw [hg, ← hkd.1, hk]; simp
    · simp [hx, St.partyFor, hkv] at hj
  ·
    have hkv : x.kind = 3 := by rw [hxe, hk]; rfl
    obtain ⟨nm0, hnm0⟩ := Option.isSome_iff_exists.1 hr0
    obtain ⟨nw, hnw⟩ := Option.isSome_iff_exists.1 hn0
    obtain ⟨ky, hky⟩ := Option.isSome_iff_exists.1 hk0
    have hxr : x.keyShare = nm0 := by rw [hxe, hnm0]; rfl
    have hxn : x.new = nw := by rw [hxe, hnw, hk]; rfl
    have hnmq : nm = nm0 := by rw [← hnm, hnm0]; rfl
    have hpn := fits.pack_none (by rw [hk]; decide)
    have hmq : more = [nw, ky] := by rw [← hmore, hnw, hky, hpn]; rfl
    cases new
    ·
      right
      refine ⟨(false, nm0, nw), by simp [spendArgs, Asked.parts, hk, hnm0, hnw, hky], ?_⟩
      obtain ⟨e, ρ', d', hfe, hρ', hin⟩ := hk3o hk rfl
      have he := List.mem_of_find?_eq_some hfe
      have hpe := List.find?_some hfe
      simp only [decide_eq_true_eq] at hpe
      simp only [hx, Option.bind_some, St.partyFor, hkv] at hj
      rw [show ((t.st.put h { p with calls := p.calls + 1 }).stored.find? fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e from hfe] at hj
      obtain rfl := Option.some_inj.1 hj
      simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq] at hin
      have hjoins : ¬ ((G.committee e.party, nw) ∈ t.held.committees) := by
        intro hmem
        obtain ⟨rep0, -, -, -, -, -, hrom⟩ := ht.ledger.storedRep e he
        rw [ht.committees.duty] at hmem hrom
        obtain ⟨y, hy, hy'⟩ := List.mem_map.1 hmem
        obtain ⟨z, hz, hz'⟩ := List.mem_map.1 hrom
        simp only [Prod.mk.injEq] at hy' hz'
        have hw := ht.ledger.committeesOnce (y.1, y.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨y, hy, rfl⟩)
          (z.1, z.2.1) (by rw [← ht.committees.world]; exact List.mem_map.2 ⟨z, hz, rfl⟩) (Or.inl (hy'.1.trans hz'.1.symm))
        simp only [Prod.mk.injEq] at hw
        have hyz : y.2.2 = z.2.2 := by rw [ht.committees.hashes y hy, ht.committees.hashes z hz, hw.2]
        have hsame : nw = tk.committee := by rw [← hy'.2, hyz, hz'.2, hpe.1, hxe]
        rw [hxn, hsame] at hρ'
        have : t.st.committeeBy tk.committee = some (ρ', d') := hρ'
        rw [hρt] at this
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some_inj.1 this)
        exact lt_irrefl _ hin.1
      rw [hg, ← hkd.1, hk, hmq, hnmq]
      simp only [show ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) = False from by decide, if_false, show ((3 : Fin 256) = 3) = True from by decide,
        if_true, List.headD_cons]
      congr 1; funext g0
      simp [hhj, hjoins]
    ·
      right
      refine ⟨(true, nm0, nw), by simp [spendArgs, hnm0, hnw, Asked.parts, hk, hky], ?_⟩
      simp only [hx, Option.bind_some, St.partyFor, hkv] at hj
      obtain ⟨⟨ρ', d'⟩, hr', hj2⟩ := Option.bind_eq_some_iff.1 hj
      obtain ⟨m, -, hj3⟩ := Option.bind_eq_some_iff.1 hj2
      have hjr : (G.committee j, nw) ∈ t.held.committees := by
        rw [(partyAt_point hj3).1, ← hxn]; exact committeeBy_held_t1 k N fin out last pq ht hr'
      rw [hg, ← hkd.1, hk, hmq, hnmq]
      simp only [show ((3 : Fin 256) = 2 ∨ (3 : Fin 256) = 4) = False from by decide, if_false, show ((3 : Fin 256) = 3) = True from by decide,
        if_true, List.headD_cons]
      congr 1; funext g0
      simp [hhj, hjr]

theorem forward_keys (hpq : pq.Sound) (hG : G.Ok) (hw : System.Platform.numBits = 64) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G)
    (q : SignerQ B W) (p : Proc G) (hq : w.proc h = some q) (hp : t.st.procs h = some p)
    (new : Bool) (dd : Bytes) (box : Box) (hbox : box.disk = w.disk h)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h { p with calls := p.calls + 1 }).partyFor h { p with calls := p.calls + 1 } new) = some j)
    (happ : ({ p with calls := p.calls + 1 } : Proc G).Approves new x)
    (hfree : (t.st.put h { p with calls := p.calls + 1 }).Free h box.fault new x)
    (hcar : (t.st.put h { p with calls := p.calls + 1 }).Capped dd x)
    (hhost : new = true → k.host j = h)
    {g : Option (Grant G)} {rr : Report} (hN : StartNeeds k (Tables.of k r d) t.held j dd g rr)
    {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) : KeysReached k t.wires task j := by
  have hrest : T1Rest (pq.rd (Tables.of k r d)) (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h
      { p with calls := p.calls + 1 } new dd j := by
    rcases readTask_kind hx with hk1 | hk2 | hk3 | hk4
    · exact t1_kind1 k N fin out last pq r hG d n hist w t ht h p new dd hx hj hT hok hjin hk1
    · exact t1_kind2 k N fin out last pq r hpq hG hw d n hist w t ht h p new dd hx hj hcar.1 hT hok hjin hk2
    · exact t1_kind3 k N fin out last pq r hpq hG d n hist w t ht h q p hq hp new dd hx hj happ hhost hN hT hok hjin hk3
    · exact t1_kind4 k N fin out last pq r hpq hG hw d n hist w t ht h p new dd hx hj hcar.2.1 hT hok hjin hk4
  obtain ⟨hpt, -, -, -, hfiles⟩ := (ht.procs h).2 q p hq hp
  have hmt : PartyTie (Tables.of k r d) (t.st.put h { p with calls := p.calls + 1 }) h { p with calls := p.calls + 1 }
      { q.party with host := q.party.host.enter box } :=
    partyTie_moved_t1 hpt.mem _ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl (hbox.trans hfiles.symm) hpt.mem.keygens ⟨rfl, rfl, rfl⟩
  obtain ⟨tk, place, need, htk, hadm⟩ := forwards_admit (pq.rd (Tables.of k r d)) (Tables.of k r d) hmt dd new hx hj happ hrest
    (free_more hG ht h q _ box hbox hx hj hfree)
  exact admit_keys k N fin out last pq r hG d n hist w t ht h q p hq hp new dd box hbox hpass hk htk hadm hx hj parts task keys hT

end Refine.MoulinMajorityFull
