import Refine.MoulinMajorityFull.Proof.KeyShareBytes
import Refine.MoulinMajorityFull.Proof.PartyAdmit
import Refine.MoulinMajorityFull.Proof.RelayRuns
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {D B : Type}

theorem readTask_of_taskIn {d : Bytes} {t : Asked} (h : taskIn d = some t) :
    readTask d = some ⟨t.kind.val, t.committee, t.keyShare.getD [], if t.kind.val = 3 then t.new.getD [] else []⟩ := by
  have fits := (taskIn_eq_some.1 h).1
  rw [readTask, taskIn_decode h]
  obtain ⟨k, K, r, s, x, y, z, pk⟩ := t
  rcases fits.kind with ⟨e, rfl, rfl, rfl⟩ | ⟨e, hx, rfl, hz⟩ | ⟨e, hx, hy, hz⟩ | ⟨e, hx, rfl, hz⟩
  · subst e; simp [Asked.parts]
  · subst e
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hx; obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 hz
    simp [Asked.parts]
  · subst e
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hx; obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 hy
    obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 hz
    simp [Asked.parts]
  · subst e
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 hx
    simp [Asked.parts]
theorem packedTask_iff {d : Bytes} {t : Asked} (h : taskIn d = some t) : packedTask d = true ↔ t.kind = 4 := by
  rw [packedTask, taskIn_decode h]; simp [Asked.parts]
theorem admitPacked_iff {rd : AdmitReads} {X : Tables} {q : PartyQ D B ApprovalsQ} {t : Asked} {new : Bool} {place : ℕ} {need : NeedQ} :
    q.admitPacked rd X t new = some (place, need, true) ↔ new = false ∧ ∃ nm r b, t.keyShare = some nm ∧
      q.keyShareOf X t.committee nm = some (r, b) ∧ need = .batch r b ∧ t.parties.findIdx? (· = r.party) = some place ∧
      framedPacked t r.committee = true ∧ t.key = some (X.keyHash r.rho r.t) ∧ rd.carried t r.committee = true ∧
      committeeThreshold r.committee ≤ t.parties.length ∧ t.committee = X.hashed "cohort" [r.committee] := by
  unfold PartyQ.admitPacked
  cases new
  · cases hr : t.keyShare with
    | none => simp
    | some nm =>
      cases hq : q.keyShareOf X t.committee nm with
      | none => simp [hq]
      | some x =>
        obtain ⟨r, b⟩ := x
        simp only [Bool.false_eq_true, if_false, Option.bind_some, hq, Option.map_some, PartyQ.partyFits, placeIn, true_and,
          Option.bind_eq_some_iff]
        constructor
        · rintro ⟨i, hi, u⟩
          split_ifs at u with f
          simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at u
          obtain ⟨rfl, rfl, ⟨⟨a, b'⟩, c⟩, e⟩ := u
          exact ⟨nm, r, b, rfl, hq, rfl, hi, f, a, b', c, e⟩
        · rintro ⟨_, _, _, ⟨⟩, u, rfl, hi, f, a, b', c, e⟩
          rw [hq] at u; cases u
          exact ⟨_, hi, by rw [if_pos f, decide_eq_true a, b', decide_eq_true c, decide_eq_true e]; rfl⟩
  · simp
theorem partyOf_bounds {d key : Bytes} {s : ℕ} (h : partyOf d key = some s) : 1 ≤ s ∧ s ≤ committeeSize d := by
  simp only [partyOf, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have := List.mem_range.1 (List.mem_of_find?_eq_some hp)
  omega
theorem partyAt_point {ρ n : ℕ} {j : Party G} (h : partyAt (G := G) ρ n = some j) : G.committee j = ρ ∧ G.point j = n := by
  simpa using List.find?_some h

structure PartyTie (X : Tables) (s : St G) (h : Party G) (p : Proc G) (q : PartyQ D B ApprovalsQ) : Prop where
  committee : q.committee = p.committee
  dead : p.dead = !q.host.sound
  own : q.host.ek X = s.pk h
  keygens : q.keyGens = p.keygens
  resharing : ∀ nm y, nm.length = 64 → y.length = 64 →
    (q.approvals.old (digOf nm, digOf y)).elim 0 (·.2) = (p.resharing.lookup (nm, y)).getD 0 ∧
      ∀ d n, q.approvals.old (digOf nm, digOf y) = some (d, n) → ∀ ρ d', s.committeeBy y = some (ρ, d') → d' = d
  joining : ∀ nm y, nm.length = 64 → y.length = 64 →
    (q.approvals.new (digOf nm, digOf y)).elim 0 (·.2) = (p.joining.lookup (nm, y)).elim 0 (·.1) ∧
      ∀ jq n, q.approvals.new (digOf nm, digOf y) = some (jq, n) → (∀ ρ d', s.committeeBy y = some (ρ, d') → d' = jq.new) ∧
        ∃ e, p.joining.lookup (nm, y) = some e ∧ e.2.1 = X.hashed "cohort" [jq.old] ∧
          (∀ ρ d', s.committeeBy e.2.1 = some (ρ, d') → d' = jq.old) ∧ keyOf jq.key = some (e.2.2.rho, e.2.2.t)
  keyShares : ∀ y nm, y.length = 64 → nm.length = 64 → ((q.keyShareOf X y nm).map Prod.fst).map (fun r => (r.party, r.rho, r.t)) =
    ((s.stored.find? fun e => e.committee = y ∧ e.called = nm ∧ e.host = h).map fun e => (G.point e.party, e.rho, e.t))
  committees : ∀ y nm r b, y.length = 64 → q.keyShareOf X y nm = some (r, b) → ∃ ρ, s.committeeBy y = some (ρ, r.committee)
  home : ∃ ρ, s.committeeBy (X.hashed "cohort" [q.committee]) = some (ρ, q.committee)
  laid : ∀ y ρ d, s.committeeBy y = some (ρ, d) → ∀ n, 1 ≤ n → n ≤ committeeSize d → ∃ j, partyAt (G := G) ρ n = some j

def T1Rest (rd : AdmitReads) (X : Tables) (s : St G) (h : Party G) (p : Proc G) (new : Bool) (d : Bytes) (j : Party G) :
    Prop :=
  ∃ t x ρ r, taskIn d = some t ∧ readTask d = some x ∧ s.committeeBy x.committee = some (ρ, r) ∧
    committeeHolds r t.parties ∧ 2 * ((committeeThreshold r - 1) / 2) < t.parties.length ∧ committeeThreshold r ≤ t.parties.length ∧
    t.committee = X.hashed "cohort" [r] ∧ (new = false → G.point j ∈ t.parties) ∧
    (t.kind = 1 → t.parties.length = committeeSize r ∧ t.attempts = 0) ∧
    (t.kind = 2 → batchAttempts t.attempts.val ∧ rd.carried t r ∧ ∃ e,
      s.stored.find? (fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e ∧
        t.key = some (X.keyHash e.rho e.t)) ∧
    (t.kind = 3 → new = false → ∃ e ρ' d',
      s.stored.find? (fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e ∧
        s.committeeBy x.new = some (ρ', d') ∧ inOrder X t r d' (e.rho, e.t)) ∧
    (t.kind = 3 → new = true → (∃ e, p.joining.lookup (x.keyShare, x.new) = some e ∧ e.2.1 = x.committee) ∧
      ∃ ρ' d', s.committeeBy x.new = some (ρ', d') ∧ inOrder X t r d' (p.keyFor new x)) ∧
    (t.kind = 4 → framedPacked t r = true ∧ rd.carried t r ∧ ∃ e,
      s.stored.find? (fun e => e.committee = x.committee ∧ e.called = x.keyShare ∧ e.host = h) = some e ∧
        t.key = some (X.keyHash e.rho e.t))

theorem findIdx_getD {l : List ℕ} {a i : ℕ} (h : l.findIdx? (· = a) = some i) : l.getD i 0 = a := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    rw [List.findIdx?_cons] at h
    by_cases e : b = a
    · simp [e] at h; subst h; simp [e]
    · simp [e] at h; obtain ⟨k, hk, rfl⟩ := h; simpa using ih hk

theorem admit_forwards (rd : AdmitReads) (X : Tables) {s : St G} {h : Party G} {p : Proc G} {q : PartyQ D B ApprovalsQ}
    (hT : PartyTie X s h p q) (d : Bytes) (new : Bool) {t : Asked} {place : ℕ} {need : NeedQ}
    (ht : taskIn d = some t)
    (ha : (if packedTask d = true then q.admitPacked rd X t new else q.admit rd X t new) = some (place, need, true))
    (hnew : new = true → ∀ nw, t.new = some nw → ∃ ρ d', s.committeeBy nw = some (ρ, d')) :
    ∃ x j, readTask d = some x ∧ (readTask d).bind (s.partyFor h p new) = some j ∧ p.Approves new x ∧
      (new = false → t.parties.getD place 0 = G.point j) := by
  have fits := (taskIn_eq_some.1 ht).1
  have hx := readTask_of_taskIn ht
  by_cases h4 : t.kind = 4
  · rw [if_pos ((packedTask_iff ht).2 h4)] at ha
    obtain ⟨rfl, nm, r, b, hnm, hrec, -, hpl, -⟩ := admitPacked_iff.1 ha
    have hkv : t.kind.val = 4 := by rw [h4]; rfl
    have hm := hT.keyShares t.committee nm fits.committee (fits.long nm (by simp [hnm]))
    rw [hrec] at hm
    simp only [Option.map_some] at hm
    obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
    simp only [Prod.mk.injEq] at hee
    refine ⟨_, e.party, hx, ?_, ?_, fun _ => ?_⟩
    · rw [hx]; simp [St.partyFor, hkv, hnm]; exact ⟨e, by simpa using he, rfl⟩
    · simp [Proc.Approves, hkv]
    · rw [findIdx_getD hpl, hee.1]
  rw [if_neg fun e => h4 ((packedTask_iff ht).1 e)] at ha
  simp only [PartyQ.admit, Option.bind_eq_some_iff] at ha
  obtain ⟨need', hn, ⟨roster, seat, fits'⟩, hsf, place', hpl, hif⟩ := ha
  split_ifs at hif with hfr
  simp only [Option.some.injEq, Prod.mk.injEq] at hif
  obtain ⟨rfl, rfl, hp⟩ := hif
  simp only [PartyQ.passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hfits, hcar⟩, hTl⟩, hhash⟩, happ⟩ := hp
  rcases fits.kind with ⟨hk, hr, hnw, hkey⟩ | ⟨hk, hr, hnw, hkey⟩ | ⟨hk, hr, hnw, hkey⟩ | ⟨hk, -⟩
  rotate_left 3
  · exact absurd hk h4
  · have hkv : t.kind.val = 1 := by rw [hk]; rfl
    cases new
    · simp only [PartyQ.needOf, hkv, Option.some.injEq] at hn
      subst hn
      simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf
      obtain ⟨seat', hseat, rfl, rfl, -⟩ := hsf
      obtain ⟨ρ, hρ⟩ := hT.home
      have hb := partyOf_bounds hseat
      obtain ⟨j, hj⟩ := hT.laid _ ρ _ hρ seat' hb.1 hb.2
      refine ⟨_, j, hx, ?_, ?_, fun _ => ?_⟩
      · rw [hx]
        simp only [Option.bind_some, St.partyFor, hkv, Bool.false_eq_true, not_false_eq_true, and_true, if_true]
        rw [hhash, hρ]
        simp only [Option.bind_some, ← hT.committee, if_true, ← hT.own]
        rw [show partyOf q.committee (q.host.ek X) = some seat' from hseat]
        simpa using hj
      · simp only [Proc.Approves, hkv, if_true, ← hT.keygens]
        simpa [hk] using happ
      · rw [findIdx_getD (by simpa [placeIn] using hpl), (partyAt_point hj).2]
    · simp [PartyQ.needOf, hkv] at hn
  · have hkv : t.kind.val = 2 := by rw [hk]; rfl
    cases new
    · simp only [PartyQ.needOf, hkv, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hn
      obtain ⟨⟨r, b⟩, ⟨nm, hnm, hrec⟩, rfl⟩ := hn
      simp only [PartyQ.partyFits, Option.some.injEq, Prod.mk.injEq] at hsf
      obtain ⟨rfl, rfl, -⟩ := hsf
      have hm := hT.keyShares t.committee nm fits.committee (fits.long nm (by simp [hnm]))
      rw [hrec] at hm
      simp only [Option.map_some] at hm
      obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
      simp only [Prod.mk.injEq] at hee
      refine ⟨_, e.party, hx, ?_, ?_, fun _ => ?_⟩
      · rw [hx]; simp [St.partyFor, hkv, hnm]; exact ⟨e, by simpa using he, rfl⟩
      · simp [Proc.Approves, hkv]
      · rw [findIdx_getD (by simpa [placeIn] using hpl), hee.1]
    · simp [PartyQ.needOf, hkv] at hn
  · have hkv : t.kind.val = 3 := by rw [hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr
    obtain ⟨nw, hnw'⟩ := Option.isSome_iff_exists.1 hnw
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw'])
    have hpair : ApprovalsQ.pairOf t = some (digOf nm, digOf nw) := by simp [ApprovalsQ.pairOf, hnm, hnw']
    cases new
    · simp only [PartyQ.needOf, hkv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hn
      obtain ⟨⟨r, b⟩, ⟨nm', hnm', hrec⟩, nr, hnr, rfl⟩ := hn
      rw [hnm, Option.some.injEq] at hnm'
      subst hnm'
      simp only [PartyQ.partyFits, Option.some.injEq, Prod.mk.injEq] at hsf
      obtain ⟨rfl, rfl, -⟩ := hsf
      have hm := hT.keyShares t.committee nm fits.committee lnm
      rw [hrec] at hm
      simp only [Option.map_some] at hm
      obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.1 hm.symm
      simp only [Prod.mk.injEq] at hee
      refine ⟨_, e.party, hx, ?_, ?_, fun _ => ?_⟩
      · rw [hx]; simp [St.partyFor, hkv, hnm]; exact ⟨e, by simpa using he, rfl⟩
      · simp only [Proc.Approves, hkv, hnm, hnw', Option.getD_some, if_true]
        rw [← (hT.resharing nm nw lnm lnw).1]
        simpa [hk, ApprovalsQ.runs, hpair] using happ
      · rw [findIdx_getD (by simpa [placeIn] using hpl), hee.1]
    · simp only [PartyQ.needOf, hkv, Option.map_eq_some_iff] at hn
      obtain ⟨jq, hjq, rfl⟩ := hn
      simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq] at hsf
      obtain ⟨seat', hseat, rfl, rfl, -⟩ := hsf
      simp only [ApprovalsQ.joined, hpair, Option.bind_some, Option.map_eq_some_iff] at hjq
      obtain ⟨⟨jq', n⟩, hjn, rfl⟩ := hjq
      obtain ⟨ρ', d', hρ0⟩ := hnew rfl nw hnw'
      have hρ' : s.committeeBy nw = some (ρ', jq'.new) := by
        rw [hρ0, (hT.joining nm nw lnm lnw).2 jq' n hjn |>.1 ρ' d' hρ0]
      have hseat' : partyOf jq'.new (s.pk h) = some seat' := by rw [← hT.own]; exact hseat
      have hb := partyOf_bounds hseat'
      obtain ⟨j, hj⟩ := hT.laid _ ρ' _ hρ' seat' hb.1 hb.2
      refine ⟨_, j, hx, ?_, ?_, fun e => by cases e⟩
      · rw [hx]; simp [St.partyFor, hkv, hnm, hnw', hρ', hseat', hj]
      · simp only [Proc.Approves, hkv, hnm, hnw', Option.getD_some, if_true]
        rw [← (hT.joining nm nw lnm lnw).1]
        simpa [hk, ApprovalsQ.runs, hpair] using happ

end Refine.MoulinMajorityFull
