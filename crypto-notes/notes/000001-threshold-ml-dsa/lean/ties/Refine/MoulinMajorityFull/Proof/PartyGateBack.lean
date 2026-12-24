import Refine.MoulinMajorityFull.Proof.PartyGate
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} {D B : Type}

theorem findIdx_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : ∃ i, l.findIdx? (· = a) = some i := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.findIdx?_cons]
    by_cases e : b = a
    · simp [e]
    · have : a ∈ l := by simp at h; rcases h with h | h; exact absurd h.symm e; exact h
      obtain ⟨i, hi⟩ := ih this
      simp [e, hi]

def AdmitMore (X : Tables) (s : St G) (h : Party G) (q : PartyQ D B ApprovalsQ) (new : Bool) (x : TaskOf) : Prop :=
  (x.kind = 1 → q.host.lacks (digOf x.committee) = true) ∧
    (x.kind = 3 → new = true → ∀ ρ d', s.committeeBy x.new = some (ρ, d') →
      q.host.lacks (digOf (X.hashed "cohort" [d'])) = true) ∧
    (x.kind = 3 → new = false → ∀ ρ r, s.committeeBy x.committee = some (ρ, r) → (partyOf r (s.pk h)).isSome)
theorem keyShareOf_own {X : Tables} {q : PartyQ D B ApprovalsQ} {y nm : Bytes} {r : Saved} {b : Bytes}
    (hrec : q.keyShareOf X y nm = some (r, b)) (hs : (q.partyIn X r.committee).isSome) : q.partyIn X r.committee = some r.party := by
  unfold PartyQ.keyShareOf at hrec
  split at hrec
  · cases hrec
  split at hrec
  · cases hrec
  split at hrec
  · next s e =>
    split_ifs at hrec with c
    cases hrec
    rw [e, c]
  · next e => cases hrec; rw [e] at hs; cases hs
theorem admit_lacks {rd : AdmitReads} {X : Tables} {q : PartyQ D B ApprovalsQ} {d : Bytes} {new : Bool} {t : Asked} {place : ℕ}
    {need : NeedQ} (ht : taskIn d = some t)
    (ha : (if packedTask d = true then q.admitPacked rd X t new else q.admit rd X t new) = some (place, need, true)) :
    (t.kind.val = 1 → q.host.lacks (digOf t.committee) = true) ∧ (new = true → t.kind.val = 3 ∧ ∃ jq,
      q.approvals.joined t = some jq ∧ q.host.lacks (digOf (X.hashed "cohort" [jq.new])) = true) := by
  by_cases h4 : t.kind = 4
  · rw [if_pos ((packedTask_iff ht).2 h4)] at ha
    obtain ⟨rfl, -⟩ := admitPacked_iff.1 ha
    exact ⟨fun e => absurd e (by rw [h4]; decide), fun e => by cases e⟩
  rw [if_neg fun e => h4 ((packedTask_iff ht).1 e)] at ha
  simp only [PartyQ.admit, Option.bind_eq_some_iff] at ha
  obtain ⟨need', hn, ⟨roster, seat, fits'⟩, hsf, place', hpl, hif⟩ := ha
  split_ifs at hif with hfr
  simp only [Option.some.injEq, Prod.mk.injEq] at hif
  obtain ⟨rfl, rfl, hp⟩ := hif
  simp only [PartyQ.passes, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hfits, -⟩, -⟩, hhash⟩, -⟩ := hp
  subst hfits
  unfold PartyQ.needOf at hn
  split at hn
  · next hk =>
    cases hn
    simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at hsf
    obtain ⟨_, -, rfl, -, -, hl⟩ := hsf
    exact ⟨fun _ => hhash ▸ hl, fun e => by cases e⟩
  · next hk => exact ⟨fun e => by omega, fun e => by cases e⟩
  · next hk => exact ⟨fun e => by omega, fun e => by cases e⟩
  · next hk =>
    obtain ⟨jq, hjq, rfl⟩ := Option.map_eq_some_iff.1 hn
    simp only [PartyQ.partyFits, Option.map_eq_some_iff, Prod.mk.injEq, Bool.and_eq_true] at hsf
    obtain ⟨_, -, -, -, -, hl⟩ := hsf
    exact ⟨fun e => by omega, fun _ => ⟨hk, jq, hjq, hl⟩⟩
  · cases hn

theorem forwards_admit (rd : AdmitReads) (X : Tables) {s : St G} {h : Party G} {p : Proc G} {q : PartyQ D B ApprovalsQ}
    (hT : PartyTie X s h p q) (d : Bytes) (new : Bool) {x : TaskOf} {j : Party G} (hx : readTask d = some x)
    (hj : (readTask d).bind (s.partyFor h p new) = some j) (hp : p.Approves new x) (hr : T1Rest rd X s h p new d j)
    (hmore : AdmitMore X s h q new x) :
    ∃ t place need, taskIn d = some t ∧
      (if packedTask d = true then q.admitPacked rd X t new else q.admit rd X t new) = some (place, need, true) := by
  obtain ⟨t, x', ρ, r, ht, hx', hρ, hhold, hf, htl, hhash, hmem, h1, h2, h3o, h3n, h4'⟩ := hr
  have fits := (taskIn_eq_some.1 ht).1
  have hx0 := readTask_of_taskIn ht
  rw [hx'] at hx; cases hx
  rw [hx0] at hx'; cases hx'
  rw [hx0, Option.bind_some] at hj
  refine ⟨t, ?_⟩
  by_cases h4 : t.kind = 4
  · have hkv : t.kind.val = 4 := by rw [h4]; rfl
    obtain ⟨nm, hnm⟩ : ∃ nm, t.keyShare = some nm := by
      rcases fits.kind with ⟨hk, -⟩ | ⟨-, u, -⟩ | ⟨-, u, -⟩ | ⟨-, u, -⟩
      · rw [h4] at hk; cases hk
      all_goals exact Option.isSome_iff_exists.1 u
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    cases new
    swap; · simp [St.partyFor, hkv] at hj
    obtain ⟨hfr, hcar, e, he, hkey2⟩ := h4' h4
    have he' : (s.stored.find? fun e => decide (e.committee = t.committee ∧ e.called = nm ∧ e.host = h)) = some e := by
      simpa [hnm] using he
    obtain rfl : e.party = j := by
      simp only [St.partyFor, hkv, hnm, Option.getD_some, Bool.false_eq_true, not_false_eq_true, and_true,
        show ¬ ((4 : ℕ) = 1) by decide, or_true, if_true, if_false, he', Option.map_some, Option.some.injEq] at hj
      exact hj
    have hm := hT.keyShares t.committee nm fits.committee lnm
    rw [show (s.stored.find? fun e => e.committee = t.committee ∧ e.called = nm ∧ e.host = h) = some e from he'] at hm
    simp only [Option.map_map, Option.map_some, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at hm
    obtain ⟨⟨r', b'⟩, hrec, hs1, hs2, hs3⟩ := hm
    obtain ⟨ρ0, hρ0⟩ := hT.committees _ _ _ _ fits.committee hrec
    obtain rfl : r = r'.committee := by
      have := hρ.symm.trans hρ0; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact this.2
    obtain ⟨i, hi⟩ := findIdx_of_mem (hmem rfl)
    simp only at hs1 hs2 hs3
    exact ⟨i, .batch r' b', ht, (if_pos ((packedTask_iff ht).2 h4)).trans (admitPacked_iff.2
      ⟨rfl, nm, r', b', hnm, hrec, rfl, hs1 ▸ hi, hfr, by rw [hs2, hs3]; exact hkey2, hcar, htl, hhash⟩)⟩
  rw [if_neg fun e => h4 ((packedTask_iff ht).1 e)]
  rcases fits.kind with ⟨hk, hr0, hnw, hkey⟩ | ⟨hk, hr0, hnw, hkey⟩ | ⟨hk, hr0, hnw, hkey⟩ | ⟨hk, -⟩
  rotate_left 3
  · exact absurd hk h4
  · have hkv : t.kind.val = 1 := by rw [hk]; rfl
    cases new
    · simp only [St.partyFor, hkv, Bool.false_eq_true, not_false_eq_true, and_self, if_true] at hj
      rw [hρ, Option.bind_some] at hj
      split_ifs at hj with hd
      rw [Option.bind_some] at hj
      simp only [Option.bind_eq_some_iff] at hj
      obtain ⟨n, hn, hjn⟩ := hj
      have hpt := partyAt_point hjn
      have hq : r = q.committee := hd.trans hT.committee.symm
      subst hq
      have hseat : q.partyIn X q.committee = some n := by simp only [PartyQ.partyIn, hT.own]; exact hn
      obtain ⟨i, hi⟩ := findIdx_of_mem (hmem rfl)
      rw [hpt.2] at hi
      refine ⟨i, .key q.committee, ?_⟩
      have hap : 0 < q.keyGens := by simpa [Proc.Approves, hkv, hT.keygens] using hp
      have e1 := (h1 hk).1
      rw [e1] at hf htl
      have hl := hmore.1 hkv
      simp only [hhash] at hl
      simp [PartyQ.admit, PartyQ.needOf, PartyQ.partyFits, hseat, placeIn, hi, framed, hhold, hk, hf, PartyQ.passes,
        h1 hk, htl, hhash, hap, ht, hl]
    · simp [St.partyFor, hkv] at hj
  · have hkv : t.kind.val = 2 := by rw [hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr0
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    cases new
    · simp only [St.partyFor, hkv, hnm, Option.getD_some, Bool.false_eq_true, not_false_eq_true, and_true,
        show ¬ ((2 : ℕ) = 1) by decide, true_or, if_true, if_false, Option.map_eq_some_iff] at hj
      obtain ⟨e, he, rfl⟩ := hj
      have hm := hT.keyShares t.committee nm fits.committee lnm
      rw [show (s.stored.find? fun e => e.committee = t.committee ∧ e.called = nm ∧ e.host = h) = some e by simpa using he] at hm
      simp only [Option.map_map, Option.map_some, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at hm
      obtain ⟨⟨r', b'⟩, hrec, hs1, hs2, hs3⟩ := hm
      obtain ⟨ρ0, hρ0⟩ := hT.committees _ _ _ _ fits.committee hrec
      have hrr : r = r'.committee := by
        have := hρ.symm.trans hρ0; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact this.2
      subst hrr
      obtain ⟨hbt, hcar, e2, he2, hkey2⟩ := h2 hk
      have he2' : (s.stored.find? fun e => decide (e.committee = t.committee ∧ e.called = nm ∧ e.host = h)) = some e2 := by
        simpa [hnm] using he2
      have hee : e2 = e := by
        have := he2'.symm.trans (by simpa using he); simpa using this
      subst hee
      obtain ⟨i, hi⟩ := findIdx_of_mem (hmem rfl)
      simp only at hs1 hs2 hs3
      rw [← hs1] at hi
      refine ⟨i, .batch r' b', ?_⟩
      rw [hhash] at hrec
      simp [PartyQ.admit, PartyQ.needOf, hnm, hrec, PartyQ.partyFits, placeIn, hi, framed, hhold, hk, hbt, hf,
        PartyQ.passes, hkey2, hs2, hs3, hcar, htl, hhash, ht]
    · simp [St.partyFor, hkv] at hj
  · have hkv : t.kind.val = 3 := by rw [hk]; rfl
    obtain ⟨nm, hnm⟩ := Option.isSome_iff_exists.1 hr0
    obtain ⟨nw, hnw'⟩ := Option.isSome_iff_exists.1 hnw
    have lnm : nm.length = 64 := fits.long nm (by simp [hnm])
    have lnw : nw.length = 64 := fits.long nw (by simp [hnw'])
    have hpair : ApprovalsQ.pairOf t = some (digOf nm, digOf nw) := by simp [ApprovalsQ.pairOf, hnm, hnw']
    cases new
    · simp only [St.partyFor, hkv, hnm, Option.getD_some, Bool.false_eq_true, not_false_eq_true, and_true,
        show ¬ ((3 : ℕ) = 1) by decide, or_true, true_or, if_true, if_false, Option.map_eq_some_iff] at hj
      obtain ⟨e, he, rfl⟩ := hj
      have he' : (s.stored.find? fun e => decide (e.committee = t.committee ∧ e.called = nm ∧ e.host = h)) = some e := by
        simpa using he
      have hm := hT.keyShares t.committee nm fits.committee lnm
      rw [show (s.stored.find? fun e => e.committee = t.committee ∧ e.called = nm ∧ e.host = h) = some e from he'] at hm
      simp only [Option.map_map, Option.map_some, Option.map_eq_some_iff, Function.comp_def, Prod.mk.injEq] at hm
      obtain ⟨⟨r', b'⟩, hrec, hs1, hs2, hs3⟩ := hm
      simp only at hs1 hs2 hs3
      obtain ⟨ρ0, hρ0⟩ := hT.committees _ _ _ _ fits.committee hrec
      have hrr : r = r'.committee := by
        have := hρ.symm.trans hρ0; simp only [Option.some.injEq, Prod.mk.injEq] at this; exact this.2
      subst hrr
      obtain ⟨e3, ρ', d', he3, hρ', hin⟩ := h3o hk rfl
      have he3' : (s.stored.find? fun e => decide (e.committee = t.committee ∧ e.called = nm ∧ e.host = h)) = some e3 := by
        simpa [hnm] using he3
      have hee : e3 = e := by have := he3'.symm.trans he'; simpa using this
      subst hee
      have happ : 0 < (p.resharing.lookup (nm, nw)).getD 0 := by
        simpa [Proc.Approves, hkv, hnm, hnw'] using hp
      rw [← (hT.resharing nm nw lnm lnw).1] at happ
      obtain ⟨⟨nr, k⟩, hold⟩ : ∃ v, q.approvals.old (digOf nm, digOf nw) = some v := by
        cases hv : q.approvals.old (digOf nm, digOf nw) with
        | none => rw [hv] at happ; simp at happ
        | some v => exact ⟨v, rfl⟩
      have hd' : d' = nr :=
        (hT.resharing nm nw lnm lnw).2 nr k hold ρ' d' (show s.committeeBy nw = some (ρ', d') by simpa [hkv, hnw'] using hρ')
      subst hd'
      rw [hold] at happ
      simp only [Option.elim_some] at happ
      obtain ⟨i, hi⟩ := findIdx_of_mem (hmem rfl)
      rw [← hs1] at hi
      refine ⟨i, .reshare r' b' d', ?_⟩
      have hown : q.partyIn X r'.committee = some r'.party :=
        keyShareOf_own hrec (by simp only [PartyQ.partyIn, hT.own]; exact hmore.2.2 hkv rfl _ _ hρ)
      rw [hhash] at hrec
      have hh : q.approvals.resharedTo t = some d' := by simp [ApprovalsQ.resharedTo, hpair, hold]
      simp [PartyQ.admit, PartyQ.needOf, hnm, hrec, hh, PartyQ.partyFits, placeIn, hi, framed, hhold, hk, hf,
        PartyQ.passes, hin, htl, hhash, ht, ApprovalsQ.runs, hpair, hold, happ, hs2, hs3, hown]
    · simp only [St.partyFor, hkv, not_true_eq_false, and_false, if_false, and_self, if_true,
        hnw', Option.getD_some] at hj
      simp only [Option.bind_eq_some_iff] at hj
      obtain ⟨⟨ρ3, d3⟩, hρ3, n, hn, hjn⟩ := hj
      have happ : 0 < (p.joining.lookup (nm, nw)).elim 0 (·.1) := by
        simpa [Proc.Approves, hkv, hnm, hnw'] using hp
      rw [← (hT.joining nm nw lnm lnw).1] at happ
      obtain ⟨⟨jq, k⟩, hjo⟩ : ∃ v, q.approvals.new (digOf nm, digOf nw) = some v := by
        cases hv : q.approvals.new (digOf nm, digOf nw) with
        | none => rw [hv] at happ; simp at happ
        | some v => exact ⟨v, rfl⟩
      obtain ⟨hnewr, e, hlk, -, holdr, hkey'⟩ := (hT.joining nm nw lnm lnw).2 jq k hjo
      have hd3 : d3 = jq.new := hnewr ρ3 d3 hρ3
      subst hd3
      obtain ⟨⟨e', hlk', he'⟩, ρ'', d'', hρ'', hin⟩ := h3n hk rfl
      simp only [hnm, hnw', hkv, Option.getD_some, if_true] at hlk' he' hρ'' hin
      have hee : e' = e := by have := hlk'.symm.trans hlk; simpa using this
      subst hee
      have hrj : r = jq.old := holdr _ r (he' ▸ hρ)
      subst hrj
      have hd'' : d'' = jq.new := hnewr ρ'' d'' hρ''
      subst hd''
      have hseat : q.partyIn X jq.new = some n := by simp only [PartyQ.partyIn, hT.own]; exact hn
      have hjd : q.approvals.joined t = some jq := by simp [ApprovalsQ.joined, hpair, hjo]
      have hkf : p.keyFor true ⟨t.kind.val, t.committee, nm, nw⟩ = (e'.2.2.rho, e'.2.2.t) := by
        simp [Proc.keyFor, hlk]
      rw [hjo] at happ
      refine ⟨t.parties.length + n - 1, .join jq, ?_⟩
      simp only [Proc.keyFor, if_true, hlk, Option.elim_some] at hin
      simp only [Option.elim_some] at happ
      have hl := hmore.2.1 hkv rfl ρ3 jq.new (by simpa [hkv, hnw'] using hρ3)
      simp [PartyQ.admit, PartyQ.needOf, hjd, PartyQ.partyFits, hseat, placeIn, framed, hhold, hk, hf, PartyQ.passes,
        hkey', htl, hhash, ht, ApprovalsQ.runs, hpair, hjo, happ, hin, hl]
end Refine.MoulinMajorityFull
