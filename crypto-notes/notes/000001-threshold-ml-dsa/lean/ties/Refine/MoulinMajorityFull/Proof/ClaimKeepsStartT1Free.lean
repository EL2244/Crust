import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKey
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordKeyStep
import Refine.MoulinMajorityFull.Proof.PartyGateBack
open _root_.Rust MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Finset
variable {G : Setup} {α β B W : Type}
variable {k : Kit G} {N : ℕ} {fin : α → St G → Dn G β} {out : β → D G (Bool × Win)}
  {last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool} {pq : QParts B W} {X : Tables} {n : ℕ} {hist : List Point}
  {w : World (partyQ (G := G) pq) X} {t : Beside k N fin out last}

theorem committeeBy_listed {s : St G} {y : Bytes} {ρ : ℕ} {d : Bytes} (h : s.committeeBy y = some (ρ, d)) :
    ∃ e ∈ s.committees, e.1 = ρ ∧ e.2.1 = d ∧ e.2.2 = y := by
  simp only [St.committeeBy, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨e, he, e1, e2⟩ := h
  exact ⟨e, List.mem_of_find?_eq_some he, e1, e2, by simpa using List.find?_some he⟩

theorem lacks_iff_free (ht : Tied k N fin out last X pq n hist w t) (h : Party G) (hst : Host) (box : Box)
    (hbox : box.disk = w.disk h) {y : Bytes} (hy : y.length = 64) :
    (hst.enter box).lacks (digOf y) = true ↔ ¬ box.fault.taken ∧ ¬ t.st.Has h y := by
  rw [lacks_enter, has_iff_disk k (ht.disks h) y hy, hbox]
  show ((w.disk h (fix 64 y)).isNone && !box.fault.taken) = true ↔ _
  cases w.disk h (fix 64 y) <;> simp

theorem stored_listed (hG : G.Ok) (ht : Tied k N fin out last X pq n hist w t) {e : KeptShare G} (he : e ∈ t.st.stored)
    {ρ : ℕ} {r : Bytes} (hr : t.st.committeeBy e.committee = some (ρ, r)) : (partyOf r (t.st.pk e.host)).isSome := by
  obtain ⟨x, hx, -, rfl, ex⟩ := committeeBy_listed hr
  obtain ⟨x0, hx0, e1, e2⟩ := stored_home ht he
  obtain rfl : x = x0 := ht.committees.inj x hx x0 hx0 (ex.trans e2.symm)
  have hon : e.party ∈ G.members x.1 := by simp [Setup.members, e1]
  have hkey := (ht.committeeKeys x hx e.party hon).2 (ht.stored.honest e he)
  rw [(stored_on ht he).1] at hkey
  have hle := point_le_card hG (ht.committees.bytes x hx) (ht.committees.laid x hx) e.party hon
  have hn := laid_n (ht.committees.bytes x hx) (by have := card_on_le hG x.1; omega)
  have h1 := (hG.1 e.party).1
  rw [partyOf, Option.isSome_map, List.find?_isSome]
  exact ⟨G.point e.party - 1, List.mem_range.2 (by omega), decide_eq_true hkey⟩

theorem free_more (hG : G.Ok) (ht : Tied k N fin out last X pq n hist w t) (h : Party G) (q : SignerQ B W) (p : Proc G)
    (box : Box) (hbox : box.disk = w.disk h) {new : Bool} {dd : Bytes} {x : TaskOf} {j : Party G} (hx : readTask dd = some x)
    (hj : (readTask dd).bind ((t.st.put h p).partyFor h p new) = some j) (hfree : (t.st.put h p).Free h box.fault new x) :
    AdmitMore X (t.st.put h p) h { q.party with host := q.party.host.enter box } new x := by
  rw [hx, Option.bind_some] at hj
  refine ⟨fun h1 => ?_, fun h3 hn ρ d' hr => ?_, fun h3 hn ρ r hr => ?_⟩
  · rw [St.Free, if_pos h1] at hfree
    cases new
    swap; · simp [St.partyFor, h1] at hj
    simp only [St.partyFor, h1, Bool.false_eq_true, not_false_eq_true, and_self, if_true, Option.bind_eq_some_iff] at hj
    obtain ⟨⟨ρ, d⟩, hr, -⟩ := hj
    obtain ⟨e, he, -, -, ey⟩ := committeeBy_listed hr
    refine (lacks_iff_free ht h _ box hbox ?_).2 hfree
    rw [← ey, ht.committees.hashes e he]; exact hashed_length ..
  · rw [St.Free, if_neg (by omega), if_pos hn] at hfree
    obtain ⟨e, he, -, rfl, ey⟩ := committeeBy_listed hr
    rw [← ey, ht.committees.hashes e he] at hfree
    exact (lacks_iff_free ht h _ box hbox (hashed_length ..)).2 hfree
  · subst hn
    simp only [St.partyFor, h3, Bool.false_eq_true, not_false_eq_true, and_true, show ¬ ((3 : ℕ) = 1) by decide, or_true,
      true_or, if_true, if_false, Option.map_eq_some_iff] at hj
    obtain ⟨e, he, -⟩ := hj
    have hp := List.find?_some he
    simp only [decide_eq_true_eq] at hp
    have := stored_listed hG ht (List.mem_of_find?_eq_some he) (ρ := ρ) (r := r) (by rw [hp.1]; exact hr)
    rwa [hp.2.2] at this

theorem admit_free (ht : Tied k N fin out last X pq n hist w t) (h : Party G) (q : SignerQ B W) (hq : w.proc h = some q)
    (p : Proc G) (box : Box) (hbox : box.disk = w.disk h) {new : Bool} {dd : Bytes} {tk : Asked} {place : ℕ} {need : NeedQ}
    (htk : taskIn dd = some tk)
    (hadm : PartyQ.admitAny (pq.rd X) X { q.party with host := q.party.host.enter box } dd tk new = some (place, need, true))
    {x : TaskOf} (hx : readTask dd = some x) : (t.st.put h p).Free h box.fault new x := by
  have fits := (taskIn_eq_some.1 htk).1
  obtain ⟨h1, h3⟩ := admit_lacks htk hadm
  rw [readTask_of_taskIn htk] at hx
  obtain rfl := Option.some_inj.1 hx
  unfold St.Free
  by_cases c1 : tk.kind.val = 1
  · rw [if_pos c1]
    exact (lacks_iff_free ht h _ box hbox fits.committee).1 (h1 c1)
  rw [if_neg c1]
  by_cases cn : new = true
  · rw [if_pos cn]
    obtain ⟨hk, jq, hjq, hl⟩ := h3 cn
    simp only [ApprovalsQ.joined, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hjq
    obtain ⟨key, hkey, ⟨jq', m⟩, hnew, rfl⟩ := hjq
    have hb := ((ht.approvalBytes h q hq).2 key jq' m hnew).1
    unfold ApprovalsQ.pairOf at hkey
    split at hkey
    · next nm nw e1 e2 =>
      cases hkey
      have lnw : nw.length = 64 := fits.long nw (by simp [e2])
      have e : nw = X.hashed "cohort" [jq'.new] := (ofFn_fix 64 nw lnw).symm.trans hb
      simp only [hk, if_true, e2, Option.getD_some, e]
      exact (lacks_iff_free ht h _ box hbox (hashed_length ..)).1 hl
    · cases hkey
  · rw [if_neg cn]; trivial
end Refine.MoulinMajorityFull
