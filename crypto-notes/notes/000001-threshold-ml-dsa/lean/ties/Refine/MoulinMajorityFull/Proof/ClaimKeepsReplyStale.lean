import Refine.MoulinMajorityFull.Proof.ClaimKeepsDrop
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {B W : Type}

theorem mem_dropOwner {p : Proc G} {o : ℕ} {e : ℕ × RunOf G} (he : e ∈ p.runs) (h1 : e.1 ≠ o) (h2 : e.2.owner ≠ o) :
    e ∈ (p.dropOwner o).runs := by
  simp only [Proc.dropOwner, List.mem_filter, decide_eq_true_eq]
  exact ⟨he, h1, h2⟩

theorem procTied_dropStale {pq : QParts B W} {K : Kem} {X : Tables} {s : St G} {d : Hosts G} {os : OnState G} {h : Party G}
    {p : Proc G} {q : SignerQ B W} (hpt : ProcTied pq K X s d os h p q) {e : ℕ × RunOf G} (he : e ∈ p.runs)
    (hw : q.party.waiting e.1 = none) : ProcTied pq K X s d os h (p.dropOwner e.2.owner) q := by
  have hfar := (hpt.closed e he hw).2.1
  have hm : PartyTie X s h (p.dropOwner e.2.owner) q.party := by
    obtain ⟨r1, d1, o1, kg, hh, hj, rc, ro, hm1, la⟩ := hpt.mem
    exact ⟨r1, d1, o1, kg, hh, hj, rc, ro, hm1, la⟩
  refine ⟨hm, hpt.grants, fun c o f ch hc => ?_, hpt.number, hpt.started, fun e' he' hw' => ?_, hpt.cleared, ?_, ?_,
    hpt.qcalls, fun e' he' hw' => ?_, hpt.keyed, hpt.seeded, hpt.startedLe,
    fun e' he' => hpt.owners e' (List.mem_filter.1 he').1, fun e' he' => hpt.rounds e' (List.mem_filter.1 he').1, hpt.joinRep⟩
  · obtain ⟨rr, hrr, r1, r2, r3, r4⟩ := hpt.runs c o f ch hc
    obtain ⟨n1, n2⟩ := hfar c o f ch hc
    exact ⟨rr, mem_dropOwner hrr (by rw [r1]; exact n1) (by rw [r2]; exact n2), r1, r2, r3, r4⟩
  · simp only [Proc.dropOwner, List.mem_filter] at he'
    exact hpt.closed e' he'.1 hw'
  · exact hpt.nodup.sublist (List.Sublist.map _ List.filter_sublist)
  · intro e' he'
    simp only [Proc.dropOwner, List.mem_filter] at he'
    exact hpt.fresh e' he'.1
  · simp only [Proc.dropOwner, List.mem_filter] at he'
    exact hpt.traced e' he'.1 hw'
theorem mem_of_lookup {κ ν : Type} [DecidableEq κ] {l : List (κ × ν)} {a : κ} {v : ν} (h : l.lookup a = some v) :
    (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨b, w⟩ := x
    by_cases e : a = b
    · subst e; simp [List.lookup] at h; subst h; exact List.mem_cons_self
    · have hb : (a == b) = false := by simp [e]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem readyTied_dropStale {X : Tables} {pq : QParts B W} {d : Hosts G} {os : OnState G} {p : Proc G}
    {q : SignerQ B W} (hr : ReadyTied X pq d os p q) (o : ℕ) (hq : q.party.ready o = none) :
    ReadyTied X pq d os (p.dropOwner o) q := by
  refine ⟨fun b rb hb => ?_, fun b rd hd hb => ?_⟩
  · have hne : b ≠ o := by rintro rfl; rw [hq] at hb; cases hb
    obtain ⟨rd, h1, h2⟩ := hr.1 b rb hb
    refine ⟨rd, ?_, h2⟩
    simp only [Proc.dropOwner]; rw [lookup_drop', if_neg hne]; exact h1
  · simp only [Proc.dropOwner] at hb
    rw [lookup_drop'] at hb
    split_ifs at hb
    exact hr.2 b rd hd hb

theorem approvedTied_dropStale {X : Tables} {hist : List Point} {d : Hosts G} {h : Party G} {p : Proc G}
    {q : SignerQ B W} (ha : ApprovedTied X hist d h p q) (o : ℕ)
    (hrun : ∀ e ∈ p.runs, (q.party.waiting e.1).isSome → e.1 ≠ o ∧ e.2.owner ≠ o) :
    ApprovedTied X hist d h (p.dropOwner o) q := by
  refine { ha with
    phases := fun r a hw hs => ?_
    phasesHeld := fun r a hw hs e he h1 h2 => ha.phasesHeld r a hw hs e (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1) h1 h2
    runsOnline := fun e he h1 h2 => ha.runsOnline e (by simp only [Proc.dropOwner, List.mem_filter] at he; exact he.1) h1 h2 }
  obtain ⟨e, he, e1, e2, e3⟩ := ha.phases r a hw hs
  refine ⟨e, ?_, e1, e2, e3⟩
  obtain ⟨n1, n2⟩ := hrun e he (by rw [e1]; exact hs)
  exact mem_dropOwner he n1 n2
end Refine.MoulinMajorityFull
