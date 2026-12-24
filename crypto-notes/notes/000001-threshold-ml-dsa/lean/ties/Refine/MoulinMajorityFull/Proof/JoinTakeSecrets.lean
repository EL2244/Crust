import Refine.MoulinMajorityFull.Proof.JoinTakeAfter
import Refine.MoulinMajorityFull.Proof.JoinTakeKeys
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (k : Kit G) (X : Tables)

theorem common_audited (l : Link G) (x : Cut G) (s : Wires G) (a : MoulinMajority.Stream) (c : Bytes) :
    (l.common x s a c).audited = (audited a l.task.audits (List.range l.task.candidates) 0).1 := rfl

theorem secrets_after {l : Link G} {H : Here G} {b : GameState G × Safe G × KemState G} (hS : Same l H.l)
    (hsec : Secrets b.2.1 l H) (hK : X.K = k.K) (h : Host) (hseed : h.seed = b.2.2.1 (k.host l.party)) (x : Cut G)
    (common : Bytes) (w : Wires G)
    (hcover : l.n = 0 → ∀ j ∈ l.task.partyList ++ l.task.receiverList, j ≠ l.party →
      (∃ z ∈ x.ps, z.1.2 = j) ∨ (l.party ∈ l.task.parties ∧ j ∈ l.task.parties ∧ ¬ l.task matches .keygen _))
    (hkem : l.n = 0 → ∀ z ∈ x.ps, b.2.1.kems.getD (l.sent z.1.2).2 [] = List.ofFn (H.sent z.1.2).2)
    (hpart : ∀ j ∈ l.task.partners l.party, j ∈ l.task.partyList ++ l.task.receiverList ∧ j ≠ l.party)
    (hseedlen : l.n = 2 → l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) :
    Secrets (safeW k X l x common b.2.1 b.2.2) (linkW X l x common w b.2.1) (hereL X H x common h) := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w b.2.1
  have hnL : H.l.n = l.n := hS.n.symm
  have hcA : (commonW X l x common w b.2.1).audited =
      (audited (auditW X l x common w b.2.1) l.task.audits (List.range l.task.candidates) 0).1 := by
    unfold commonW; rw [e]; rfl
  by_cases h0 : l.n = 0
  · have hk1 : keyedW X l x common w b.2.1 = linkK (stepped X l x common) x w b.2.1 := if_pos (by omega)
    have hsw : safeW k X l x common b.2.1 b.2.2 = safeK k X (stepped X l x common) x b.2.1 b.2.2 := if_pos h0
    have h0L : H.l.n = 0 := by rw [hnL]; exact h0
    have hty : taskPart X (stepped X l x common) = taskPart X (stepped X H.l x common) := by
      unfold taskPart; simp only; rw [hS.t, hS.parts]
    have hp : ∀ z ∈ x.ps, pairW k X (stepped X l x common) (taskPart X (stepped X l x common)) b.2.1.kems b.2.2 z =
        pairL X { H with l := stepped X H.l x common } (taskPart X (stepped X H.l x common)) h z := fun z hz => by
      rw [hty]
      exact pairW_eq k X _ _ _ _ _ h hS.t hS.party hK hseed z (hsec.sent _).1 (hkem h0 z hz)
    have hkeys : ∀ j ∈ l.task.partyList ++ l.task.receiverList, j ≠ l.party →
        (b.2.1.pairs ++ x.ps.map (pairW k X (stepped X l x common) (taskPart X (stepped X l x common)) b.2.1.kems b.2.2)).getD
          (((gotW x.ps b.2.1.pairs.length).lookup j).getD (l.keys j)) [] =
          ((x.ps.map fun z => (z.1.2, pairL X { H with l := stepped X H.l x common } (taskPart X (stepped X H.l x common)) h z)).lookup j).getD (H.keys j) ∧
        ((gotW x.ps b.2.1.pairs.length).lookup j).getD (l.keys j) <
          (b.2.1.pairs ++ x.ps.map (pairW k X (stepped X l x common) (taskPart X (stepped X l x common)) b.2.1.kems b.2.2)).length :=
      fun j hj hne => keys_after x.ps _ _ hp b.2.1.pairs (l.keys j) (H.keys j) j (by
        rcases hcover h0 j hj hne with hz | hc
        · exact Or.inl hz
        · exact Or.inr (hsec.keys j hj hne (Or.inr hc)))
    rw [hsw]
    unfold linkW hereL
    rw [hk1]
    simp only [if_pos h0L]
    refine ⟨hsec.sent, ?_, ?_, ?_, ?_, ?_⟩
    · show List.map _ l.seeds = H.seeds
      rw [← hsec.seeds]
      apply List.map_congr_left
      intro c hc
      unfold safeK
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (hsec.seedsIn c hc)]
    · intro c hc
      have := hsec.seedsIn c hc
      unfold safeK; simp only [List.length_append, List.length_map]; omega
    · intro hr c hc
      simp only at hc
      rw [if_neg (show ¬ ((linkK (stepped X l x common) x w b.2.1).n = 3) from fun h3 => by
        have : l.n + 1 = 3 := h3; omega)] at hc
      exact hsec.audited hr c hc
    · exact fun j hj hne _ => hkeys j hj hne
    · intro _ j hj
      have hpp : H.l.task.partners H.l.party = l.task.partners l.party := by rw [hS.t, hS.party]
      have hends : ∀ i, (stepped X l x common).ends i = (stepped X H.l x common).ends i := fun i => by
        unfold Link.ends; simp only; rw [hS.t, hS.party]
      unfold safeK keyedL linkK
      try simp only [hpp]
      refine runs_after _ _ _ (fun i hi => ?_) _ j hj
      obtain ⟨hi1, hi2⟩ := hpart i hi
      rw [(hkeys i hi1 hi2).1, hends i, sidOf_same X hS x, hS.t]
  · have hk1 : keyedW X l x common w b.2.1 = stepped X l x common := if_neg (by omega)
    have hsw : safeW k X l x common b.2.1 b.2.2 = b.2.1 := if_neg h0
    have h0L : ¬ H.l.n = 0 := by rw [hnL]; exact h0
    rw [hsw]
    unfold linkW hereL
    rw [hk1]
    simp only [if_neg h0L]
    exact ⟨hsec.sent, hsec.seeds, hsec.seedsIn,
      fun hr c hc => by
        simp only at hc
        split_ifs at hc with h3
        · rw [common_audited] at hc
          have : c < l.task.candidates := audited_lt _ l.task.audits l.task.candidates (fun h => by unfold Task.candidates; omega) c hc
          have := hseedlen (by omega) hr
          simp only; omega
        · exact hsec.audited hr c hc,
      fun j hj hne _ => hsec.keys j hj hne (Or.inl (by omega)),
      fun _ j hj => hsec.runs (by omega) j hj⟩
end Refine.MoulinMajorityFull
