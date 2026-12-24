import Refine.MoulinMajorityFull.Proof.JoinTakeRest
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

theorem sidOf_same {l l' : Link G} (hS : Same l l') (x : Cut G) : sidOf X l x = sidOf X l' x := by
  unfold sidOf; rw [hS.n, hS.parts, hS.t, hS.sid]
theorem dgOf_same {l l' : Link G} (hS : Same l l') (x : Cut G) (common : Bytes) : dgOf X l x common = dgOf X l' x common := by
  unfold dgOf; rw [sidOf_same X hS x, hS.n, hS.dg]
theorem auditOf_same {l l' : Link G} (hS : Same l l') (x : Cut G) : auditOf X l x = auditOf X l' x := by
  unfold auditOf; rw [sidOf_same X hS x, hS.n, hS.t]

theorem keyedW_eq (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) :
    ∃ ks rs ap, keyedW X l x common w s = { stepped X l x common with keys := ks, runs := rs, apart := ap } := by
  unfold keyedW; split_ifs
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨(stepped X l x common).keys, (stepped X l x common).runs, (stepped X l x common).apart, rfl⟩
theorem auditW_eq (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) :
    auditW X l x common w s = auditOf X l x := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold auditW auditOf; rw [e]
  by_cases h : l.n = 2 ∧ l.task.attempts ≠ 0
  · rw [if_pos h, if_pos ⟨by simp only; omega, h.2⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨by simp only at h'; omega, h'.2⟩)]

theorem common_congr {l l' : Link G} (ht : l.task = l'.task) (hn : l.n = l'.n) (hr : l.sid = l'.sid) (x : Cut G) (s : Wires G)
    (a : MoulinMajority.Stream) (c : Bytes) : l.common x s a c = l'.common x s a c := by
  unfold Link.common; rw [ht, hn, hr]
theorem commonL_eq {l : Link G} {H : Here G} (hS : Same l H.l) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) :
    commonL X H x common = { commonW X l x common w s with nonces := fun j => .inr (integer (x.bytes j)) } := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold commonL commonW
  rw [auditW_eq, e, auditOf_same X hS x]
  rw [common_congr (l := stepped X H.l x common) (l' := stepped X l x common) hS.t.symm (by simp only; rw [hS.n])
    (by simp only; rw [sidOf_same X hS x])]
  unfold Link.common
  simp [Cut.peerLink]
theorem commonW_nonces (l : Link G) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G) (hn : l.n ≠ 0) :
    (commonW X l x common w s).nonces = fun j => .inr (integer (x.bytes j)) := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  unfold commonW; rw [e]
  funext j
  unfold Link.common
  simp only
  rw [if_neg (fun h => hn (by omega))]
theorem commonW_eq {l : Link G} {H : Here G} (hS : Same l H.l) (x : Cut G) (common : Bytes) (w : Wires G) (s : Safe G)
    (hn : l.n ≠ 0) : commonW X l x common w s = commonL X H x common := by
  rw [commonL_eq X hS x common w s, ← commonW_nonces X l x common w s hn]

theorem same_after {l : Link G} {H : Here G} (hS : Same l H.l) (hw : l.attempts = 0 ∨ l.taken = H.l.taken) (x : Cut G)
    (common : Bytes) (w : Wires G) (s : Safe G) (h : Host) : Same (linkW X l x common w s) (hereL X H x common h).l := by
  obtain ⟨ks, rs, ap, e⟩ := keyedW_eq X l x common w s
  have hc := commonL_eq X hS x common w s
  unfold commonW at hc
  unfold linkW hereL
  rw [e]
  rw [e] at hc
  refine ⟨hS.party, hS.t, hS.parts, hS.nonce, sidOf_same X hS x, dgOf_same X hS x common, ?_, by simp only; rw [hS.n],
    hS.start, hS.attempts, hS.live, ?_, hS.last, ?_, hS.open', hS.side, hS.picks⟩
  · simp only
    by_cases h1 : l.n = 1
    · rw [if_pos (by omega), if_pos (by rw [← hS.n]; exact h1)]
    · rw [if_neg (by omega), if_neg (by rw [← hS.n]; exact h1), hS.nu]
  · unfold Link.fields
    simp only
    rcases hw with hw | hw
    · rw [if_pos hw, if_pos (by rw [← hS.attempts]; exact hw), hS.t, hS.n]
    · rw [hS.attempts, hS.t, hS.n, hS.live, hS.start, hw]
  · simp only
    by_cases h2 : l.n = 2
    · rw [if_pos (by omega), if_pos (by rw [← hS.n]; exact h2), hc]
    · rw [if_neg (by omega), if_neg (by rw [← hS.n]; exact h2), hS.audited]

theorem audited_mem (s : MoulinMajority.Stream) : ∀ (m : ℕ) (xs : List ℕ) (start : ℕ), ∀ c ∈ (audited s m xs start).1, c ∈ xs ∨ c = 0
  | 0, xs, start, c, hc => by simp [audited] at hc
  | m + 1, xs, start, c, hc => by
    simp only [audited, Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · rw [List.getD_eq_getElem?_getD]
      rcases h : xs[((s.kept xs.length start).headD 0).1]? with _ | v
      · right; simp
      · left; simp only [Option.getD_some]; exact List.mem_of_getElem? h
    · rcases audited_mem s m _ _ c hc with h | h
      · exact Or.inl (List.mem_of_mem_eraseIdx h)
      · exact Or.inr h
theorem audited_lt (s : MoulinMajority.Stream) (A C : ℕ) (hC : A ≠ 0 → 0 < C) :
    ∀ c ∈ (audited s A (List.range C) 0).1, c < C := by
  intro c hc
  rcases A with _ | a
  · simp [audited] at hc
  · rcases audited_mem s _ _ _ c hc with h | h
    · exact List.mem_range.1 h
    · have := hC (by omega); omega
end Refine.MoulinMajorityFull
