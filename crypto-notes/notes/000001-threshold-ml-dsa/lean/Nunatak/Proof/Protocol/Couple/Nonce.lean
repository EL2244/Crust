import Nunatak.Proof.Protocol.Couple.Batch
/-! # The step that makes a nonce -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem getElem?_append_of {α : Type} {l : List α} {i : ℕ} {x : α} (h : l[i]? = some x) (l' : List α) :
    (l ++ l')[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

theorem Inv.nonce_lt {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL : AttemptRec M} (ht : u.1.attempts[j]? = some tL) :
    ∃ nL, u.1.nonces[tL.nonce]? = some nL := by
  have hj : j < v.1.1.st.attempts.length := h.lenA ▸ (List.getElem?_eq_some_iff.1 ht).1
  obtain ⟨nL, hn, -⟩ := h.att j tL _ ht (List.getElem?_eq_getElem hj)
  exact ⟨nL, hn⟩


/-- Appending a nonce with no attempt keeps the relation. -/
theorem Inv.append_nonce {st : State M} {e : Extra M} {z : SimState M} {ost : Nunatak.State} {l : List AttemptPiece}
    (h : Inv H E c a s piece (st, e) ((z, ost), l)) (nL nS : NonceRec) (nO : Nunatak.NonceRec)
    (hr : NonceRel c nL nS nO) (hlive : nL.live = fun _ => none) (_hspent : nL.spent = fun _ => false) (e' : Extra M) :
    Inv H E c a s piece ({ st with nonces := st.nonces ++ [nL] }, e')
      (({ z with st := { z.st with nonces := z.st.nonces ++ [nS] } }, { ost with nonces := ost.nonces ++ [nO] }), l) := by
  have old : ∀ {j : ℕ} {tL : AttemptRec M} (nL0 : NonceRec), st.attempts[j]? = some tL →
      (st.nonces ++ [nL])[tL.nonce]? = some nL0 → st.nonces[tL.nonce]? = some nL0 := fun nL0 h1 h2 => by
    obtain ⟨n1, hn1⟩ := Inv.nonce_lt H E c a s piece h h1
    rw [getElem?_append_of hn1] at h2; rw [hn1, h2]
  refine { h with
    lenN := by simp [h.lenN]
    lenNO := by simp [h.lenNO]
    nonce := ?_
    att := ?_
    started := ?_
    startedIff := ?_
    last2 := ?_
    last1 := ?_
    last0 := ?_
    pending := ?_
    pendingO := ?_
    spentLive := ?_
    opening3 := ?_
    opening4 := ?_
    liveLt := ?_
    liveOn := ?_ }
  · intro k n1 n2 n3 h1 h2 h3
    simp only [getElem?_append_one, ← h.lenN, ← h.lenNO] at h1 h2 h3
    split_ifs at h1 h2 h3
    · exact h.nonce k n1 n2 n3 h1 h2 h3
    · cases h1; cases h2; cases h3; exact hr
  · intro j tL tS h1 h2
    obtain ⟨n1, hn1, hrel⟩ := h.att j tL tS h1 h2
    exact ⟨n1, getElem?_append_of hn1 _, hrel⟩
  · intro j k w p hs
    obtain ⟨tL, n1, oa, h1, h2, h3, h4, h5, h6⟩ := h.started j k w p hs
    exact ⟨tL, n1, oa, h1, getElem?_append_of h2 _, h3, h4, h5, h6⟩
  · intro j tL n1 h1 h2; exact h.startedIff j tL n1 h1 (old n1 h1 h2)
  · intro k n1 n3 j h1 h3 hc hl
    simp only [getElem?_append_one, ← h.lenNO] at h1 h3
    split_ifs at h1 h3
    · exact h.last2 k n1 n3 j h1 h3 hc hl
    · cases h1; rw [hlive] at hl; cases hl
  · intro k n1 n3 j h1 h3 hc hl
    simp only [getElem?_append_one, ← h.lenNO] at h1 h3
    split_ifs at h1 h3
    · exact h.last1 k n1 n3 j h1 h3 hc hl
    · cases h1; rw [hlive] at hl; cases hl
  · intro k n1 n3 j tL h1 h3 hc hl ht hs
    simp only [getElem?_append_one, ← h.lenNO] at h1 h3
    split_ifs at h1 h3
    · exact h.last0 k n1 n3 j tL h1 h3 hc hl ht hs
    · cases h1; rw [hlive] at hl; cases hl
  · intro k n1 j tL h1 hc ht hk hs hm
    simp only [getElem?_append_one] at h1
    split_ifs at h1 with hk1 hk2
    · exact h.pending k n1 j tL h1 hc ht hk hs hm
    · obtain ⟨n0, hn0⟩ := Inv.nonce_lt H E c a s piece h ht
      rw [hk, hk2, List.getElem?_eq_none (le_refl _)] at hn0; cases hn0
  · intro k n1 n3 j tL h1 h3 hc hat ht hk hs hm
    simp only [getElem?_append_one, ← h.lenNO] at h1 h3
    split_ifs at h1 h3 with hk1 hk2
    · exact h.pendingO k n1 n3 j tL h1 h3 hc hat ht hk hs hm
    · obtain ⟨n0, hn0⟩ := Inv.nonce_lt H E c a s piece h ht
      rw [hk, hk2, List.getElem?_eq_none (le_refl _)] at hn0; cases hn0
  · intro k n1 j tL h1 hc hsp hl ht
    simp only [getElem?_append_one] at h1
    split_ifs at h1
    · exact h.spentLive k n1 j tL h1 hc hsp hl ht
    · cases h1; rw [hlive] at hl; cases hl
  · intro j tL n1 h1 h2; exact h.opening3 j tL n1 h1 (old n1 h1 h2)
  · intro j tL n1 o h1 h2; exact h.opening4 j tL n1 o h1 (old n1 h1 h2)
  · intro k n1 i j h1 hl
    simp only [getElem?_append_one] at h1
    split_ifs at h1
    · exact h.liveLt k n1 i j h1 hl
    · cases h1; rw [hlive] at hl; cases hl
  · intro k n1 i j h1 hl
    simp only [getElem?_append_one] at h1
    split_ifs at h1
    · exact h.liveOn k n1 i j h1 hl
    · cases h1; rw [hlive] at hl; cases hl

/-- **A new nonce.** -/
theorem coupled_nonce (b : ℕ) (X : Piece → NoncePiece) (u : State M × Extra M)
    (v : (SimState M × Nunatak.State) × List AttemptPiece) (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.nonce b X)) u) (hostP H E c a s named (.inr (.nonce b X)) v) := by
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator]
  cases hL : u.1.batches[b]? with
  | none =>
    have hS : v.1.1.st.batches[b]? = none := by
      rw [List.getElem?_eq_none_iff] at hL ⊢; rw [← h.lenB]; exact hL
    simp only [hS]
    simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
    simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h⟩
  | some bL =>
    obtain ⟨bS, hS⟩ : ∃ bS, v.1.1.st.batches[b]? = some bS := by
      have := (List.getElem?_eq_some_iff.1 hL).1; rw [h.lenB] at this
      exact ⟨_, List.getElem?_eq_getElem this⟩
    have hb := h.batch b bL bS hL hS
    simp only [hS]
    simp only [askOnline, onlineHost, serve_seq, serve_call, Nunatak.parties]
    simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
    simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
    rw [← hb.roles]
    refine coupled_bind_pure _ _ _ fun x => ⟨rfl, ?_⟩
    apply Inv.append_nonce H E c a s piece h
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun K hK => by simp [update_of_ne hK], fun e => by simp at e⟩
    · rfl
    · rfl
end Nunatak.Protocol
