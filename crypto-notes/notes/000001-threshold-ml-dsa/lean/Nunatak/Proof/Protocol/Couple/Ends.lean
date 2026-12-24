import Nunatak.Proof.Protocol.Couple.Resp
import Nunatak.Proof.Protocol.Couple.End
/-! # The asks that end a session, close an attempt at the second signer, or skip it

Ending a session, a close that the second signer takes and a skip change only marks, the record of the close and the
record of the skip, and the simulator makes the same change on its copy. None of them reads a piece or asks the online
game anything. -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable {M : EtaMac}

@[simp] theorem State.endSession_attempts_eq (st : State M) (p : Party) : (st.endSession p).attempts = st.attempts := rfl
@[simp] theorem State.abort_attempts_eq (st : State M) (c : Corruption) (roles : Roles) (i : Signer) :
    (st.abort c roles i).attempts = st.attempts := by
  unfold State.abort; split <;> rfl

variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem getElem?_set_same {α : Type} {l : List α} {j : ℕ} {x : α} (h : l[j]? = some x) (k : ℕ) :
    (l.set j x)[k]? = l[k]? := by
  by_cases hk : k = j
  · subst hk; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, h]
  · exact List.getElem?_set_ne (Ne.symm hk)

/-- The relation after the second signer frees its slot on attempt `j`'s nonce, with the attempt itself as it was. -/
theorem Inv.free1 {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default)) (hn : NonceRel c nL nS nO) (e' : Extra M) :
    Inv H E c a s piece (u.1.put j tL (nL.serve 1 none) [], e')
      ((⟨v.1.1.st.put j tS (nS.serve 1 none) [], v.1.1.started, v.1.1.opening, v.1.1.count⟩, v.1.2), v.2) := by
  have same := getElem?_set_same htL
  refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) (nO' := nO)
    { h with } htL htS hnL hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact hr.nonce.symm
  · rfl
  · exact hnO
  · exact fun _ _ => rfl
  · exact fun _ _ ho => ho
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact h.count
  · exact h.stopped
  · simpa using h.log1
  · simpa using h.log2
  · rfl
  · rfl
  · rfl
  · exact hr.renonce H E c a s piece rfl rfl rfl (fun e => e)
  · exact ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, hn.live], hn.spent, hn.J, hn.X, hn.XS, hn.ospent⟩
  · intro k w p hst
    obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w p hst
    rw [htL] at b1; cases b1
    rw [hnL] at b2; cases b2
    exact ⟨oa, b3, b4.renonce H E c a s rfl rfl, b5, b6⟩
  · rw [started_renonce c rfl]; exact h.startedIff j tL nL htL hnL
  · intro hat hs3; exact h.opening3 j tL nL htL hnL hat hs3
  · intro o hat hs4; exact h.opening4 j tL nL o htL hnL hat hs4
  · intro h2 j' hl; rw [serve_live_ne (by decide)] at hl; exact h.last2 _ nL nO j' hnL hnO h2 hl
  · intro _ j' hl; simp [NonceRec.serve] at hl
  · intro hsc j' t hl ht hs2
    rw [serve_live_ne (by decide)] at hl; rw [same] at ht
    exact h.last0 _ nL nO j' t hnL hnO hsc hl ht hs2
  · intro hsc j' t ht htn hs1 hm1
    rw [same] at ht
    simp only [NonceRec.serve, update_of_ne (show (0 : Signer) ≠ 1 by decide)]
    exact h.pending _ nL j' t hnL hsc ht htn hs1 hm1
  · intro hsc hat j' t ht htn hs1 hm1
    rw [same] at ht
    exact h.pendingO _ nL nO j' t hnL hnO hsc hat ht htn hs1 hm1
  · intro hsc hsp j' t hl ht
    rw [serve_live_ne (by decide)] at hl; rw [same] at ht
    exact h.spentLive _ nL j' t hnL hsc hsp hl ht
  · intro i j' hl
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl
    · rw [serve_live_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
  · intro i j' hl
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl
    · rw [serve_live_ne hi] at hl
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
      exact ⟨t, by rw [same]; exact ht, htn⟩
  · exact fun e => e

theorem NonceRel.spend1serve1 {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    NonceRel c ((nL.spend 1).serve 1 none) ((nS.spend 1).serve 1 none) nO := by
  refine ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, NonceRec.spend, hn.live],
    by simp only [NonceRec.serve, NonceRec.spend, hn.spent], hn.J, hn.X, hn.XS, fun e => ?_⟩
  have := hn.ospent e
  show (if AtThree c nL.roles then update nL.spent 1 true 0 = true else update nL.spent 1 true 1 = true)
  split_ifs at this ⊢ with hat
  · rw [update_of_ne (by decide)]; exact this
  · rw [update_self]

/-- The relation after the second signer skips attempt `j`: it marks the nonce spent, frees its slot and records the skip,
which its partner takes as a reject. -/
theorem Inv.skip {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default)) (hn : NonceRel c nL nS nO)
    (h2 : ¬ c.At nL.roles 2) (hl : nL.live 1 = some j) (h3 : ¬ c.At nL.roles 1 → tL.sent3 ≠ none) (e' : Extra M) :
    Inv H E c a s piece (u.1.put j { tL with sent4 := some none } ((nL.spend 1).serve 1 none) [], e')
      ((⟨v.1.1.st.put j { tS with sent4 := some none } ((nS.spend 1).serve 1 none) [], v.1.1.started, v.1.1.opening,
        v.1.1.count⟩, v.1.2), v.2) := by
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
  have hc1 : tL.challenge 1 ≠ none := by
    obtain ⟨k', w', p', hs', -⟩ := h.last1 _ nL nO j hnL hnO h2 hl
    have := (h.startedIff j tL nL htL hnL).1 (by rw [hs']; simp)
    simpa [Started, h2] using this
  have attL : ∀ k, (u.1.attempts.set j { tL with sent4 := some none })[k]? =
      if k = j then some { tL with sent4 := some none } else u.1.attempts[k]? := getElem?_set_eq htL
  refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) (nO' := nO)
    { h with } htL htS hnL hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact hr.nonce.symm
  · rfl
  · exact hnO
  · exact fun _ _ => rfl
  · exact fun _ _ ho => ho
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact h.count
  · exact h.stopped
  · simpa using h.log1
  · simpa using h.log2
  · rfl
  · rfl
  · rfl
  · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
      sent4 := by show some none = some none; rfl
      s4 := fun _ => hc1
      s34 := fun h1 _ => h3 h1
      sent4v := fun o w ch e => by cases e }
  · exact hn.spend1serve1 c
  · intro k w p hst
    obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w p hst
    rw [htL] at b1; cases b1
    rw [hnL] at b2; cases b2
    exact ⟨oa, b3, ⟨b4.nonce, b4.msg, b4.X, b4.P, b4.out, b4.stops⟩, b5, b6⟩
  · have := h.startedIff j tL nL htL hnL
    simp only [Started] at this ⊢
    exact this
  · intro hat hs3; exact h.opening3 j tL nL htL hnL hat hs3
  · intro o hat hs4; cases hs4
  · intro h2' j' hl'
    rw [serve_live_ne (by decide)] at hl'
    exact h.last2 _ nL nO j' hnL hnO h2' hl'
  · intro _ j' hl'; simp [NonceRec.serve] at hl'
  · intro hsc j' t hl' ht hs2
    rw [serve_live_ne (by decide)] at hl'
    rw [attL] at ht
    split_ifs at ht with hjj
    · cases ht; subst hjj; exact h.last0 _ nL nO _ tL hnL hnO hsc hl' htL hs2
    · exact h.last0 _ nL nO j' t hnL hnO hsc hl' ht hs2
  · intro hsc j' t ht htn hs1 hm1
    simp only [NonceRec.serve, NonceRec.spend, update_of_ne (show (0 : Signer) ≠ 1 by decide)]
    rw [attL] at ht
    split_ifs at ht with hjj
    · cases ht; subst hjj; exact h.pending _ nL _ tL hnL hsc htL htn hs1 hm1
    · exact h.pending _ nL j' t hnL hsc ht htn hs1 hm1
  · intro hsc hat j' t ht htn hs1 hm1
    rw [attL] at ht
    split_ifs at ht with hjj
    · cases ht; subst hjj; exact h.pendingO _ nL nO _ tL hnL hnO hsc hat htL htn hs1 hm1
    · exact h.pendingO _ nL nO j' t hnL hnO hsc hat ht htn hs1 hm1
  · intro hsc hsp j' t hl' ht
    simp only [NonceRec.serve, NonceRec.spend, update_of_ne (show (0 : Signer) ≠ 1 by decide)] at hsp hl'
    rw [attL] at ht
    split_ifs at ht with hjj
    · cases ht; subst hjj; exact h.spentLive _ nL _ tL hnL hsc hsp hl' htL
    · exact h.spentLive _ nL j' t hnL hsc hsp hl' ht
  · intro i j' hl'
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl'
    · rw [serve_live_ne hi] at hl'; exact h.liveLt _ nL i j' hnL hl'
  · intro i j' hl'
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl'
    · rw [serve_live_ne hi] at hl'
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl'
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
  · exact fun e => e

/-- **Ending a session.** -/
theorem coupled_abandon (p : Party) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.abandon p)) u) (hostP H E c a s named (.inr (.abandon p)) v) := by
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator]
  simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
  exact Coupled.pure ⟨by first | rfl | trivial, Inv.endSession H E c a s piece (Inv.extra H E c a s piece h _) p⟩

/-- **A close at the second signer.** -/
theorem coupled_close (j : ℕ) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.close j)) u) (hostP H E c a s named (.inr (.close j)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
    exact Coupled.pure ⟨by first | rfl | trivial, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hr.closed, ← hn.live, ← hn.spent]
  by_cases hg : ¬ c.At nL.roles 2 ∧ (c.At nL.roles 1 ∨ tL.closed = true) ∧ nL.live 1 = some j ∧ nL.spent 1 = false
  · simp only [if_pos hg]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
    exact Coupled.pure ⟨by first | rfl | trivial, Inv.free1 H E c a s piece h htL htS hnL hnS hnO hr hn _⟩
  · simp only [if_neg hg]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
    exact Coupled.pure ⟨by first | rfl | trivial, Inv.abort H E c a s piece (Inv.extra H E c a s piece h _) nL.roles 1⟩

/-- **A skip at the second signer.** -/
theorem coupled_skip (j : ℕ) (m3 : Msg3) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.skip j m3)) u) (hostP H E c a s named (.inr (.skip j m3)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
    exact Coupled.pure ⟨by first | rfl | trivial, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hn.live, ← hn.spent]
  rw [show received (c.At nL.roles 1) m3 tS.sent3 = received (c.At nL.roles 1) m3 tL.sent3 by rw [hr.sent3]]
  cases hm : received (c.At nL.roles 1) m3 tL.sent3 with
  | none =>
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
    exact Coupled.pure ⟨by first | rfl | trivial, Inv.abort H E c a s piece (Inv.extra H E c a s piece h _) nL.roles 1⟩
  | some m =>
    by_cases hg : ¬ c.At nL.roles 2 ∧ nL.live 1 = some j ∧ nL.spent 1 = false
    · simp only [if_pos hg]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
      have h3 : ¬ c.At nL.roles 1 → tL.sent3 ≠ none := fun h1 => by
        simp only [received, if_neg h1] at hm; rw [hm]; simp
      exact Coupled.pure ⟨by first | rfl | trivial, Inv.skip H E c a s piece h htL htS hnL hnS hnO hr hn hg.1 hg.2.1 h3 _⟩
    · simp only [if_neg hg]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, State.endSession_attempts_eq]
      exact Coupled.pure ⟨by first | rfl | trivial, Inv.abort H E c a s piece (Inv.extra H E c a s piece h _) nL.roles 1⟩
end Nunatak.Protocol
