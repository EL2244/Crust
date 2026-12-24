import Nunatak.Proof.Protocol.Couple.Resp
import Nunatak.Proof.Protocol.Couple.Ends
/-! # Step 5: the first signer takes the second signer's reply and outputs the signature -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

/-- The relation after the first signer's slot is freed at step 5. -/
theorem Inv.step5_after {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default)) (hn : NonceRel c nL nS nO)
    (hg : ¬ c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = true) (e' : Extra M) :
    Inv H E c a s piece (u.1.put j tL (nL.serve 0 none) [], e')
      ((⟨v.1.1.st.put j tS (nS.serve 0 none) [], v.1.1.started, v.1.1.opening, v.1.1.count⟩, v.1.2), v.2) := by
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
  have noPend : ¬ SignerCorrupt c nL.roles → ∀ (j' : ℕ) t, (u.1.attempts.set j tL)[j']? = some t → t.nonce = tL.nonce →
      t.sent1 ≠ none → t.message 1 = none → False := by
    intro hsc j' t ht htn hs1 hm1
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.spentLive _ nL j' tL hnL hsc hg.2.2 hg.2.1 htL hm1
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
      rcases h.pending _ nL j' t hnL hsc ht htn hs1 hm1 with e | ⟨-, e⟩
      · rw [hg.2.1] at e; cases e; exact hjj rfl
      · rw [hg.2.1] at e; cases e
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
  · intro _ j' hl; simp [NonceRec.serve] at hl
  · intro h2 j' hl; rw [serve_live_ne (by decide)] at hl; exact h.last1 _ nL nO j' hnL hnO h2 hl
  · intro _ j' t hl; simp [NonceRec.serve] at hl
  · intro hsc j' t ht htn hs1 hm1; exact (noPend hsc j' t ht htn hs1 hm1).elim
  · intro hsc _ j' t ht htn hs1 hm1; exact (noPend hsc j' t ht htn hs1 hm1).elim
  · intro _ _ j' t hl; simp [NonceRec.serve] at hl
  · intro i j' hl
    by_cases hi : i = 0
    · subst hi; simp [NonceRec.serve] at hl
    · rw [serve_live_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
  · intro i j' hl
    by_cases hi : i = 0
    · subst hi; simp [NonceRec.serve] at hl
    · rw [serve_live_ne hi] at hl
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
  · exact fun e => e

section
variable {H : Bytes → Out} {E : Rho → Mat} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
theorem AttRel.expectedTag_eq {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) : expectedTag tS = expectedTag tL := by
  funext ch i w; simp only [expectedTag, hr.batch.key, hr.key]
end

theorem sum_three_responses (A : Mat) (n : NonceRec) (t : AttemptRec M) (ch : Fin 256 → ℤ) :
    responseAt A piece n t ch 0 + responseAt A piece n t ch 1 + responseAt A piece n t ch 2 =
      ∑ K, responseAt A piece n t ch K := by
  rw [Fin.sum_univ_three]

theorem update_dither_eq {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    update (fun K => dither (nS.X K)) (hid c nL.roles) (dither (nL.X (hid c nL.roles))) = fun K => dither (nL.X K) := by
  funext K
  by_cases hK : K = hid c nL.roles
  · subst hK; rw [update_self]
  · rw [update_of_ne hK, hn.XS K hK]

theorem step5_abort_one {st : State M} {roles : Roles} (h1 : ¬ c.At roles 1) :
    st.abort c roles 0 = st.endSession (roles 1) := if_neg h1

/-- **Step 5.** -/
theorem coupled_step5 (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (j : ℕ) (m0 : Option Msg4) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.step5 j m0)) u) (hostP H E c a s named (.inr (.step5 j m0)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
    exact Coupled.pure ⟨rfl, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  have hab := Inv.abort H E c a s piece (Inv.extra H E c a s piece h (book c a.2 piece (.step5 j m0) u.1 u.2)) nL.roles 0
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hr.message, ← hr.challenge, ← hr.topHeard, ← hr.sent4, ← hn.live, ← hn.spent, ← hn.g]
  have hstart : tL.message 0 ≠ none → tL.topHeard ≠ none → ∃ k w ψ', v.1.1.started j = some (k, w, ψ') := by
    intro e0 e1
    have hS : Started c nL tL := by
      unfold Started
      split_ifs with h2'
      · exact e0
      · exact hr.s2c (hr.topS h2' e1)
    obtain ⟨⟨k, w, ψ'⟩, e⟩ := Option.ne_none_iff_exists'.1 ((h.startedIff j tL nL htL hnL).2 hS)
    exact ⟨k, w, ψ', e⟩
  by_cases h2 : c.At nL.roles 2
  · simp only [received, h2, if_true]
    rcases hm0 : tL.message 0 with _ | msg
    · rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩ <;> ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    rcases hch : tL.challenge 0 with _ | ch
    · rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩ <;> ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    rcases hth : tL.topHeard with _ | hi
    · rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩ <;> ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    obtain ⟨k, w, ψ', hst⟩ := hstart (by rw [hm0]; simp) (by rw [hth]; simp)
    rw [hst]
    have h1 : ¬ c.At nL.roles 1 := at2_not1 c h2
    by_cases hg : ¬c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = true
    swap
    · have hls : ¬ (nL.live 0 = some j ∧ nL.spent 0 = true) := fun e => hg ⟨h1, e⟩
      by_cases hl : nL.live 0 = some j
      · have hs : ¬ nL.spent 0 = true := fun e => hls ⟨hl, e⟩
        rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩ <;>
          ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); simp only [hl, hs, h1]; (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
      · rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩ <;>
          ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); simp only [hl, h1]; (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    rcases m0 with _ | ⟨lo, psi, tag, u1, mask⟩
    · (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
      simp only [hg]
      (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
      exact Coupled.pure ⟨rfl, Inv.step5_after H E c a s piece h htL htS hnL hnS hnO hr hn hg _⟩
    · have hvn : responseAt a.2 named nS tS ch.2.2 1 = responseAt a.2 piece nL tL ch.2.2 1 :=
        responseAt_named c a piece named hpn hn hr.P ch.2.2 1 (by rw [hid_of_at c h2]; decide)
      by_cases hv : (psi, joinBits hi lo) = responseAt a.2 piece nL tL ch.2.2 1
      · obtain ⟨m', hm', hw, hch2⟩ := hr.chal 0 ch.1 ch.2 hch
        rw [hm0] at hm'; cases hm'
        obtain ⟨k2, w2, p2, oa, hst2, hoa, hop⟩ :=
          h.opening3 j tL nL htL hnL (at2_three c h2) (hr.c0s3 (by rw [hch]; simp))
        rw [hst] at hst2; cases hst2
        obtain ⟨t0, n0, oa', b1, b2, b3, b4, b5, b6⟩ := h.started j k w ψ' hst
        rw [htL] at b1; cases b1
        rw [hnL] at b2; cases b2
        rw [hoa] at b3; cases b3
        have hmsg : oa.msg = msg := by
          have := b4.msg; simp only [startMsg, if_pos h2, hm0, Option.some.injEq] at this; exact this.symm
        have hout := b4.out
        rw [hmsg] at hout
        have hc' : (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg)
            (w1Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)))).2 = ch.2.2 := by
          rw [hch2, hw]; rfl
        have e1 := congrArg (fun x => x.1.1) hout
        have e2 := congrArg (fun x => x.1.2) hout
        simp only at e1 e2
        have hview : oa.view = (ch.1, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
            ch.2.2 s, psiOf nL.X ch.2.2 s) := by
          rw [e1, settleVal_view]; simp only [hc', hw, trueW1]
        have hrel : oa.rel = if Passes (image a.2 s) ch.2.2 oa.view then
            some (dither (nL.X (hid c nL.roles)), tL.P (hid c nL.roles)) else none := by
          rw [e2, settleVal_rel, ← e1, hc']
        have hsumL : responseAt a.2 piece nL tL ch.2.2 0 + responseAt a.2 piece nL tL ch.2.2 1 +
            responseAt a.2 piece nL tL ch.2.2 2 = (psiOf nL.X ch.2.2 s,
              psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) := by
          rw [sum_three_responses, sum_responseAt a s piece hsum tL hn.gX]
        have hPeq : update tS.P (hid c nL.roles) (tL.P (hid c nL.roles)) = tL.P := by
          rw [hr.PJ]; exact hr.P_eq
        rw [hop, hrel, hview, b6, hview]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        try simp only [hv, hsumL, hr.expectedTag_eq, hvn, hg.2.1, hg.2.2, h1, eq_self_iff_true, implies_true, and_true, true_and, ne_eq, not_true_eq_false, not_false_eq_true, and_false, false_and, if_false, if_true]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hC : InRange hi lo ∧ MaskRange mask ∧ tag = expectedTag tL ch.2.2 1 (responseAt a.2 piece nL tL ch.2.2 1)
        swap
        · simp only [if_neg hC]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [if_pos hC]
        by_cases hP : Passes (image a.2 s) ch.2.2 (ch.1, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s, psiOf nL.X ch.2.2 s)
        swap
        · simp only [hP, if_false, false_and]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [hP, if_true, true_and, update_dither_eq c hn, hPeq]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hX : Exact8 nL.g (psiOf nL.X ch.2.2 s) (ditherSum (update (fun K => dither (nL.X K)) 1 u1))
        swap
        · simp only [if_neg hX]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [if_pos hX]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hF : LeadsBack a.2 (image a.2 s) ch (assemble a.2 (image a.2 s) nL.g ch (psiOf nL.X ch.2.2 s, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) (fun K => dither (nL.X K)) tL.P u1 mask) ∧ Whole ch.2.2 ∧ acceptsOf H E (PK.of a (image a.2 s)) msg (assemble a.2 (image a.2 s) nL.g ch (psiOf nL.X ch.2.2 s, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) (fun K => dither (nL.X K)) tL.P u1 mask)
        · simp only [if_pos hF]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, Inv.step5_after H E c a s piece h htL htS hnL hnS hnO hr hn hg _⟩
        · simp only [if_neg hF]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
      · (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        simp only [hg.2.1, hg.2.2, hv, h1, h2, hvn, ne_eq, not_false_eq_true, and_true, true_and, and_false, false_and,
          if_true, if_false, true_implies, imp_false]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        simp only [step5_abort_one c h1]
        have hend := Inv.endSession H E c a s piece
          (Inv.extra H E c a s piece h (book c a.2 piece (.step5 j (some (lo, psi, tag, u1, mask))) u.1 u.2)) (nL.roles 1)
        exact Coupled.pure ⟨rfl, hend⟩
  · simp only [received, h2, if_false]
    rcases hm0 : tL.message 0 with _ | msg
    · rcases hs4 : tL.sent4 with _ | _ | ⟨lo, psi, tag, u1, mask⟩ <;> rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
        ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    rcases hch : tL.challenge 0 with _ | ch
    · rcases hs4 : tL.sent4 with _ | _ | ⟨lo, psi, tag, u1, mask⟩ <;> rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
        ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    rcases hth : tL.topHeard with _ | hi
    · rcases hs4 : tL.sent4 with _ | _ | ⟨lo, psi, tag, u1, mask⟩ <;> rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
        ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    obtain ⟨k, w, ψ', hst⟩ := hstart (by rw [hm0]; simp) (by rw [hth]; simp)
    rw [hst]
    rcases hs4 : tL.sent4 with _ | _ | ⟨lo, psi, tag, u1, mask⟩
    · rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;> ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    · by_cases hg : ¬c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = true
      · rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
          ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2, hg]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]);
            exact Coupled.pure ⟨rfl, Inv.step5_after H E c a s piece h htL htS hnL hnS hnO hr hn hg _⟩)
      · rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
          ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2, hg]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
    · by_cases hg : ¬c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = true
      swap
      · rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩ <;>
          ((try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); (try simp only [h2, hg]); (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false]); exact Coupled.pure ⟨rfl, hab⟩)
      have h1 : ¬ c.At nL.roles 1 := hg.1
      obtain ⟨wc1, hc1⟩ : ∃ wc, tL.challenge 1 = some wc := Option.ne_none_iff_exists'.1 (hr.s4 (by rw [hs4]; simp))
      obtain ⟨m2, hs2⟩ : ∃ m2, tL.sent2 = some m2 := Option.ne_none_iff_exists'.1 (hr.topS h2 (by rw [hth]; simp))
      have h4v := hr.sent4v (lo, psi, tag, u1, mask) wc1.1 wc1.2 hs4 hc1
      have htop := hr.topv h2 hi m2 hth hs2
      obtain ⟨-, -, h2v⟩ := hr.sent2v m2 hs2
      have htop' := h2v wc1.1 wc1.2 hc1
      obtain ⟨m', hm', hw, hch2⟩ := hr.chal 0 ch.1 ch.2 hch
      rw [hm0] at hm'; cases hm'
      obtain ⟨m1, hm1, hw1, hch1⟩ := hr.chal 1 wc1.1 wc1.2 hc1
      have hsame := hr.same01 h1 (by rw [hc1]; simp)
      rw [hm1, hm0] at hsame; cases hsame
      have hwc : wc1.2 = ch.2 := by rw [hch1, hch2, hw1, hw]
      simp only [Prod.mk.injEq] at h4v
      obtain ⟨hlo, hpsi, htag4, hu4, hm4⟩ := h4v
      have hv : (psi, joinBits hi lo) = responseAt a.2 piece nL tL ch.2.2 1 := by
        rw [htop, htop', hlo, hpsi, hwc, joinBits_topBits]
      obtain ⟨oa, hoa, hop⟩ : ∃ oa, v.1.2.attempts[k]? = some oa ∧ v.1.1.opening j = some (oa.view.2.2, oa.rel) := by
        by_cases hat : AtThree c nL.roles
        · obtain ⟨k2, w2, p2, oa, hst2, hoa, hop⟩ := h.opening3 j tL nL htL hnL hat (hr.c0s3 (by rw [hch]; simp))
          rw [hst] at hst2; cases hst2; exact ⟨oa, hoa, hop⟩
        · obtain ⟨k2, w2, p2, oa, hst2, hoa, hop⟩ := h.opening4 j tL nL _ htL hnL hat hs4
          rw [hst] at hst2; cases hst2; exact ⟨oa, hoa, hop⟩
      rcases m0 with _ | ⟨lo0, psi0, tag0, u0, mask0⟩
      all_goals
        obtain ⟨t0, n0, oa', b1, b2, b3, b4, b5, b6⟩ := h.started j k w ψ' hst
        rw [htL] at b1; cases b1
        rw [hnL] at b2; cases b2
        rw [hoa] at b3; cases b3
        have hmsg : oa.msg = msg := by
          have := b4.msg; simp only [startMsg, if_neg h2, hm1, Option.some.injEq] at this; exact this.symm
        have hout := b4.out
        rw [hmsg] at hout
        have hc' : (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg)
            (w1Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)))).2 = ch.2.2 := by
          rw [hch2, hw]; rfl
        have e1 := congrArg (fun x => x.1.1) hout
        have e2 := congrArg (fun x => x.1.2) hout
        simp only at e1 e2
        have hview : oa.view = (ch.1, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
            ch.2.2 s, psiOf nL.X ch.2.2 s) := by
          rw [e1, settleVal_view]; simp only [hc', hw, trueW1]
        have hrel : oa.rel = if Passes (image a.2 s) ch.2.2 oa.view then
            some (dither (nL.X (hid c nL.roles)), tL.P (hid c nL.roles)) else none := by
          rw [e2, settleVal_rel, ← e1, hc']
        have hsumL : responseAt a.2 piece nL tL ch.2.2 0 + responseAt a.2 piece nL tL ch.2.2 1 +
            responseAt a.2 piece nL tL ch.2.2 2 = (psiOf nL.X ch.2.2 s,
              psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) := by
          rw [sum_three_responses, sum_responseAt a s piece hsum tL hn.gX]
        have hPeq : update tS.P (hid c nL.roles) (tL.P (hid c nL.roles)) = tL.P := by
          rw [hr.PJ]; exact hr.P_eq
        rw [hop, hrel, hview, b6, hview]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        try simp only [hv, hsumL, hr.expectedTag_eq, h2, false_implies, hg.2.1, hg.2.2, h1, eq_self_iff_true, implies_true, and_true, true_and, ne_eq, not_true_eq_false, not_false_eq_true, and_false, false_and, if_false, if_true]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hC : InRange hi lo ∧ MaskRange mask ∧ tag = expectedTag tL ch.2.2 1 (responseAt a.2 piece nL tL ch.2.2 1)
        swap
        · simp only [if_neg hC]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [if_pos hC]
        by_cases hP : Passes (image a.2 s) ch.2.2 (ch.1, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s, psiOf nL.X ch.2.2 s)
        swap
        · simp only [hP, if_false, false_and]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [hP, if_true, true_and, update_dither_eq c hn, hPeq]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hX : Exact8 nL.g (psiOf nL.X ch.2.2 s) (ditherSum (update (fun K => dither (nL.X K)) 1 u1))
        swap
        · simp only [if_neg hX]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
        simp only [if_pos hX]
        (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
        by_cases hF : LeadsBack a.2 (image a.2 s) ch (assemble a.2 (image a.2 s) nL.g ch (psiOf nL.X ch.2.2 s, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) (fun K => dither (nL.X K)) tL.P u1 mask) ∧ Whole ch.2.2 ∧ acceptsOf H E (PK.of a (image a.2 s)) msg (assemble a.2 (image a.2 s) nL.g ch (psiOf nL.X ch.2.2 s, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) ch.2.2 s) (fun K => dither (nL.X K)) tL.P u1 mask)
        · simp only [if_pos hF]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, Inv.step5_after H E c a s piece h htL htS hnL hnS hnO hr hn hg _⟩
        · simp only [if_neg hF]
          (try simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, if_true, ite_true, ite_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq, lift, via_pure, via_bind, false_and, and_false, true_and, and_true, not_false_eq_true, not_true_eq_false, Option.map_some, Option.map_none, true_implies, imp_false])
          exact Coupled.pure ⟨rfl, hab⟩
end Nunatak.Protocol
