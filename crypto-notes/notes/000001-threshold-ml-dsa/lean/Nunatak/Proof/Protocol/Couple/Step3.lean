import Nunatak.Proof.Protocol.Couple.Step2
/-! # Step 3: the first signer takes the second signer's message -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

/-- The relation after the first signer closes an attempt at step 3: it records the close and frees its slot. -/
theorem Inv.close0 {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS nL' nS' : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default))
    (hroles : nL'.roles = nL.roles) (hX : nL'.X = nL.X) (hg : nL'.g = nL.g)
    (hl : nL'.live = update nL.live 0 none) (hsp0 : nL.spent 0 = true → nL'.spent 0 = true)
    (hnr : NonceRel c nL' nS' nO) (hlive : nL.live 0 = some j)
    (hm1 : ¬ SignerCorrupt c nL.roles → tL.message 1 ≠ none) (e' : Extra M) :
    Inv H E c a s piece (u.1.put j { tL with closed := true } nL' [], e')
      ((⟨v.1.1.st.put j { tS with closed := true } nS' [], v.1.1.started, v.1.1.opening, v.1.1.count⟩, v.1.2), v.2) := by
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
  have l0 : nL'.live 0 = none := by rw [hl, update_self]
  have l1 : nL'.live 1 = nL.live 1 := by rw [hl, update_of_ne (by decide)]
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
  · exact hroles
  · exact hX
  · exact hg
  · exact { hr.renonce H E c a s piece hroles hX hg hsp0 with closed := rfl }
  · exact hnr
  · intro k w p hst
    obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w p hst
    rw [htL] at b1; cases b1
    rw [hnL] at b2; cases b2
    have b4' := b4.renonce H E c a s hroles hX
    exact ⟨oa, b3, ⟨b4'.nonce, b4'.msg, b4'.X, b4'.P, b4'.out, b4'.stops⟩, b5, b6⟩
  · rw [started_renonce c hroles]; exact h.startedIff j tL nL htL hnL
  · intro hat hs3
    exact h.opening3 j tL nL htL hnL (by simp only [AtThree, hroles] at hat ⊢; exact hat) hs3
  · intro o hat hs4
    exact h.opening4 j tL nL o htL hnL (by simp only [AtThree, hroles] at hat ⊢; exact hat) hs4
  · intro _ j' hl'; rw [l0] at hl'; cases hl'
  · intro hc j' hl'; rw [l1] at hl'; exact h.last1 _ nL nO j' hnL hnO (hroles ▸ hc) hl'
  · intro _ j' t hl'; rw [l0] at hl'; cases hl'
  · intro hsc j' t ht htn hst hm
    exfalso
    have hsc' : ¬ SignerCorrupt c nL.roles := by simp only [SignerCorrupt, hroles] at hsc ⊢; exact hsc
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; exact hm1 hsc' hm
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
      rcases h.pending _ nL j' t hnL hsc' ht htn hst hm with e | ⟨-, e⟩
      · rw [hlive] at e; cases e; exact hjj rfl
      · rw [hlive] at e; cases e
  · intro hsc hat j' t ht htn hst hm
    have hsc' : ¬ SignerCorrupt c nL.roles := by simp only [SignerCorrupt, hroles] at hsc ⊢; exact hsc
    have hat' : AtThree c nL.roles := by simp only [AtThree, hroles] at hat ⊢; exact hat
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; exact absurd hm (hm1 hsc')
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
      exact h.pendingO _ nL nO j' t hnL hnO hsc' hat' ht htn hst hm
  · intro _ _ j' t hl'; rw [l0] at hl'; cases hl'
  · intro i j' hl'
    by_cases hi : i = 0
    · subst hi; rw [l0] at hl'; cases hl'
    · rw [hl, update_of_ne hi] at hl'; exact h.liveLt _ nL i j' hnL hl'
  · intro i j' hl'
    by_cases hi : i = 0
    · subst hi; rw [l0] at hl'; cases hl'
    · rw [hl, update_of_ne hi] at hl'
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl'
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
  · exact hsp0

theorem NonceRel.serve0 {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    NonceRel c (nL.serve 0 none) (nS.serve 0 none) nO :=
  ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, hn.live], hn.spent, hn.J, hn.X, hn.XS, hn.ospent⟩

theorem NonceRel.spend0serve0 {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    NonceRel c ((nL.spend 0).serve 0 none) ((nS.spend 0).serve 0 none) nO := by
  refine ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, NonceRec.spend, hn.live],
    by simp only [NonceRec.serve, NonceRec.spend, hn.spent], hn.J, hn.X, hn.XS, fun e => ?_⟩
  have := hn.ospent e
  show (if AtThree c nL.roles then update nL.spent 0 true 0 = true else update nL.spent 0 true 1 = true)
  split_ifs at this ⊢ with hat
  · rw [update_self]
  · rw [update_of_ne (by decide)]; exact this

theorem NonceRel.spend0 {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    NonceRel c (nL.spend 0) (nS.spend 0) nO := by
  refine ⟨hn.roles, hn.g, hn.gX, hn.live, by simp only [NonceRec.spend, hn.spent], hn.J, hn.X, hn.XS, fun e => ?_⟩
  have := hn.ospent e
  show (if AtThree c nL.roles then update nL.spent 0 true 0 = true else update nL.spent 0 true 1 = true)
  split_ifs at this ⊢ with hat
  · rw [update_self]
  · rw [update_of_ne (by decide)]; exact this

section
variable {H : Bytes → Out} {E : Rho → Mat} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
theorem AttRel.proverTagS {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) (ch : Fin 256 → ℤ) (i : Signer) (hi : pieceOf i ≠ hid c nL.roles) :
    proverTag tS ch i = proverTag tL ch i := by
  unfold proverTag; rw [← hr.tagS i hi, ← hr.batch.keyTag i (by rw [hr.broles]; exact hi)]
theorem AttRel.expectedTagS {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) (ch : Fin 256 → ℤ) (i : Signer) (v : ModPair) :
    expectedTag tS ch i v = expectedTag tL ch i v := by
  unfold expectedTag; rw [← hr.batch.key, ← hr.key]
end

theorem settleVal_relSig (A : Mat) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    (settleVal H E A s J X P mu).1.2.isSome = (settleVal H E A s J X P mu).2.isSome := by
  simp only [settleVal, settle, outcome, challengeOf_eq, pw_pure_bind, valOf_pure]
  split_ifs <;> rfl

theorem serve0_none_live (n : NonceRec) : (n.serve 0 none).live = update n.live 0 none := rfl
theorem spend0_serve0_live (n : NonceRec) : ((n.spend 0).serve 0 none).live = update n.live 0 none := rfl

/-- While the first signer serves attempt `j` on its nonce and the second signer has answered it, no attempt on the nonce
waits for the second signer's answer. -/
theorem no_pending {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL : AttemptRec M} {nL : NonceRec}
    (htL : u.1.attempts[j]? = some tL) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hsc : ¬ SignerCorrupt c nL.roles) (hl : nL.live 0 = some j) (hm1 : tL.message 1 ≠ none)
    {j' : ℕ} {t t' : AttemptRec M} (ht : (u.1.attempts.set j t')[j']? = some t) (hmt : t'.message 1 = tL.message 1)
    (htn : t.nonce = tL.nonce) (hs1 : t.sent1 ≠ none) (hm : t.message 1 = none) : False := by
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
  by_cases hjj : j' = j
  · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; exact hm1 (by rw [← hmt]; exact hm)
  · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
    rcases h.pending _ nL j' t hnL hsc ht htn hs1 hm with e | ⟨-, e⟩
    · rw [hl] at e; cases e; exact hjj rfl
    · rw [hl] at e; cases e

private theorem abort_attempts_length (st : State M) (roles : Roles) (i : Signer) :
    (st.abort c roles i).attempts.length = st.attempts.length := by unfold State.abort; split <;> rfl

/-- **Step 3.** -/
theorem coupled_step3 (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (j : ℕ) (m2 : Msg2 M) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.step3 j m2)) u) (hostP H E c a s named (.inr (.step3 j m2)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    exact Coupled.pure ⟨rfl, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hr.message, ← hn.spent, ← hn.live, ← hr.sent2]
  -- an abort of the first signer, in both
  have habort : ∀ e', Inv H E c a s piece (u.1.abort c nL.roles 0, e')
      (({ v.1.1 with st := v.1.1.st.abort c nL.roles 0 }, v.1.2), v.2) := fun e' =>
    Inv.abort H E c a s piece (Inv.extra H E c a s piece h e') nL.roles 0
  by_cases hfr : c.At nL.roles 2 ∧ tL.message 0 ≠ none ∧ nL.live 0 = some j ∧ nL.spent 0 = false ∧ m2.1 ≠ tL.eta 1
  · -- a false value of a corrupt second signer: refused in both
    rw [if_pos hfr]
    simp only [Option.map_some]
    obtain ⟨msg, hmsg⟩ := Option.ne_none_iff_exists'.1 hfr.2.1
    have hSt : v.1.1.started j ≠ none := (h.startedIff j tL nL htL hnL).2 (by simp [Started, hfr.1, hmsg])
    obtain ⟨⟨k, w1, psi'⟩, hst⟩ := Option.ne_none_iff_exists'.1 hSt
    rw [received_some hfr.1, hmsg, hst]
    simp only
    have hg : ¬ c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = false := ⟨at2_not1 c hfr.1, hfr.2.2.1, hfr.2.2.2.1⟩
    have he1 : tS.eta 1 = tL.eta 1 := (hr.eta 1 (Or.inl (by rw [hid_of_at c hfr.1]; decide))).symm
    rw [if_pos hg, he1, if_neg (fun e => hfr.2.2.2.2 e.2)]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    simp only [State.abort, roleOf, Fin.succ_zero_eq_one, hg.1, if_false]
    refine Coupled.pure ⟨rfl, ?_⟩
    convert Inv.endSession H E c a s piece (Inv.extra H E c a s piece h (book c a.2 piece (.step3 j m2) u.1 u.2))
      (nL.roles 1) using 2
  rw [if_neg hfr]
  cases hmr : received (c.At nL.roles 2) m2 tL.sent2 with
  | none =>
    simp only [hmr]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    refine Coupled.pure ⟨rfl, ?_⟩
    convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
  | some m =>
  cases hmsg : tL.message 0 with
  | none =>
    simp only [hmr, hmsg]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    refine Coupled.pure ⟨rfl, ?_⟩
    convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
  | some msg =>
  by_cases hg : ¬ c.At nL.roles 1 ∧ nL.live 0 = some j ∧ nL.spent 0 = false
  swap
  · simp only [hmr, hmsg, if_neg hg]
    cases hst : v.1.1.started j with
    | none =>
      simp only; simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      refine Coupled.pure ⟨rfl, ?_⟩
      convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
    | some x =>
      obtain ⟨k, w1, psi'⟩ := x
      simp only [if_neg hg]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      refine Coupled.pure ⟨rfl, ?_⟩
      convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
  -- the slot is live: the attempt has started online
  have hs2 : ¬ c.At nL.roles 2 → tL.sent2 = some m := fun h2 => by rw [received_of_not h2] at hmr; exact hmr
  have hc1 : ¬ c.At nL.roles 2 → tL.challenge 1 ≠ none := fun h2 => hr.s2c (by rw [hs2 h2]; simp)
  have hSt : v.1.1.started j ≠ none := (h.startedIff j tL nL htL hnL).2 (by
    by_cases h2 : c.At nL.roles 2
    · simp [Started, h2, hmsg]
    · simp only [Started, if_neg h2]; exact hc1 h2)
  obtain ⟨⟨k, w1, psi'⟩, hst⟩ := Option.ne_none_iff_exists'.1 hSt
  obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w1 psi' hst
  rw [htL] at b1; cases b1
  rw [hnL] at b2; cases b2
  have hom : oa.msg = msg := by
    have := b4.msg
    by_cases h2 : c.At nL.roles 2
    · simp only [startMsg, if_pos h2, hmsg, Option.some.injEq] at this; exact this.symm
    · simp only [startMsg, if_neg h2] at this
      rw [hr.same01 hg.1 (hc1 h2), hmsg, Option.some.injEq] at this; exact this.symm
  have hm1 : m.1 = tL.eta 1 := by
    by_cases h2 : c.At nL.roles 2
    · rw [received_some h2] at hmr; cases hmr
      exact not_not.1 fun e => hfr ⟨h2, by rw [hmsg]; simp, hg.2.1, hg.2.2, e⟩
    · exact (hr.sent2v m (hs2 h2)).1
  have he1 : tS.eta 1 = tL.eta 1 := by
    by_cases h2 : c.At nL.roles 2
    · exact (hr.eta 1 (Or.inl (by rw [hid_of_at c h2]; decide))).symm
    · exact (hr.eta 1 (Or.inr fun e => e.elim hg.1 h2)).symm
  simp only [hmr, hmsg, hst, if_pos hg, he1, hm1, and_true]
  by_cases htag : m.2.1 = M.tag (tL.key 1).2.2 (tL.eta 1)
  swap
  · rw [if_neg htag, if_neg (show ¬ (m.2.1 = M.tag (tS.key 1).2.2 (tL.eta 1)) by rw [← hr.key]; exact htag)]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    refine Coupled.pure ⟨rfl, ?_⟩
    convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
  rw [if_pos htag, if_pos (show m.2.1 = M.tag (tS.key 1).2.2 (tL.eta 1) by rw [← hr.key]; exact htag)]
  have hw : tL.maskedW1 - tL.eta 0 - tL.eta 1 = trueW1 a.2 nL tL := by rw [hr.masked]; abel
  have hout := b4.out
  rw [hom] at hout
  have hw1 : w1 = trueW1 a.2 nL tL := by
    rw [b5, ← settleVal_w1 H E a s (hid c nL.roles) (muOf H E (PK.of a (image a.2 s)) msg), ← hout]
  have hpsi : psi' = psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
      (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg) (trueW1 a.2 nL tL)).2 s := by
    rw [b6, show oa.view = (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P (muOf H E (PK.of a (image a.2 s)) msg)).1.1
      from congrArg (fun x => x.1.1) hout, settleVal_view]; rfl
  simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
  simp only [via_pure, lift]
  simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
  rw [hw, hw1, hpsi]
  have hv := complete_true_snd c a s piece named hpn hsum hn hr.P
    (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0
  rw [hv 0, hv 2]
  by_cases hpass : EarlyRule.opens (Common.image a.2 s)
      (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 (trueW1 a.2 nL tL)
      ((responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0).2 +
        (responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 2).2)
      m.2.2
  swap
  · rw [if_neg hpass, if_neg hpass]
    by_cases hdr : EarlyRule.drops m.2.2
    · rw [if_pos hdr, if_pos hdr]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      refine Coupled.pure ⟨rfl, ?_⟩
      convert habort (book c a.2 piece (.step3 j m2) u.1 u.2) using 2
    · rw [if_neg hdr, if_neg hdr]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      refine Coupled.pure ⟨rfl, ?_⟩
      convert Inv.close0 H E c a s piece h (nL' := nL.serve 0 none) (nS' := nS.serve 0 none)
        htL htS hnL hnS hnO hr rfl rfl rfl rfl (fun e => e) (hn.serve0 c) hg.2.1
        (fun hsc => by
          have h2 : ¬ c.At nL.roles 2 := fun e => hsc (Or.inr e)
          obtain ⟨wc, hwc⟩ := Option.ne_none_iff_exists'.1 (hc1 h2)
          obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 hwc
          rw [hm']; simp) _ using 2
      rw [hr.message, hr.sent2]
  rw [if_pos hpass, if_pos hpass]
  simp only [logEntry, digest_eq, settle_eq, pw_pure_bind, lawW_bind, lawW_pure, PMF.pure_bind]
  have hm1' : ¬ SignerCorrupt c nL.roles → tL.message 1 ≠ none := fun hsc => by
    have h2 : ¬ c.At nL.roles 2 := fun e => hsc (Or.inr e)
    obtain ⟨wc, hwc⟩ := Option.ne_none_iff_exists'.1 (hc1 h2)
    obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 hwc
    rw [hm']; simp
  by_cases hd2 : c.role nL.roles = 2
  swap
  · rw [if_neg hd2, if_pos hd2]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    have hv0 : complete (lackedBy (c.role nL.roles)) (responseAt a.2 named nS tS
        (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2)
        (0, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
          (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 s) 0 =
        responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 := by
      have hJ : (0 : Piece) ≠ lackedBy (c.role nL.roles) := by
        revert hd2; generalize c.role nL.roles = r; revert r; decide
      simp only [complete, update_of_ne hJ]
      exact responseAt_named c a piece named hpn hn hr.P _ 0 hJ
    rw [hv0]
    have ht0 : simulatedTag c nS tS
        (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0
          (responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0) =
        proverTag tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 := by
      by_cases hd : c.role nL.roles = 0
      · simp only [simulatedTag, ← hn.roles, hd, if_true]
        exact hr.proverTagS _ 0 (by rw [hid, hd]; decide)
      · have h0 : ¬ c.At nL.roles 0 := fun e => hd e.2
        simp only [simulatedTag, ← hn.roles, if_neg hd]
        rw [hr.expectedTagS]
        exact (proverTag_eq tL _ 0 _ _ _ (hr.tagL h0 0) (hr.keyTagL h0 0)).symm
    rw [ht0]
    have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    refine Coupled.pure ⟨rfl, ?_⟩
    dsimp only
    refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) (nO' := nO)
      { h with } htL htS hnL hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact hr.nonce.symm
    · rfl
    · exact hnO
    · exact fun _ _ => rfl
    · exact fun _ _ ho => ho
    · exact fun _ _ => rfl
    · exact fun j' hj' => update_of_ne hj' _ _
    · exact h.count
    · exact h.stopped
    · simpa using h.log1
    · simpa using h.log2
    · rfl
    · rfl
    · rfl
    · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
        message := rfl
        challenge := by show update tL.challenge 0 _ = update tS.challenge 0 _; rw [hr.challenge]
        topHeard := rfl
        sent2 := rfl
        sent3 := rfl
        chal := fun i w ch' hci => by
          by_cases hi : i = 0
          · subst hi
            have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨msg, hmsg, rfl, rfl⟩
          · have e : tL.challenge i = some (w, ch') := by
              have := hci; simp only [update_of_ne hi] at this; exact this
            exact hr.chal i w ch' e
        s3 := fun _ => by show update tL.challenge 0 _ 0 ≠ none; simp
        s34 := fun _ _ => by simp
        s23 := fun h2 _ => by show tL.sent2 ≠ none; rw [hs2 h2]; simp
        topS := fun h2 _ => by show tL.sent2 ≠ none; rw [hs2 h2]; simp
        c0s3 := fun _ => by simp
        topv := fun h2 hi m' hth hs => by
          have e1 : m.2.2 = hi := Option.some.inj hth
          have e2 : m = m' := Option.some.inj ((hs2 h2).symm.trans hs)
          rw [← e1, e2]
        sent3v := fun m'' w ch' hs hci => by
          have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have e2 := Option.some.inj hs
          subst e2
          constructor
          · show responseAt a.2 piece nL tL _ 0 = responseAt a.2 piece (nL.spend 0) tL _ 0
            rw [responseAt_renonce piece tL _ 0 (n := nL) (n' := nL.spend 0) rfl rfl rfl]
          · rfl
        sp3 := fun _ => by show update nL.spent 0 true 0 = true; rw [update_self] }
    · exact hn.spend0 c
    · intro k' w p hst'
      obtain ⟨t0, n0, oa', a1, a2, a3, a4, a5, a6⟩ := h.started j k' w p hst'
      rw [htL] at a1; cases a1
      rw [hnL] at a2; cases a2
      exact ⟨oa', a3, ⟨a4.nonce, a4.msg, a4.X, a4.P, a4.out, a4.stops⟩, a5, a6⟩
    · have := h.startedIff j tL nL htL hnL
      simp only [Started] at this ⊢
      rw [update_of_ne (show (1 : Signer) ≠ 0 by decide)]; exact this
    · intro hat; exact absurd hat hd2
    · intro o _ hs4
      exfalso
      have := hr.sp3 (hr.s34 hg.1 (by show tL.sent4 ≠ none; rw [hs4]; simp))
      rw [hg.2.2] at this; cases this
    · intro h2 j' hl; exact h.last2 _ nL nO j' hnL hnO h2 hl
    · intro h2 j' hl; exact h.last1 _ nL nO j' hnL hnO h2 hl
    · intro hsc j' t hl ht hs2'
      by_cases hjj : j' = j
      · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
        exact h.last0 _ nL nO j' tL hnL hnO hsc hl htL hs2'
      · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.last0 _ nL nO j' t hnL hnO hsc hl ht hs2'
    · intro hsc j' t ht htn hs1 hm
      exact (no_pending H E c a s piece h htL hnL hsc hg.2.1 (hm1' hsc) ht rfl htn hs1 hm).elim
    · intro hsc _ j' t ht htn hs1 hm
      exact (no_pending H E c a s piece h htL hnL hsc hg.2.1 (hm1' hsc) ht rfl htn hs1 hm).elim
    · intro hsc _ j' t hl ht
      change nL.live 0 = some j' at hl
      rw [hg.2.1] at hl; cases hl
      rw [List.getElem?_set_self hj0] at ht; cases ht
      have h2 : ¬ c.At nL.roles 2 := fun e => hsc (Or.inr e)
      obtain ⟨wc, hwc⟩ := Option.ne_none_iff_exists'.1 (hc1 h2)
      obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 hwc
      show tL.message 1 ≠ none; rw [hm']; simp
    · intro i j' hl; exact h.liveLt _ nL i j' hnL hl
    · intro i j' hl
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
    · exact fun _ => by show update nL.spent 0 true 0 = true; rw [update_self]
  · rw [if_pos hd2, if_neg (not_not.2 hd2)]
    have hspO : nO.spent = false := by
      cases e : nO.spent
      · rfl
      · have := hn.ospent e
        rw [if_pos (show AtThree c nL.roles from hd2), hg.2.2] at this; cases this
    have hlast : nO.last = some k := by
      by_cases h2 : c.At nL.roles 2
      · obtain ⟨k', w', p', hs', hl'⟩ := h.last2 _ nL nO j hnL hnO h2 hg.2.1
        rw [hst] at hs'; cases hs'; exact hl'
      · have hsc : ¬ SignerCorrupt c nL.roles := fun e => e.elim hg.1 h2
        obtain ⟨k', w', p', hs', hl'⟩ := h.last0 _ nL nO j tL hnL hnO hsc hg.2.1 htL (by rw [hs2 h2]; simp)
        rw [hst] at hs'; cases hs'; exact hl'
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    simp only [b3, b4.nonce, hnO, hspO, hlast, and_self, if_true, decide_true]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    have hpsi0 : oa.view.2.2 = psiOf nL.X (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg)
        (trueW1 a.2 nL tL)).2 s := by
      rw [show oa.view = (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P
        (muOf H E (PK.of a (Common.image a.2 s)) msg)).1.1 from congrArg (fun x => x.1.1) hout, settleVal_view]; rfl
    rw [hpsi0, complete_true c a s piece named hpn hsum hn hr.P]
    have h0 : ¬ c.At nL.roles 0 := fun e => three_not0 c hd2 e.2
    have htag0 : ∀ v0, simulatedTag c nS tS
        (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 v0 =
        expectedTag tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 v0 := fun v0 => by
      simp only [simulatedTag, ← hn.roles, if_neg (three_not0 c hd2)]
      exact hr.expectedTagS _ 0 v0
    have hp : proverTag tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 =
        expectedTag tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0
          (responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0) :=
      proverTag_eq tL _ 0 _ _ _ (hr.tagL h0 0) (hr.keyTagL h0 0)
    rw [htag0, ← hp]
    have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    have hn0 : tL.nonce < v.1.2.nonces.length := (List.getElem?_eq_some_iff.1 hnO).1
    have hrs : oa.rel.isSome = (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P
        (muOf H E (PK.of a (Common.image a.2 s)) msg)).2.isSome := by
      rw [← settleVal_relSig, ← hout]
    have hsig : oa.sig = (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P
        (muOf H E (PK.of a (Common.image a.2 s)) msg)).2 := by rw [← hout]
    refine Coupled.pure ⟨rfl, ?_⟩
    dsimp only
    refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2)
      (nO' := ⟨nO.J, nO.X, true, some k⟩) { h with } htL htS hnL hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact hr.nonce.symm
    · simp
    · exact List.getElem?_set_self hn0
    · exact fun k hk => List.getElem?_set_ne (Ne.symm hk)
    · exact fun _ _ ho => ho
    · exact fun _ _ => rfl
    · exact fun j' hj' => update_of_ne hj' _ _
    · exact h.count
    · rw [h.stopped, b4.stops]; rfl
    · intro m' hm'
      simp only [List.map_append, List.mem_append] at hm' ⊢
      rcases hm' with hm' | hm'
      · left
        by_cases hr0 : oa.rel.isSome = true
        · rw [if_pos hr0] at hm'
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm'
          subst hm'
          rw [hrs] at hr0
          obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hr0
          rw [hom, hσ]; simp
        · rw [if_neg hr0] at hm'; simp at hm'
      · right; exact h.log1 m' hm'
    · intro m' σ hm'
      simp only [List.mem_append] at hm' ⊢
      rcases hm' with hm' | hm'
      · left
        by_cases hr0 : oa.rel.isSome = true
        · rw [if_pos hr0] at hm'
          simp only [List.mem_singleton, Prod.mk.injEq] at hm'
          obtain ⟨rfl, e2⟩ := hm'
          rw [hsig] at e2
          rw [hom, ← e2]; simp
        · rw [if_neg hr0] at hm'; simp at hm'
      · right; exact h.log2 m' σ hm'
    · rfl
    · rfl
    · rfl
    · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
        message := rfl
        challenge := by show update tL.challenge 0 _ = update tS.challenge 0 _; rw [hr.challenge]
        topHeard := rfl
        sent2 := rfl
        sent3 := rfl
        chal := fun i w ch' hci => by
          by_cases hi : i = 0
          · subst hi
            have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨msg, hmsg, rfl, rfl⟩
          · have e : tL.challenge i = some (w, ch') := by
              have := hci; simp only [update_of_ne hi] at this; exact this
            exact hr.chal i w ch' e
        s3 := fun _ => by show update tL.challenge 0 _ 0 ≠ none; simp
        s34 := fun _ _ => by simp
        s23 := fun h2 _ => by show tL.sent2 ≠ none; rw [hs2 h2]; simp
        topS := fun h2 _ => by show tL.sent2 ≠ none; rw [hs2 h2]; simp
        c0s3 := fun _ => by simp
        topv := fun h2 hi m' hth hs => by
          have e1 : m.2.2 = hi := Option.some.inj hth
          have e2 : m = m' := Option.some.inj ((hs2 h2).symm.trans hs)
          rw [← e1, e2]
        sent3v := fun m'' w ch' hs hci => by
          have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have e2 := Option.some.inj hs
          subst e2
          constructor
          · show responseAt a.2 piece nL tL _ 0 = responseAt a.2 piece (nL.spend 0) tL _ 0
            rw [responseAt_renonce piece tL _ 0 (n := nL) (n' := nL.spend 0) rfl rfl rfl]
          · rfl
        sp3 := fun _ => by show update nL.spent 0 true 0 = true; rw [update_self] }
    · exact ⟨hn.roles, hn.g, hn.gX, hn.live, by simp only [NonceRec.spend, hn.spent], hn.J, hn.X, hn.XS, fun _ => by
        show (if AtThree c nL.roles then update nL.spent 0 true 0 = true else update nL.spent 0 true 1 = true)
        rw [if_pos (show AtThree c nL.roles from hd2), update_self]⟩
    · intro k' w p hst'
      obtain ⟨t0, n0, oa', a1, a2, a3, a4, a5, a6⟩ := h.started j k' w p hst'
      rw [htL] at a1; cases a1
      rw [hnL] at a2; cases a2
      exact ⟨oa', a3, ⟨a4.nonce, a4.msg, a4.X, a4.P, a4.out, a4.stops⟩, a5, a6⟩
    · have := h.startedIff j tL nL htL hnL
      simp only [Started] at this ⊢
      rw [update_of_ne (show (1 : Signer) ≠ 0 by decide)]; exact this
    · intro _ _; exact ⟨k, w1, psi', oa, hst, b3, by rw [update_self, hpsi0]⟩
    · intro o hat; exact absurd hd2 hat
    · intro h2 j' hl
      obtain ⟨k', w', p', hs', hl'⟩ := h.last2 _ nL nO j' hnL hnO h2 hl
      rw [hlast] at hl'; exact ⟨k', w', p', hs', hl'⟩
    · intro h2 j' hl
      obtain ⟨k', w', p', hs', hl'⟩ := h.last1 _ nL nO j' hnL hnO h2 hl
      rw [hlast] at hl'; exact ⟨k', w', p', hs', hl'⟩
    · intro hsc j' t hl ht hs2'
      have hl' : nL.live 0 = some j' := hl
      rw [hg.2.1] at hl'; cases hl'
      exact ⟨k, w1, psi', hst, rfl⟩
    · intro hsc j' t ht htn hs1 hm
      exact (no_pending H E c a s piece h htL hnL hsc hg.2.1 (hm1' hsc) ht rfl htn hs1 hm).elim
    · intro hsc _ j' t ht htn hs1 hm
      exact (no_pending H E c a s piece h htL hnL hsc hg.2.1 (hm1' hsc) ht rfl htn hs1 hm).elim
    · intro hsc _ j' t hl ht
      change nL.live 0 = some j' at hl
      rw [hg.2.1] at hl; cases hl
      rw [List.getElem?_set_self hj0] at ht; cases ht
      have h2 : ¬ c.At nL.roles 2 := fun e => hsc (Or.inr e)
      obtain ⟨wc, hwc⟩ := Option.ne_none_iff_exists'.1 (hc1 h2)
      obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 hwc
      show tL.message 1 ≠ none; rw [hm']; simp
    · intro i j' hl; exact h.liveLt _ nL i j' hnL hl
    · intro i j' hl
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
    · exact fun _ => by show update nL.spent 0 true 0 = true; rw [update_self]
end Nunatak.Protocol
