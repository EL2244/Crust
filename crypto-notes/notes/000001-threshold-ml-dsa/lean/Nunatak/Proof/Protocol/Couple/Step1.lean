import Nunatak.Proof.Protocol.Couple.StepBase
/-! # Step 1: the first signer takes a message -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

section
variable {H : Bytes → Out} {E : Rho → Mat} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
theorem AttRel.P_eq {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece} (hr : AttRel H E c a s piece nL tL tS p) :
    update tS.P (hid c nL.roles) p = tL.P := by
  funext K
  by_cases hK : K = hid c nL.roles
  · subst hK; rw [update_self, hr.PJ]
  · rw [update_of_ne hK, hr.P K hK]

theorem AttRel.eta0 {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece} (hr : AttRel H E c a s piece nL tL tS p) :
    tL.eta 0 = tL.maskedW1 - trueW1 a.2 nL tL - tL.eta 1 := by rw [hr.masked]; abel

theorem AttRel.eta1 {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece} (hr : AttRel H E c a s piece nL tL tS p) :
    tL.eta 1 = tL.maskedW1 - trueW1 a.2 nL tL - tL.eta 0 := by rw [hr.masked]; abel

theorem AttRel.etaTag {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece} (hr : AttRel H E c a s piece nL tL tS p)
    (h0 : ¬ c.At nL.roles 0) (i : Signer) : (tL.tag i).2.2 = M.tag (tL.key i).2.2 (tL.eta i) := by
  rw [hr.tagL h0 i]; rfl

end

theorem settleVal_w1 {nL : NonceRec} {tL : AttemptRec M} (J : Piece) (mu : Bytes) :
    (settleVal H E a.2 s J nL.X tL.P mu).1.1.1 = trueW1 a.2 nL tL := by
  rw [settleVal_view]; rfl

theorem at2_not0 {roles : Roles} (h2 : c.At roles 2) : ¬ c.At roles 0 := fun h0 => absurd (h0.2.symm.trans h2.2) (by decide)
theorem at2_not1 {roles : Roles} (h2 : c.At roles 2) : ¬ c.At roles 1 := fun h1 => absurd (h1.2.symm.trans h2.2) (by decide)
theorem at1_not0 {roles : Roles} (h1 : c.At roles 1) : ¬ c.At roles 0 := fun h0 => absurd (h0.2.symm.trans h1.2) (by decide)
theorem at1_not2 {roles : Roles} (h1 : c.At roles 1) : ¬ c.At roles 2 := fun h2 => absurd (h1.2.symm.trans h2.2) (by decide)
theorem at2_three {roles : Roles} (h2 : c.At roles 2) : AtThree c roles := h2.2
theorem three_not1 {roles : Roles} (h : AtThree c roles) : ¬ c.At roles 1 := fun e => absurd (e.2.symm.trans h) (by decide)
theorem three_not0 {roles : Roles} (h : AtThree c roles) : c.role roles ≠ 0 := by rw [show c.role roles = 2 from h]; decide

theorem serve_live_eq {n : NonceRec} {i : Signer} {j j' : ℕ} (h : (n.serve i (some j)).live i = some j') : j' = j := by
  simp [NonceRec.serve] at h; exact h.symm
theorem serve_live_ne {n : NonceRec} {i i' : Signer} {x : Option ℕ} (h : i' ≠ i) : (n.serve i x).live i' = n.live i' := by
  simp [NonceRec.serve, update_of_ne h]

/-- **Step 1.** -/
theorem coupled_step1 (j : ℕ) (msg : Bytes) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.step1 j msg)) u) (hostP H E c a s named (.inr (.step1 j msg)) v) := by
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
  rw [← hn.roles, ← hr.message, ← hn.spent, ← hn.live]
  split_ifs with hg h2
  · -- the second signer is corrupt: the attempt starts online
    have hsp : nO.spent = false := by
      cases e : nO.spent
      · rfl
      · have := hn.ospent e
        rw [if_pos (at2_three c h2), hg.2.2.1] at this; cases this
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    simp only [← hr.nonce, hnO, hsp, Bool.false_eq_true, if_false]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    rw [hn.J, hn.X, hr.P_eq, settleVal_w1]
    have e1 : tS.maskedW1 = tL.maskedW1 := (hr.maskedS (Or.inr h2)).symm
    have e2 : tS.eta 1 = tL.eta 1 := (hr.eta 1 (Or.inl (by rw [hid_of_at c h2]; decide))).symm
    have e3 : tS.key = tL.key := hr.key.symm
    have hout : (tS.maskedW1 - trueW1 a.2 nL tL - tS.eta 1,
        M.tag (tS.key 0).2.2 (tS.maskedW1 - trueW1 a.2 nL tL - tS.eta 1)) = (tL.eta 0, (tL.tag 0).2.2) := by
      rw [e1, e2, e3, ← hr.eta0, hr.etaTag (at2_not0 c h2) 0]
    rw [hout]
    have hlen : v.1.2.attempts.length = v.1.1.count := h.count.symm
    have hn0 : tL.nonce < v.1.2.nonces.length := (List.getElem?_eq_some_iff.1 hnO).1
    have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    have hsj : v.1.1.started j = none := by
      by_contra hne
      have := (h.startedIff j tL nL htL hnL).1 hne
      simp only [Started, if_pos h2] at this; exact this hg.2.1
    refine Coupled.pure ⟨rfl, ?_⟩
    dsimp only
    refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2)
      (nO' := ⟨hid c nL.roles, nL.X, false, some v.1.2.attempts.length⟩) { h with } htL htS hnL
      hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · simp
    · exact List.getElem?_set_self hn0
    · exact fun k hk => List.getElem?_set_ne (Ne.symm hk)
    · exact fun k oa ho => getElem?_append_of ho _
    · exact fun j' hj' => update_of_ne hj' _ _
    · exact fun _ _ => rfl
    · simp [hlen]
    · exact h.stopped
    · intro m hm
      simp only [List.map_cons, List.mem_cons, List.singleton_append, List.map_cons] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (h.log1 m hm)
    · intro m σ hm
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or, List.singleton_append] at hm ⊢
      exact h.log2 m σ hm
    · rfl
    · rfl
    · rfl
    · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
        nonce := rfl
        message := rfl
        sent1 := rfl
        chal := fun i w ch hc => by
          obtain ⟨m, hm, hw, hch⟩ := hr.chal i w ch hc
          refine ⟨m, ?_, hw, hch⟩
          by_cases hi : i = 0
          · subst hi; rw [hg.2.1] at hm; cases hm
          · show update tL.message 0 (some msg) i = some m
            rw [update_of_ne hi]; exact hm
        s01 := fun _ => by simp
        s12 := fun _ _ => by simp
        same01 := fun h1' hc => by
          exfalso
          obtain ⟨w, ch⟩ := Option.ne_none_iff_exists'.1 hc |>.choose
          obtain ⟨m, hm, -, -⟩ := hr.chal 1 _ _ (Option.ne_none_iff_exists'.1 hc).choose_spec
          have := hr.same01 (by exact h1') hc
          rw [hg.2.1, hm] at this; cases this
        sent1v := fun m hm => by cases hm; exact ⟨rfl, rfl⟩ }
    · exact ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, hn.live], hn.spent, rfl, rfl, hn.XS,
        fun e => by simp at e⟩
    · intro k w p hst
      rw [update_self] at hst
      simp only [Option.some.injEq, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      refine ⟨⟨tL.nonce, msg, nL.X, tL.P,
        (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P (muOf H E (PK.of a (Common.image a.2 s)) msg)).1.1,
        (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P (muOf H E (PK.of a (Common.image a.2 s)) msg)).1.2,
        (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P (muOf H E (PK.of a (Common.image a.2 s)) msg)).2, false⟩,
        ?_, ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩,
        (settleVal_w1 H E a s (hid c nL.roles) _).symm, rfl⟩
      · rw [← hlen]; simp
      · simp [startMsg, NonceRec.serve, h2]
    · simp [Started, NonceRec.serve, h2]
    · intro _ hs3
      exfalso
      obtain ⟨k, w, p, oa, b1, -, -⟩ := h.opening3 j tL nL htL hnL (at2_three c h2) hs3
      rw [hsj] at b1; cases b1
    · intro o hat; exact absurd (at2_three c h2) hat
    · intro _ j' hl
      rw [serve_live_eq hl]
      exact ⟨_, _, _, update_self _ _ _, by rw [hlen]⟩
    · intro hc; exact absurd h2 hc
    · intro hc; exact absurd (Or.inr h2) hc
    · intro hc; exact absurd (Or.inr h2) hc
    · intro hc; exact absurd (Or.inr h2) hc
    · intro hc; exact absurd (Or.inr h2) hc
    · intro i j' hl
      by_cases hi : i = 0
      · subst hi; rw [serve_live_eq hl]; exact hj0
      · rw [serve_live_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
    · intro i j' hl
      by_cases hi : i = 0
      · subst hi; rw [serve_live_eq hl]; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · rw [serve_live_ne hi] at hl
        obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
        by_cases hjj : j' = j
        · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
        · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
    · exact fun e => e
  · -- no signer takes part online at this step
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    have hsc : ¬ SignerCorrupt c nL.roles := fun e => e.elim hg.1 h2
    have e0 : tS.eta 0 = tL.eta 0 := (hr.eta 0 (Or.inr hsc)).symm
    have et : (tS.tag 0).2.2 = (tL.tag 0).2.2 := by
      by_cases h0 : c.At nL.roles 0
      · rw [hr.tagD h0]
      · rw [hr.tagEta h0 0, hr.etaTag h0 0, e0, hr.key]
    rw [e0, et]
    have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    have hs1 : tL.sent1 = none := by
      by_contra e; exact hr.s01 e hg.2.1
    have hs2 : tL.sent2 = none := by
      by_contra e; exact hr.s12 hg.1 e hs1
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
    · exact fun _ _ => rfl
    · exact h.count
    · exact h.stopped
    · simpa using h.log1
    · simpa using h.log2
    · rfl
    · rfl
    · rfl
    · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
        nonce := hr.nonce
        message := rfl
        sent1 := rfl
        chal := fun i w ch hc => by
          obtain ⟨m, hm, hw, hch⟩ := hr.chal i w ch hc
          refine ⟨m, ?_, hw, hch⟩
          by_cases hi : i = 0
          · subst hi; rw [hg.2.1] at hm; cases hm
          · show update tL.message 0 (some msg) i = some m
            rw [update_of_ne hi]; exact hm
        s01 := fun _ => by simp
        s12 := fun _ _ => by simp
        same01 := fun h1' hc => by
          exfalso
          obtain ⟨w, ch⟩ := Option.ne_none_iff_exists'.1 hc |>.choose
          obtain ⟨m, hm, -, -⟩ := hr.chal 1 _ _ (Option.ne_none_iff_exists'.1 hc).choose_spec
          have := hr.same01 (by exact h1') hc
          rw [hg.2.1, hm] at this; cases this
        sent1v := fun m hm => by cases hm; exact ⟨rfl, rfl⟩ }
    · exact ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, hn.live], hn.spent, hn.J, hn.X, hn.XS, hn.ospent⟩
    · intro k w p hst
      obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w p hst
      rw [htL] at b1; cases b1
      rw [hnL] at b2; cases b2
      refine ⟨oa, b3, ⟨b4.nonce, ?_, b4.X, b4.P, b4.out, b4.stops⟩, b5, b6⟩
      have := b4.msg
      simp only [startMsg] at this
      simp [startMsg, NonceRec.serve, h2]
      simpa [h2] using this
    · have := h.startedIff j tL nL htL hnL
      simp only [Started] at this
      simp only [Started, NonceRec.serve]
      simpa [h2] using this
    · intro hat hs3
      exact h.opening3 j tL nL htL hnL hat hs3
    · intro o hat hs4
      exact h.opening4 j tL nL o htL hnL hat hs4
    · intro hc; exact absurd hc h2
    · intro _ j' hl
      rw [serve_live_ne (by decide)] at hl
      exact h.last1 _ nL nO j' hnL hnO h2 hl
    · intro _ j' t hl ht hst
      rw [serve_live_eq hl] at ht
      rw [List.getElem?_set_self hj0] at ht; cases ht
      exact absurd hs2 hst
    · intro _ j' t ht htn hst hm
      by_cases hjj : j' = j
      · subst hjj; simp [NonceRec.serve]
      · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
        rcases h.pending _ nL j' t hnL hsc ht htn hst hm with e | ⟨e, -⟩
        · rw [hg.2.2.2] at e; cases e
        · rw [hg.2.2.1] at e; cases e
    · intro _ hat _ _ _ _ _ _
      cases e : nO.spent
      · rfl
      · have := hn.ospent e; rw [if_pos (show AtThree c nL.roles from hat), hg.2.2.1] at this; cases this
    · intro _ hsp
      simp only [NonceRec.serve] at hsp; rw [hg.2.2.1] at hsp; cases hsp
    · intro i j' hl
      by_cases hi : i = 0
      · subst hi; rw [serve_live_eq hl]; exact hj0
      · rw [serve_live_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
    · intro i j' hl
      by_cases hi : i = 0
      · subst hi; rw [serve_live_eq hl]; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · rw [serve_live_ne hi] at hl
        obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
        by_cases hjj : j' = j
        · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
        · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
    · exact fun e => e
  · simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length]
    exact Coupled.pure ⟨rfl, Inv.extra H E c a s piece h _⟩
end Nunatak.Protocol
