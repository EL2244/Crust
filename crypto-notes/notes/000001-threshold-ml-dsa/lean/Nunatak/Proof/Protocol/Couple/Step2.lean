import Nunatak.Proof.Protocol.Couple.Resp
import Nunatak.Proof.Protocol.Couple.End
/-! # Step 2: the second signer takes a message and the first signer's message -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem spend_live {n : NonceRec} {i : Signer} : (n.spend i).live = n.live := rfl
theorem spend_spent_ne {n : NonceRec} {i i' : Signer} (h : i' ≠ i) : (n.spend i).spent i' = n.spent i' := by
  simp [NonceRec.spend, update_of_ne h]
private theorem abort_attempts_length {M : EtaMac} (st : State M) (roles : Roles) (i : Signer) :
    (st.abort c roles i).attempts.length = st.attempts.length := by unfold State.abort; split <;> rfl
theorem State.abort_honest {M : EtaMac} {st : State M} {roles : Roles} {i : Signer} (h : ¬ c.At roles (roleOf i)) :
    st.abort c roles i = st.endSession (roles (roleOf i)) := if_neg h

/-- The relation after the second signer refuses at step 2: it records the message and spends the nonce. -/
theorem Inv.step2_fail {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default)) (hn : NonceRel c nL nS nO)
    (hm1 : tL.message 1 = none) (h2 : ¬ c.At nL.roles 2) (msg : Bytes) (more : Log)
    (hmore : ∀ e ∈ more, e.2 = none) (e' : Extra M) :
    Inv H E c a s piece (u.1.put j { tL with message := update tL.message 1 (some msg) } (nL.spend 1) more, e')
      ((⟨v.1.1.st.put j { tS with message := update tL.message 1 (some msg), sent1 := tL.sent1 } (nS.spend 1) [],
        v.1.1.started, v.1.1.opening, v.1.1.count⟩, v.1.2), v.2) := by
  have hc1 : tL.challenge 1 = none := by
    cases e : tL.challenge 1 with
    | none => rfl
    | some wc => obtain ⟨m, hm, -⟩ := hr.chal 1 wc.1 wc.2 e; rw [hm1] at hm; cases hm
  have hsj : v.1.1.started j = none := by
    by_contra hne
    have := (h.startedIff j tL nL htL hnL).1 hne
    simp only [Started, if_neg h2] at this; exact this hc1
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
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
  · intro m hm; exact List.mem_map.2 (by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (h.log1 m hm); exact ⟨x, by simp [hx], rfl⟩)
  · intro m σ hm; exact List.mem_append_right _ (h.log2 m σ hm)
  · rfl
  · rfl
  · rfl
  · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => by simpa [NonceRec.spend] using e) with
      message := rfl
      sent1 := rfl
      chal := fun i w ch hc => by
        obtain ⟨m, hm, hw, hch⟩ := hr.chal i w ch hc
        refine ⟨m, ?_, hw, hch⟩
        by_cases hi : i = 1
        · subst hi; rw [hm1] at hm; cases hm
        · show update tL.message 1 (some msg) i = some m
          rw [update_of_ne hi]; exact hm
      same01 := fun _ hc => absurd hc1 hc }
  · exact ⟨hn.roles, hn.g, hn.gX, hn.live, by simp only [NonceRec.spend, hn.spent], hn.J, hn.X, hn.XS, fun e => by
      have := hn.ospent e
      show (if AtThree c nL.roles then update nL.spent 1 true 0 = true else update nL.spent 1 true 1 = true)
      split_ifs at this ⊢ with hat
      · rw [update_of_ne (by decide)]; exact this
      · rw [update_self]⟩
  · intro k w p hst; rw [hsj] at hst; cases hst
  · have := h.startedIff j tL nL htL hnL
    simp only [Started, NonceRec.spend] at this ⊢
    simpa [h2] using this
  · intro hat hs3; exact h.opening3 j tL nL htL hnL hat hs3
  · intro o hat hs4; exact h.opening4 j tL nL o htL hnL hat hs4
  · intro hc; exact absurd hc h2
  · intro _ j' hl; exact h.last1 _ nL nO j' hnL hnO h2 hl
  · intro hsc j' t hl ht hst
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.last0 _ nL nO j' tL hnL hnO hsc hl htL hst
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.last0 _ nL nO j' t hnL hnO hsc hl ht hst
  · intro hsc j' t ht htn hst hm
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; simp at hm
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
      rcases h.pending _ nL j' t hnL hsc ht htn hst hm with e | ⟨e1, e2⟩
      · exact Or.inl e
      · exact Or.inr ⟨by rw [spend_spent_ne (by decide)]; exact e1, e2⟩
  · intro hsc hat j' t ht htn hst hm
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; simp at hm
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.pendingO _ nL nO j' t hnL hnO hsc hat ht htn hst hm
  · intro hsc hsp j' t hl ht
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; simp
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.spentLive _ nL j' t hnL hsc hsp hl ht
  · intro i j' hl; exact h.liveLt _ nL i j' hnL hl
  · intro i j' hl
    obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
    by_cases hjj : j' = j
    · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
    · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
  · exact fun e => by simpa [NonceRec.spend] using e

theorem received_some {P : Prop} {α : Type} (hp : P) (named : α) (sent : Option α) :
    received P named sent = some named := by simp [received, hp]
theorem received_of_not {P : Prop} {α : Type} (hp : ¬ P) (named : α) (sent : Option α) :
    received P named sent = sent := by simp [received, hp]

/-- **Step 2.** -/
theorem coupled_step2 (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (j : ℕ) (msg : Bytes) (m0 : Msg1 M) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.step2 j msg m0)) u) (hostP H E c a s named (.inr (.step2 j msg m0)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    exact Coupled.pure ⟨rfl, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hr.message, ← hn.spent, ← hr.sent1]
  by_cases hg : ¬c.At nL.roles 2 ∧ tL.message 1 = none ∧ nL.spent 1 = false
  swap
  · -- the guard fails: the second signer aborts
    have hnf : ¬ (c.At nL.roles 1 ∧ tL.message 1 = none ∧ nL.spent 1 = false ∧ m0.1 ≠ tL.eta 0) := fun e =>
      hg ⟨at1_not2 c e.1, e.2.1, e.2.2.1⟩
    simp only [hnf, if_false]
    rw [if_neg hg, if_neg hg]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    refine Coupled.pure ⟨rfl, ?_⟩
    have key := Inv.abort H E c a s piece (Inv.extra H E c a s piece h (book c a.2 piece (.step2 j msg m0) u.1 u.2))
      nL.roles 1
    convert key using 2
  have h2' : ¬ c.At nL.roles (roleOf 1) := hg.1
  -- the failure of the second signer, once the guard holds
  have hfail : ∀ (more : Log), (∀ e ∈ more, e.2 = none) → ∀ e',
      Inv H E c a s piece ((u.1.put j { tL with message := update tL.message 1 (some msg) } (nL.spend 1) more).abort c
          nL.roles 1, e')
        (({ v.1.1 with st := (v.1.1.st.put j { tS with message := update tL.message 1 (some msg), sent1 := tL.sent1 }
          (nS.spend 1) []).abort c nL.roles 1 }, v.1.2), v.2) := fun more hmore e' => by
    have := (Inv.step2_fail H E c a s piece h htL htS hnL hnS hnO hr hn hg.2.1 hg.1 msg more hmore e').endSession
      H E c a s piece (nL.roles 2)
    rw [State.abort_honest c h2', State.abort_honest c h2']
    exact this
  by_cases hfalse : c.At nL.roles 1 ∧ m0.1 ≠ tL.eta 0
  · -- a false value of a corrupt first signer: refused in both
    have hrec : c.At nL.roles 1 ∧ tL.message 1 = none ∧ nL.spent 1 = false ∧ m0.1 ≠ tL.eta 0 :=
      ⟨hfalse.1, hg.2.1, hg.2.2, hfalse.2⟩
    rw [if_pos hrec]
    simp only [Option.map_some, received_some hfalse.1]
    have he0 : tS.eta 0 = tL.eta 0 := (hr.eta 0 (Or.inl (by rw [hid_of_at c hfalse.1]; decide))).symm
    have hg' : ¬ c.At nL.roles 2 ∧ tL.message 1 = none ∧ nL.spent 1 = false := hg
    rw [if_pos hg', he0, if_neg (fun e => hfalse.2 e.2.2)]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    have := hfail [(msg, none)] (by simp) (book c a.2 piece (.step2 j msg m0) u.1 u.2)
    rw [State.abort_honest c h2'] at this
    exact Coupled.pure ⟨rfl, this⟩
  · -- a value that is true, or from an honest first signer
    have hnrec : ¬ (c.At nL.roles 1 ∧ tL.message 1 = none ∧ nL.spent 1 = false ∧ m0.1 ≠ tL.eta 0) := fun e =>
      hfalse ⟨e.1, e.2.2.2⟩
    rw [if_neg hnrec]
    simp only [Option.map_some]
    have hg' : ¬ c.At nL.roles 2 ∧ tL.message 1 = none ∧ nL.spent 1 = false := hg
    rw [if_pos hg', if_pos hg']
    cases hmr : received (c.At nL.roles 1) m0 tL.sent1 with
    | none =>
      simp only [hmr]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      exact Coupled.pure ⟨rfl, hfail _ (by split_ifs <;> simp) _⟩
    | some m =>
    have hm1 : m.1 = tL.eta 0 := by
      by_cases h1 : c.At nL.roles 1
      · rw [received_some h1] at hmr; cases hmr; exact not_not.1 fun e => hfalse ⟨h1, e⟩
      · rw [received_of_not h1] at hmr; exact (hr.sent1v m hmr).1
    have he0 : tS.eta 0 = tL.eta 0 := by
      by_cases h1 : c.At nL.roles 1
      · exact (hr.eta 0 (Or.inl (by rw [hid_of_at c h1]; decide))).symm
      · exact (hr.eta 0 (Or.inr fun e => e.elim h1 hg.1)).symm
    simp only [hmr, he0, hm1, and_true]
    by_cases hc : (c.At nL.roles 1 ∨ tL.message 0 = some msg) ∧ m.2 = M.tag (tL.key 0).2.2 (tL.eta 0)
    swap
    · have hcS : ¬ ((c.At nL.roles 1 ∨ tL.message 0 = some msg) ∧ m.2 = M.tag (tS.key 0).2.2 (tL.eta 0)) := by
        rw [← hr.key]; exact hc
      rw [if_neg hc, if_neg hcS]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
      exact Coupled.pure ⟨rfl, hfail _ (by split_ifs <;> simp) _⟩
    have hcS : (c.At nL.roles 1 ∨ tL.message 0 = some msg) ∧ m.2 = M.tag (tS.key 0).2.2 (tL.eta 0) := by
      rw [← hr.key]; exact hc
    rw [if_pos hc, if_pos hcS]
    have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    have hn0 : tL.nonce < v.1.2.nonces.length := (List.getElem?_eq_some_iff.1 hnO).1
    have hlen : v.1.2.attempts.length = v.1.1.count := h.count.symm
    have hs1 : ¬ c.At nL.roles 1 → tL.sent1 ≠ none := fun h1 => by
      rw [received_of_not h1] at hmr; rw [hmr]; simp
    have hsp : nO.spent = false := by
      by_cases hat : AtThree c nL.roles
      · have hsc : ¬ SignerCorrupt c nL.roles := fun e => e.elim (three_not1 c hat) hg.1
        exact h.pendingO _ nL nO j tL hnL hnO hsc hat htL rfl (hs1 (three_not1 c hat)) hg.2.1
      · cases e : nO.spent
        · rfl
        · have := hn.ospent e
          rw [if_neg hat, hg.2.2] at this; cases this
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    simp only [← hr.nonce, hnO, hsp, Bool.false_eq_true, if_false]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    simp only [via_pure, lift]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, abort_attempts_length]
    rw [hn.J, hn.X, hr.P_eq, settleVal_w1]
    have hw : tL.maskedW1 - tL.eta 0 - tL.eta 1 = trueW1 a.2 nL tL := by rw [hr.masked]; abel
    have hpsi : (settleVal H E a.2 s (hid c nL.roles) nL.X tL.P (muOf H E (PK.of a (image a.2 s)) msg)).1.1.2.1 =
        psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
          (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg) (trueW1 a.2 nL tL)).2 s := by
      rw [settleVal_view]; rfl
    rw [hw, hpsi]
    have htop := complete_true_snd c a s piece named hpn hsum hn hr.P
      (chalOf H E (muOf H E (PK.of a (image a.2 s)) msg) (trueW1 a.2 nL tL)).2 0 1
    have he1 : (if c.At nL.roles 1 then tS.maskedW1 - trueW1 a.2 nL tL - tL.eta 0 else tS.eta 1) = tL.eta 1 := by
      split_ifs with h1
      · rw [← hr.maskedS (Or.inl h1), ← hr.eta1]
      · exact (hr.eta 1 (Or.inr fun e => e.elim h1 hg.1)).symm
    have ht1 : (if c.At nL.roles 1 then M.tag (tS.key 1).2.2 (tL.eta 1) else (tS.tag 1).2.2) = (tL.tag 1).2.2 := by
      split_ifs with h1
      · rw [← hr.key, hr.etaTag (at1_not0 c h1) 1]
      · by_cases h0 : c.At nL.roles 0
        · rw [hr.tagD h0]
        · rw [hr.tagEta h0 1, hr.etaTag h0 1, ← hr.key, ← hr.eta 1 (Or.inr fun e => e.elim h1 hg.1)]
    rw [he1, ht1]
    have key : ∀ (tS' tL' : AttemptRec M), tS'.P = tS.P → tL'.P = tL.P →
        (complete (hid c nL.roles) (responseAt a.2 named nS tS'
          (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2)
          (0, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
            (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 s) 1).2 =
        (responseAt a.2 piece nL tL'
          (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg) (trueW1 a.2 nL tL)).2 1).2 := by
      intro tS' tL' e1 e2
      have r1 : responseAt a.2 named nS tS' = responseAt a.2 named nS tS := by
        funext ch K; simp only [responseAt, e1]
      have r2 : responseAt a.2 piece nL tL' = responseAt a.2 piece nL tL := by
        funext ch K; simp only [responseAt, e2]
      rw [r1, r2]; exact htop
    rw [key _ tL ?_ rfl]
    rotate_left
    · rfl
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
      simp only [List.map_cons, List.mem_cons, List.singleton_append] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl hm
      · exact Or.inr (h.log1 m hm)
    · intro m σ hm
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, false_or, List.singleton_append] at hm ⊢
      exact h.log2 m σ hm
    · rfl
    · rfl
    · rfl
    · have hc1n : tL.challenge 1 = none := by
        cases e : tL.challenge 1 with
        | none => rfl
        | some wc => obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 e; rw [hg.2.1] at hm'; cases hm'
      exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => e) with
        nonce := rfl
        message := rfl
        challenge := by show update tL.challenge 1 _ = update tS.challenge 1 _; rw [hr.challenge]
        sent1 := rfl
        sent2 := rfl
        chal := fun i w ch hci => by
          by_cases hi : i = 1
          · subst hi
            have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨msg, by simp, rfl, rfl⟩
          · have e : tL.challenge i = some (w, ch) := by
              have := hci; simp only [update_of_ne hi] at this; exact this
            obtain ⟨m', hm', hw, hch⟩ := hr.chal i w ch e
            exact ⟨m', by show update tL.message 1 (some msg) i = some m'; rw [update_of_ne hi]; exact hm', hw, hch⟩
        s12 := fun h1 _ => hs1 h1
        s4 := fun _ => by simp
        s2c := fun _ => by simp
        same01 := fun h1 _ => by
          show update tL.message 1 (some msg) 1 = update tL.message 1 (some msg) 0
          rw [update_self, update_of_ne (by decide)]
          exact (hc.1.resolve_left h1).symm
        sent2v := fun m' hm' => by
          cases hm'
          refine ⟨rfl, rfl, fun w ch hci => ?_⟩
          have e := hci; simp only [update_self, Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rfl
        topv := fun _ hi m' hth _ => by
          exfalso; exact hr.s2c (hr.topS hg.1 (by rw [hth]; simp)) hc1n
        sent4v := fun o w ch hs4 _ => by
          exfalso; exact hr.s4 (by rw [hs4]; simp) hc1n
        s23 := fun _ _ => by simp
        topS := fun _ _ => by simp }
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
        ?_, ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩, (settleVal_w1 H E a s (hid c nL.roles) _).symm, ?_⟩
      · rw [← hlen]; simp
      · simp [startMsg, NonceRec.serve, hg.1]
      · rw [← hpsi]
    · simp [Started, NonceRec.serve, hg.1]
    · intro _ hs3
      exfalso
      have hc1n : tL.challenge 1 = none := by
        cases e : tL.challenge 1 with
        | none => rfl
        | some wc => obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 e; rw [hg.2.1] at hm'; cases hm'
      exact hr.s2c (hr.s23 hg.1 hs3) hc1n
    · intro o _ hs4
      exfalso
      have hc1n : tL.challenge 1 = none := by
        cases e : tL.challenge 1 with
        | none => rfl
        | some wc => obtain ⟨m', hm', -⟩ := hr.chal 1 wc.1 wc.2 e; rw [hg.2.1] at hm'; cases hm'
      exact hr.s4 (by show tL.sent4 ≠ none; rw [hs4]; simp) hc1n
    · intro hc; exact absurd hc hg.1
    · intro _ j' hl
      rw [serve_live_eq hl]
      exact ⟨_, _, _, update_self _ _ _, by rw [hlen]⟩
    · intro hsc j' t hl ht hst
      rw [serve_live_ne (by decide)] at hl
      have h1 : ¬ c.At nL.roles 1 := fun e => hsc (Or.inl e)
      rcases h.pending _ nL j tL hnL hsc htL rfl (hs1 h1) hg.2.1 with hlj | ⟨-, hl0⟩
      · rw [hl] at hlj; cases hlj
        exact ⟨_, _, _, update_self _ _ _, by rw [hlen]⟩
      · rw [hl] at hl0; cases hl0
    · intro hsc j' t ht htn hst hm
      by_cases hjj : j' = j
      · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; simp at hm
      · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
        rw [serve_live_ne (by decide)]
        exact h.pending _ nL j' t hnL hsc ht htn hst hm
    · intro _ _ _ _ _ _ _ _; rfl
    · intro hsc hsp j' t hl ht
      rw [serve_live_ne (by decide)] at hl
      by_cases hjj : j' = j
      · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht; simp
      · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht
        exact h.spentLive _ nL j' t hnL hsc hsp hl ht
    · intro i j' hl
      by_cases hi : i = 1
      · subst hi; rw [serve_live_eq hl]; exact hj0
      · rw [serve_live_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
    · intro i j' hl
      by_cases hi : i = 1
      · subst hi; rw [serve_live_eq hl]; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · rw [serve_live_ne hi] at hl
        obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
        by_cases hjj : j' = j
        · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
        · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
    · exact fun e => e
end Nunatak.Protocol
