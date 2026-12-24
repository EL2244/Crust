import Nunatak.Proof.Protocol.Couple.Step2
import Nunatak.Proof.Protocol.Couple.Ends
/-! # Step 4: the second signer takes the first signer's response -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem settleVal_sig (A : Mat) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    ((settleVal H E A s J X P mu).2 = none ↔ (settleVal H E A s J X P mu).1.2 = none) := by
  simp only [settleVal, settle, outcome, challengeOf_eq, pw_pure_bind, valOf_pure]
  split_ifs <;> simp

theorem OnlineRel.retarget {n : NonceRec} {t t' : AttemptRec M} {oa : Nunatak.AttemptRec}
    (hr : OnlineRel H E c a s n t oa) (h1 : t'.nonce = t.nonce) (h2 : t'.P = t.P) (h3 : t'.message = t.message) :
    OnlineRel H E c a s n t' oa := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr
  refine ⟨h1 ▸ b1, ?_, b3, h2 ▸ b4, h2 ▸ b5, b6⟩
  simp only [startMsg, h3] at b2 ⊢; exact b2

/-- The relation after the second signer answers at step 4: it records its answer and spends the nonce, and the
simulator may have opened the attempt online. -/
theorem Inv.step4 {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL tS : AttemptRec M} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (htL : u.1.attempts[j]? = some tL) (htS : v.1.1.st.attempts[j]? = some tS) (hnL : u.1.nonces[tL.nonce]? = some nL)
    (hnS : v.1.1.st.nonces[tL.nonce]? = some nS) (hnO : v.1.2.nonces[tL.nonce]? = some nO)
    (hr : AttRel H E c a s piece nL tL tS (v.2.getD j default)) (hn : NonceRel c nL nS nO)
    (hg : ¬ c.At nL.roles 2 ∧ nL.live 1 = some j ∧ nL.spent 1 = false) (ch : Vec 6 (ZMod 16) × Bytes × (Fin 256 → ℤ))
    (hch : tL.challenge 1 = some ch) (hs3 : ¬ c.At nL.roles 1 → tL.sent3 ≠ none)
    (out : Option Msg4) (hout : ∀ o', out = some o' →
      o' = (lowBits7 (responseAt a.2 piece nL tL ch.2.2 1).2, (responseAt a.2 piece nL tL ch.2.2 1).1,
        proverTag tL ch.2.2 1, dither (nL.X 1), maskOf (tL.P 1)))
    (more : Log) (e' : Extra M) (o : Option (Vec 5 Fq × Option Rel)) (ost' : Nunatak.State) (nO' : Nunatak.NonceRec)
    (hO1 : ost'.nonces.length = v.1.2.nonces.length) (hO2 : ost'.nonces[tL.nonce]? = some nO')
    (hO3 : ∀ (k : ℕ), k ≠ tL.nonce → ost'.nonces[k]? = v.1.2.nonces[k]?)
    (hA : ∀ (k : ℕ) oa, v.1.2.attempts[k]? = some oa → ost'.attempts[k]? = some oa)
    (hcount : v.1.1.count = ost'.attempts.length) (hstop : ost'.stopped = false)
    (hlog1 : ∀ m, m ∈ ost'.log.map Prod.fst → m ∈ (more ++ u.1.log).map Prod.fst)
    (hlog2 : ∀ m σ, (m, some σ) ∈ ost'.log → (m, some σ) ∈ more ++ u.1.log)
    (hJ : nO'.J = nO.J) (hX : nO'.X = nO.X) (hlast : nO'.last = nO.last)
    (hsp : nO'.spent = true → AtThree c nL.roles → nL.spent 0 = true) (hspO : AtThree c nL.roles → nO'.spent = nO.spent)
    (hop3 : AtThree c nL.roles → tL.sent3 ≠ none → ∃ (k : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq)
      (oa : Nunatak.AttemptRec), v.1.1.started j = some (k, w, p) ∧ ost'.attempts[k]? = some oa ∧
      update v.1.1.opening j o j = some (oa.view.2.2, oa.rel))
    (hop4 : ∀ o', ¬ AtThree c nL.roles → out = some o' → ∃ (k : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq)
      (oa : Nunatak.AttemptRec), v.1.1.started j = some (k, w, p) ∧ ost'.attempts[k]? = some oa ∧
      update v.1.1.opening j o j = some (oa.view.2.2, oa.rel)) :
    Inv H E c a s piece (u.1.put j { tL with sent4 := some out } ((nL.spend 1).serve 1 none) more, e')
      ((⟨v.1.1.st.put j { tS with challenge := tL.challenge, sent3 := tL.sent3, sent4 := some out } ((nS.spend 1).serve 1 none) [],
        v.1.1.started, update v.1.1.opening j o, v.1.1.count⟩, ost'), v.2) := by
  have hj0 : j < u.1.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
  refine Inv.put H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) (nO' := nO')
    { h with } htL htS hnL hnS ?_ ?_ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · exact hr.nonce.symm
  · exact hO1
  · exact hO2
  · exact hO3
  · exact hA
  · exact fun _ _ => rfl
  · exact fun j' hj' => update_of_ne hj' _ _
  · exact hcount
  · exact hstop
  · exact hlog1
  · exact hlog2
  · rfl
  · rfl
  · rfl
  · exact { hr.renonce H E c a s piece rfl rfl rfl (fun e => by simpa [NonceRec.spend, NonceRec.serve] using e) with
      challenge := rfl
      sent3 := rfl
      sent4 := rfl
      s4 := fun _ => by rw [hch]; simp
      s34 := fun h1 _ => hs3 h1
      sent4v := fun o' w ch' hs4 hc' => by
        have e1 : out = some o' := by simpa using hs4
        rw [hch] at hc'; cases hc'
        exact hout o' e1 }
  · refine ⟨hn.roles, hn.g, hn.gX, by simp only [NonceRec.serve, NonceRec.spend, hn.live],
      by simp only [NonceRec.serve, NonceRec.spend, hn.spent], hJ ▸ hn.J, hX ▸ hn.X, hn.XS, fun e => ?_⟩
    show (if AtThree c nL.roles then update nL.spent 1 true 0 = true else update nL.spent 1 true 1 = true)
    split_ifs with hat
    · rw [update_of_ne (by decide)]; exact hsp e hat
    · rw [update_self]
  · intro k w p hst
    obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w p hst
    rw [htL] at b1; cases b1
    rw [hnL] at b2; cases b2
    exact ⟨oa, hA k oa b3, (OnlineRel.renonce H E c a s (n' := (nL.spend 1).serve 1 none) b4 rfl rfl).retarget H E c a s rfl rfl rfl,
      b5, b6⟩
  · exact h.startedIff j tL nL htL hnL
  · exact hop3
  · intro o' hat hs4
    have e1 : out = some o' := by simpa using hs4
    exact hop4 o' hat e1
  · intro hc; exact absurd hc hg.1
  · intro _ j' hl; simp [NonceRec.serve] at hl
  · intro hsc j' t hl ht hst
    simp only [NonceRec.serve, NonceRec.spend, update_of_ne (show (0 : Signer) ≠ 1 by decide)] at hl
    rw [hlast]
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.last0 _ nL nO _ tL hnL hnO hsc hl htL hst
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.last0 _ nL nO j' t hnL hnO hsc hl ht hst
  · intro hsc j' t ht htn hst hm
    simp only [NonceRec.serve, NonceRec.spend, update_of_ne (show (0 : Signer) ≠ 1 by decide)]
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.pending _ nL _ tL hnL hsc htL htn hst hm
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.pending _ nL j' t hnL hsc ht htn hst hm
  · intro hsc hat j' t ht htn hst hm
    rw [hspO hat]
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.pendingO _ nL nO _ tL hnL hnO hsc hat htL htn hst hm
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.pendingO _ nL nO j' t hnL hnO hsc hat ht htn hst hm
  · intro hsc hsp' j' t hl ht
    simp only [NonceRec.serve, NonceRec.spend, update_of_ne (show (0 : Signer) ≠ 1 by decide)] at hsp' hl
    by_cases hjj : j' = j
    · subst hjj; rw [List.getElem?_set_self hj0] at ht; cases ht
      exact h.spentLive _ nL _ tL hnL hsc hsp' hl htL
    · rw [List.getElem?_set_ne (Ne.symm hjj)] at ht; exact h.spentLive _ nL j' t hnL hsc hsp' hl ht
  · intro i j' hl
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl
    · simp only [NonceRec.serve, NonceRec.spend, update_of_ne hi] at hl; exact h.liveLt _ nL i j' hnL hl
  · intro i j' hl
    by_cases hi : i = 1
    · subst hi; simp [NonceRec.serve] at hl
    · simp only [NonceRec.serve, NonceRec.spend, update_of_ne hi] at hl
      obtain ⟨t, ht, htn⟩ := h.liveOn _ nL i j' hnL hl
      by_cases hjj : j' = j
      · subst hjj; exact ⟨_, List.getElem?_set_self hj0, rfl⟩
      · exact ⟨t, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact ht, htn⟩
  · exact fun e => by simpa [NonceRec.spend, NonceRec.serve] using e

theorem expectedTag_rel {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) : expectedTag tS = expectedTag tL := by
  funext ch i vv; simp only [expectedTag, hr.batch.key, hr.key]

theorem atThree_iff {roles : Roles} : AtThree c roles ↔ ¬ (c.role roles ≠ 2) := by
  simp only [AtThree, not_not]


theorem simTag_eq {nL nS : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece} {nO : Nunatak.NonceRec}
    (hr : AttRel H E c a s piece nL tL tS p) (hn : NonceRel c nL nS nO) (C : Fin 256 → ℤ) :
    simulatedTag c nS tS C 1 (responseAt a.2 piece nL tL C 1) = proverTag tL C 1 := by
  simp only [simulatedTag, ← hn.roles]
  split_ifs with h0
  · simp only [proverTag]
    rw [hr.tagS 1 (by rw [hid, h0]; decide), hr.batch.keyTag 1 (by rw [hr.broles, hid, h0]; decide)]
  · have h0' : ¬ c.At nL.roles 0 := fun e => h0 e.2
    rw [expectedTag_rel H E c a s piece hr, proverTag_eq tL C 1 _ _ _ (hr.tagL h0' 1) (hr.keyTagL h0' 1)]
    rfl

theorem dither_update {nL nS : NonceRec} {nO : Nunatak.NonceRec} (hn : NonceRel c nL nS nO) :
    update (fun K => dither (nS.X K)) (hid c nL.roles) (dither (nL.X (hid c nL.roles))) = fun K => dither (nL.X K) := by
  funext K
  by_cases hK : K = hid c nL.roles
  · subst hK; rw [update_self]
  · rw [update_of_ne hK, hn.XS K hK]

theorem P_update_self {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) : update tS.P (hid c nL.roles) (tL.P (hid c nL.roles)) = tL.P := by
  funext K
  by_cases hK : K = hid c nL.roles
  · subst hK; rw [update_self]
  · rw [update_of_ne hK, hr.P K hK]

/-- **Step 4.** -/
theorem coupled_step4 (hpn : ∀ p, p ≠ c.party → piece p = named p) (hsum : ∑ p, piece p = (modq s.1, modq s.2))
    (j : ℕ) (m0 : Msg3) (u : State M × Extra M) (v : (SimState M × Nunatak.State) × List AttemptPiece)
    (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.step4 j m0)) u) (hostP H E c a s named (.inr (.step4 j m0)) v) := by
  cases hf : u.1.find j with
  | none =>
    rw [hostIX_eq, hostP_eq]
    simp only [partiesI, falseRec, refuse, parties, simulator, hf, Inv.find_none H E c a s piece h hf]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
    exact Coupled.pure ⟨rfl, Inv.extra H E c a s piece h _⟩
  | some tn =>
  obtain ⟨tL, nL⟩ := tn
  obtain ⟨tS, nS, nO, hfS, htS, htL, hnL, hnS, hnO, hr, hn⟩ := Inv.find H E c a s piece h hf
  have hab := Inv.abort H E c a s piece (Inv.extra H E c a s piece h (book c a.2 piece (.step4 j m0) u.1 u.2)) nL.roles 1
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator, hf, hfS]
  rw [← hn.roles, ← hr.challenge, ← hn.spent, ← hn.live, ← hr.sent3]
  cases hch : tL.challenge 1 with
  | none =>
    cases tL.message 1 <;> cases received (c.At nL.roles 1) m0 tL.sent3 <;> simp only <;>
      (simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]; exact Coupled.pure ⟨rfl, hab⟩)
  | some ch =>
  obtain ⟨msg1, hm1, hw, hcch⟩ := hr.chal 1 ch.1 ch.2 hch
  simp only [hm1]
  cases hmr : received (c.At nL.roles 1) m0 tL.sent3 with
  | none =>
    have h1 : ¬ c.At nL.roles 1 := fun e => by rw [received_some e] at hmr; cases hmr
    simp only [hmr, h1, false_and, if_false]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
    exact Coupled.pure ⟨rfl, hab⟩
  | some mm =>
  by_cases hg : ¬ c.At nL.roles 2 ∧ nL.live 1 = some j ∧ nL.spent 1 = false
  swap
  · have hnf : ¬ (c.At nL.roles 1 ∧ nL.live 1 = some j ∧ nL.spent 1 = false ∧
        m0.1 ≠ responseAt a.2 piece nL tL ch.2.2 0) := fun e => hg ⟨at1_not2 c e.1, e.2.1, e.2.2.1⟩
    rw [if_neg hnf]
    simp only [hmr, if_neg hg]
    cases v.1.1.started j <;> simp only <;>
      (simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]; exact Coupled.pure ⟨rfl, hab⟩)
  have hst : v.1.1.started j ≠ none := (h.startedIff j tL nL htL hnL).2 (by simp [Started, hg.1, hch])
  obtain ⟨⟨k, w0, psi'⟩, hks⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨t0, n0, oa, b1, b2, b3, b4, b5, b6⟩ := h.started j k w0 psi' hks
  rw [htL] at b1; cases b1
  rw [hnL] at b2; cases b2
  simp only [hmr, hks, if_pos hg]
  have hs3 : ¬ c.At nL.roles 1 → tL.sent3 ≠ none := fun h1 => by
    rw [received_of_not h1] at hmr; rw [hmr]; simp
  have hexp := expectedTag_rel H E c a s piece hr
  by_cases hfalse : c.At nL.roles 1 ∧ m0.1 ≠ responseAt a.2 piece nL tL ch.2.2 0
  · rw [if_pos ⟨hfalse.1, hg.2.1, hg.2.2, hfalse.2⟩]
    rw [received_some hfalse.1] at hmr; cases hmr
    have hK : (0 : Piece) ≠ hid c nL.roles := by rw [hid_of_at c hfalse.1]; decide
    rw [responseAt_named c a piece named hpn hn hr.P _ 0 hK]
    have hS : ¬ (m0.2 = expectedTag tS ch.2.2 0 m0.1 ∧ (c.At nL.roles 1 → m0.1 = responseAt a.2 piece nL tL ch.2.2 0)) :=
      fun e => hfalse.2 (e.2 hfalse.1)
    rw [if_neg hS]
    simp only [Option.map_some]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
    rw [show v.1.1.st.abort c nL.roles 1 = v.1.1.st.endSession (nL.roles 2) from if_neg hg.1]
    have hend := Inv.endSession H E c a s piece
      (Inv.extra H E c a s piece h (book c a.2 piece (.step4 j m0) u.1 u.2)) (nL.roles 2)
    exact Coupled.pure ⟨rfl, hend⟩
  · have hnf : ¬ (c.At nL.roles 1 ∧ nL.live 1 = some j ∧ nL.spent 1 = false ∧
        m0.1 ≠ responseAt a.2 piece nL tL ch.2.2 0) := fun e => hfalse ⟨e.1, e.2.2.2⟩
    rw [if_neg hnf]
    have hv0 : mm.1 = responseAt a.2 piece nL tL ch.2.2 0 := by
      by_cases h1 : c.At nL.roles 1
      · rw [received_some h1] at hmr; cases hmr; exact not_not.1 fun e => hfalse ⟨h1, e⟩
      · rw [received_of_not h1] at hmr
        have hc0 : tL.challenge 0 ≠ none := hr.s3 (by rw [hmr]; simp)
        obtain ⟨⟨w0', ch0⟩, hc0'⟩ := Option.ne_none_iff_exists'.1 hc0
        obtain ⟨m0', hm0', hw0, hch0⟩ := hr.chal 0 w0' ch0 hc0'
        have hsame := hr.same01 h1 (by rw [hch]; simp)
        rw [hm1, hm0'] at hsame; cases hsame
        have e1 : ch0 = ch.2 := by rw [hch0, hcch, hw0, hw]
        have := (hr.sent3v mm w0' ch0 hmr hc0').1
        rw [this, e1]
    have hS2 : c.At nL.roles 1 → mm.1 = responseAt a.2 named nS tS ch.2.2 0 := fun h1 => by
      rw [hv0, responseAt_named c a piece named hpn hn hr.P _ 0 (by rw [hid_of_at c h1]; decide)]
    rw [hexp]
    by_cases htag : mm.2 = expectedTag tL ch.2.2 0 mm.1
    swap
    · rw [if_neg htag, if_neg (fun e => htag e.1)]
      simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
      exact Coupled.pure ⟨rfl, hab⟩
    rw [if_pos htag, if_pos ⟨htag, hS2⟩]
    simp only [logEntry]
    simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
    have hoamsg : oa.msg = msg1 := by
      have := b4.msg; simp only [startMsg, if_neg hg.1, hm1, Option.some.injEq] at this; exact this.symm
    have hsv := b4.out
    rw [hoamsg] at hsv
    have hch' : ch = (trueW1 a.2 nL tL, chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg1) (trueW1 a.2 nL tL)) :=
      Prod.ext hw (hcch.trans (by rw [hw]))
    subst hch'
    dsimp only at *
    have hsum3 : mm.1 + responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg1)
        (trueW1 a.2 nL tL)).2 1 + responseAt a.2 piece nL tL (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg1)
        (trueW1 a.2 nL tL)).2 2 = (psiOf nL.X (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg1)
        (trueW1 a.2 nL tL)).2 s, psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K))
        (chalOf H E (muOf H E (PK.of a (Common.image a.2 s)) msg1) (trueW1 a.2 nL tL)).2 s) := by
      rw [hv0, ← sum_responseAt a s piece hsum tL hn.gX, Fin.sum_univ_three]
    rw [hsum3]
    dsimp only
    set mu := muOf H E (PK.of a (Common.image a.2 s)) msg1 with hmu
    set SV := settleVal H E a.2 s (hid c nL.roles) nL.X tL.P mu with hSV
    set C := (chalOf H E mu (trueW1 a.2 nL tL)).2 with hC
    have hview : SV.1.1 = (trueW1 a.2 nL tL,
        psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) C s, psiOf nL.X C s) := by
      rw [hSV, settleVal_view]; rfl
    have hrel : SV.1.2 = if Passes (image a.2 s) C (trueW1 a.2 nL tL,
        psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) C s, psiOf nL.X C s) then
        some (dither (nL.X (hid c nL.roles)), tL.P (hid c nL.roles)) else none := by
      rw [hSV, settleVal_rel, ← hSV, hview]; rfl
    have hsig := settleVal_sig H E s a.2 (hid c nL.roles) nL.X tL.P mu
    rw [← hSV] at hsig
    have hov : oa.view = SV.1.1 := by rw [← hsv]
    have hor : oa.rel = SV.1.2 := by rw [← hsv]
    have hos : oa.sig = SV.2 := by rw [← hsv]
    subst b5
    subst b6
    by_cases hpass : Passes (Common.image a.2 s) C (trueW1 a.2 nL tL,
        psi'Of (x's a.2 nL.X (fun K => maskImage a.2 (tL.P K)) fun K => dither'Of (tL.P K)) C s, psiOf nL.X C s)
    · rw [if_pos hpass]
      have hrel' : SV.1.2 = some (dither (nL.X (hid c nL.roles)), tL.P (hid c nL.roles)) := by rw [hrel, if_pos hpass]
      obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 (fun e => by rw [hsig.1 e] at hrel'; cases hrel')
      rw [hσ]
      simp only [Option.elim]
      by_cases hrv : c.role nL.roles ≠ 2
      · rw [if_pos hrv]
        have hat : ¬ AtThree c nL.roles := fun e => (atThree_iff c).1 e hrv
        have hsp0 : nO.spent = false := by
          cases e : nO.spent
          · rfl
          · have := hn.ospent e
            rw [if_neg hat, hg.2.2] at this; cases this
        obtain ⟨k', w', p', e1, e2⟩ := h.last1 _ nL nO j hnL hnO hg.1 hg.2.1
        rw [hks] at e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, -, -⟩ := e1
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        simp only [b3, b4.nonce, hnO, hsp0, e2, and_self, if_true]
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [hov, hor, hrel', hview]
        dsimp only
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [complete_true c a s piece named hpn hsum hn hr.P C, simTag_eq H E c a s piece hr hn C]
        rw [dither_update c hn, P_update_self H E c a s piece hr]
        refine Coupled.pure ⟨rfl, ?_⟩
        refine Inv.step4 H E c a s piece h htL htS hnL hnS hnO hr hn hg _ hch hs3 _ ?_ _ _ _ _ ⟨nO.J, nO.X, true, some k⟩
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl e2.symm ?_ ?_ ?_ ?_
        · intro o' e
          simp only [Option.some.injEq] at e
          subst e
          simp only [hC]
        · simp
        · exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hnO).1
        · exact fun k hk => List.getElem?_set_ne (Ne.symm hk)
        · exact fun _ _ ho => ho
        · exact h.count
        · simp [h.stopped, b4.stops]
        · intro m hm
          simp only [Option.isSome_some, if_true, List.singleton_append, List.map_cons, List.mem_cons] at hm ⊢
          rcases hm with rfl | hm
          · exact Or.inl hoamsg
          · exact Or.inr (h.log1 _ hm)
        · intro m σ' hm
          simp only [Option.isSome_some, if_true, List.singleton_append, List.mem_cons, Prod.mk.injEq] at hm ⊢
          rcases hm with ⟨rfl, hm⟩ | hm
          · rw [hos, hσ] at hm; cases hm; exact Or.inl ⟨hoamsg, rfl⟩
          · exact Or.inr (h.log2 _ _ hm)
        · intro _ hat'; exact absurd hat' hat
        · intro hat'; exact absurd hat' hat
        · intro hat'; exact absurd hat' hat
        · intro o' _ _
          exact ⟨k, _, _, oa, hks, b3, by rw [update_self, hov, hor, hrel', hview]⟩
      · rw [if_neg hrv]
        have hat : AtThree c nL.roles := (atThree_iff c).2 hrv
        obtain ⟨k', w', p', oa', e1, e2, e3⟩ := h.opening3 j tL nL htL hnL hat (hs3 (three_not1 c hat))
        rw [hks] at e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, -, -⟩ := e1
        rw [b3] at e2; cases e2
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [e3, hov, hor, hrel', hview]
        dsimp only
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [complete_true c a s piece named hpn hsum hn hr.P C, simTag_eq H E c a s piece hr hn C]
        rw [dither_update c hn, P_update_self H E c a s piece hr]
        refine Coupled.pure ⟨rfl, ?_⟩
        refine Inv.step4 H E c a s piece h htL htS hnL hnS hnO hr hn hg _ hch hs3 _ ?_ _ _ _ _ nO
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_
        · intro o' e
          simp only [Option.some.injEq] at e
          subst e
          simp only [hC]
        · rfl
        · exact hnO
        · exact fun _ _ => rfl
        · exact fun _ _ ho => ho
        · exact h.count
        · exact h.stopped
        · intro m hm; simp only [List.singleton_append, List.map_cons, List.mem_cons]; exact Or.inr (h.log1 m hm)
        · intro m σ' hm; simp only [List.singleton_append, List.mem_cons]; exact Or.inr (h.log2 m σ' hm)
        · intro e _; have := hn.ospent e; rw [if_pos hat] at this; exact this
        · intro _; rfl
        · intro _ _
          exact ⟨k, _, _, oa, hks, b3, by rw [update_self, hov, hor, hrel', hview]⟩
        · intro o' hat'; exact absurd hat hat'
    · rw [if_neg hpass]
      have hrel' : SV.1.2 = none := by rw [hrel, if_neg hpass]
      have hσ : SV.2 = none := hsig.2 hrel'
      rw [hσ]
      simp only [Option.elim]
      by_cases hrv : c.role nL.roles ≠ 2
      · rw [if_pos hrv]
        have hat : ¬ AtThree c nL.roles := fun e => (atThree_iff c).1 e hrv
        have hsp0 : nO.spent = false := by
          cases e : nO.spent
          · rfl
          · have := hn.ospent e
            rw [if_neg hat, hg.2.2] at this; cases this
        obtain ⟨k', w', p', e1, e2⟩ := h.last1 _ nL nO j hnL hnO hg.1 hg.2.1
        rw [hks] at e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, -, -⟩ := e1
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        simp only [b3, b4.nonce, hnO, hsp0, e2, and_self, if_true]
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [hor, hrel']
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        refine Coupled.pure ⟨rfl, ?_⟩
        refine Inv.step4 H E c a s piece h htL htS hnL hnS hnO hr hn hg _ hch hs3 none (fun o' e => by cases e) _ _ _ _
          ⟨nO.J, nO.X, true, some k⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl e2.symm ?_ ?_ ?_ ?_
        · simp
        · exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 hnO).1
        · exact fun k hk => List.getElem?_set_ne (Ne.symm hk)
        · exact fun _ _ ho => ho
        · exact h.count
        · simp [h.stopped, b4.stops]
        · intro m hm; simpa using h.log1 m (by simpa using hm)
        · intro m σ' hm; simpa using h.log2 m σ' (by simpa using hm)
        · intro _ hat'; exact absurd hat' hat
        · intro hat'; exact absurd hat' hat
        · intro hat'; exact absurd hat' hat
        · intro o' _ e; cases e
      · rw [if_neg hrv]
        have hat : AtThree c nL.roles := (atThree_iff c).2 hrv
        obtain ⟨k', w', p', oa', e1, e2, e3⟩ := h.opening3 j tL nL htL hnL hat (hs3 (three_not1 c hat))
        rw [hks] at e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, -, -⟩ := e1
        rw [b3] at e2; cases e2
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        rw [e3, hor, hrel']
        simp only [askOnline, onlineHost, serve_seq, serve_call, serve_pure, serve_map, Nunatak.parties, answerWith, pick, digest_eq, digest_eq', settle_eq, settle_eq', challengeOf_eq, challengeOf_eq', accepts_eq, accepts_eq', pw_pure_bind, lawW_pure, lawW_bind, lawW_map, PMF.pure_bind, PMF.pure_map, grow, lt_self_iff_false, if_false, Bool.false_eq_true, State.put_attempts_length, State.abort_attempts_eq]
        refine Coupled.pure ⟨rfl, ?_⟩
        refine Inv.step4 H E c a s piece h htL htS hnL hnS hnO hr hn hg _ hch hs3 none (fun o' e => by cases e) _ _ _ _
          nO ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_
        · rfl
        · exact hnO
        · exact fun _ _ => rfl
        · exact fun _ _ ho => ho
        · exact h.count
        · exact h.stopped
        · intro m hm; simpa using h.log1 m hm
        · intro m σ' hm; simpa using h.log2 m σ' hm
        · intro e _; have := hn.ospent e; rw [if_pos hat] at this; exact this
        · intro _; rfl
        · intro _ _
          exact ⟨k, _, _, oa, hks, b3, by rw [update_self, hor, hrel']⟩
        · intro o' hat'; exact absurd hat hat'
end Nunatak.Protocol
