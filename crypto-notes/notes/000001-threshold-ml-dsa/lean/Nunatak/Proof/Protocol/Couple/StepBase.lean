import Nunatak.Proof.Protocol.Couple.Prepare
/-! # Tools for the steps on an attempt -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem valOf_pure {α : Type} [Inhabited α] (x : α) : valOf H E (pure x) = x := rfl
theorem pw_pure_bind {α β : Type} (x : α) (f : α → (PW H E).Prog β) : (pure x >>= f) = f x := rfl

/-- The outcome of an attempt: its view is the true view, whatever the test says. -/
theorem settleVal_view (A : Mat) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    (settleVal H E A s J X P mu).1.1 =
      let x' := x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)
      let ch := chalOf H E mu (w1Of x')
      (w1Of x', psi'Of x' ch.2 s, psiOf X ch.2 s) := by
  simp only [settleVal, settle, outcome, challengeOf_eq, pw_pure_bind, valOf_pure]
  split_ifs <;> rfl

theorem settleVal_rel (A : Mat) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    (settleVal H E A s J X P mu).1.2 =
      if Passes (image A s) (chalOf H E mu (w1Of (x's A X (fun K => maskImage A (P K)) fun K => dither'Of (P K)))).2
        (settleVal H E A s J X P mu).1.1 then some (dither (X J), P J) else none := by
  simp only [settleVal, settle, outcome, challengeOf_eq, pw_pure_bind, valOf_pure]
  split_ifs <;> rfl

/-- The attempt found in both states. -/
theorem Inv.find {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} {tL : AttemptRec M} {nL : NonceRec} (hf : u.1.find j = some (tL, nL)) :
    ∃ tS nS nO, v.1.1.st.find j = some (tS, nS) ∧ v.1.1.st.attempts[j]? = some tS ∧ u.1.attempts[j]? = some tL ∧
      u.1.nonces[tL.nonce]? = some nL ∧ v.1.1.st.nonces[tL.nonce]? = some nS ∧ v.1.2.nonces[tL.nonce]? = some nO ∧
      AttRel H E c a s piece nL tL tS (v.2.getD j default) ∧ NonceRel c nL nS nO := by
  have htL := find_attempt hf
  have hnL : u.1.nonces[tL.nonce]? = some nL := by
    unfold State.find at hf; rw [htL] at hf
    simp only [Option.bind_some, Option.map_eq_some_iff] at hf
    obtain ⟨n0, h0, e0⟩ := hf; cases e0; exact h0
  obtain ⟨tS, htS⟩ : ∃ tS, v.1.1.st.attempts[j]? = some tS := by
    have := (List.getElem?_eq_some_iff.1 htL).1; rw [h.lenA] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨nL', hnL', hr⟩ := h.att j tL tS htL htS
  rw [hnL] at hnL'; cases hnL'
  obtain ⟨nS, hnS⟩ : ∃ nS, v.1.1.st.nonces[tL.nonce]? = some nS := by
    have := (List.getElem?_eq_some_iff.1 hnL).1; rw [h.lenN] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨nO, hnO⟩ : ∃ nO, v.1.2.nonces[tL.nonce]? = some nO := by
    have := (List.getElem?_eq_some_iff.1 hnL).1; rw [h.lenNO] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  refine ⟨tS, nS, nO, ?_, htS, htL, hnL, hnS, hnO, hr, h.nonce _ nL nS nO hnL hnS hnO⟩
  unfold State.find; rw [htS]; simp only [Option.bind_some, ← hr.nonce, hnS, Option.map_some]

theorem Inv.find_none {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {j : ℕ} (hf : u.1.find j = none) : v.1.1.st.find j = none := by
  cases e : v.1.1.st.find j with
  | none => rfl
  | some tn =>
    exfalso
    obtain ⟨tS, nS⟩ := tn
    have htS := find_attempt e
    obtain ⟨tL, htL⟩ : ∃ tL, u.1.attempts[j]? = some tL := by
      have := (List.getElem?_eq_some_iff.1 htS).1; rw [← h.lenA] at this
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨nL, hnL, -⟩ := h.att j tL tS htL htS
    unfold State.find at hf; rw [htL] at hf
    simp [hnL] at hf

theorem responseAt_renonce {A : Mat} {n n' : NonceRec} (t : AttemptRec M) (c' : Fin 256 → ℤ) (K : Piece)
    (h1 : n'.roles = n.roles) (h2 : n'.X = n.X) (h3 : n'.g = n.g) :
    responseAt A piece n' t c' K = responseAt A piece n t c' K := by simp only [responseAt, h1, h2, h3]

/-- The relation of an attempt reads only the roles, the pieces and the rounding of its nonce, and the mark `spent 0`, which must stay set. -/
theorem AttRel.renonce {nL nL' : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) (h1 : nL'.roles = nL.roles) (h2 : nL'.X = nL.X) (h3 : nL'.g = nL.g)
    (h4 : nL.spent 0 = true → nL'.spent 0 = true) :
    AttRel H E c a s piece nL' tL tS p := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23,
    b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39⟩ := hr
  refine ⟨b1, h1 ▸ b2, b3, h1 ▸ b4, h1 ▸ b5, h1 ▸ b6, ?_, h1 ▸ b8, b9, h1 ▸ b10, h1 ▸ b11, ?_, h1 ▸ b13, h1 ▸ b14, b15, b16,
    b17, b18, b19, b20, b21, ?_, b23, h1 ▸ b24, b25, b26, h1 ▸ b27, b28, h1 ▸ b29, h1 ▸ b30, b31, h1 ▸ b32, b33, ?_,
    h1 ▸ b35, ?_, ?_, fun e => h4 (b38 e), b39⟩
  · rw [b7]; simp only [trueW1, h2]
  · intro h0 i; rw [b12 (h1 ▸ h0) i, h2, h3]
  · intro i w ch hc; obtain ⟨m, hm, hw, hch⟩ := b22 i w ch hc; exact ⟨m, hm, by rw [hw]; simp only [trueW1, h2], hch⟩
  · intro m hm; obtain ⟨e1, e2, e3⟩ := b34 m hm
    exact ⟨e1, e2, fun w ch hc => by rw [e3 w ch hc, responseAt_renonce piece _ _ _ h1 h2 h3]⟩
  · intro m w ch hs hc; rw [responseAt_renonce piece _ _ _ h1 h2 h3]; exact b36 m w ch hs hc
  · intro o w ch hs hc; rw [responseAt_renonce piece _ _ _ h1 h2 h3, h2]; exact b37 o w ch hs hc

@[simp] theorem State.put_attempts_length (st : State M) (j : ℕ) (t : AttemptRec M) (n : NonceRec) (more : Log) :
    (st.put j t n more).attempts.length = st.attempts.length := List.length_set

theorem settle_eq' (A : Mat) (J : Piece) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (mu : Bytes) :
    settle (Q := Empty) (R := fun _ => Unit) (PW H E).hash A s J X P mu = pure (settleVal H E A s J X P mu) := rfl
theorem digest_eq' (pk : PK) (m : Bytes) :
    digest (M := Prog Empty fun _ => Unit) (PW H E).hash pk m = pure (muOf H E pk m) := rfl
theorem challengeOf_eq' (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    challengeOf (M := Prog Empty fun _ => Unit) (PW H E).hash mu w1 = pure (chalOf H E mu w1) := rfl
theorem accepts_eq' (pk : PK) (m : Bytes) (σ : Sig) :
    accepts (M := Prog Empty fun _ => Unit) (PW H E).hash 55 pk m σ = pure (acceptsOf H E pk m σ) := rfl

theorem OnlineRel.renonce {n n' : NonceRec} {t : AttemptRec M} {oa : Nunatak.AttemptRec}
    (hr : OnlineRel H E c a s n t oa) (h1 : n'.roles = n.roles) (h2 : n'.X = n.X) : OnlineRel H E c a s n' t oa := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr
  refine ⟨b1, ?_, by rw [h2]; exact b3, b4, by rw [h1, h2]; exact b5, b6⟩
  simp only [startMsg, h1] at b2 ⊢; exact b2

theorem started_renonce {n n' : NonceRec} {t : AttemptRec M} (h1 : n'.roles = n.roles) :
    Started c n' t ↔ Started c n t := by simp only [Started, h1]

theorem getElem?_set_eq {α : Type} {l : List α} {i : ℕ} {x y : α} (h : l[i]? = some y) (k : ℕ) :
    (l.set i x)[k]? = if k = i then some x else l[k]? := by
  have hi := (List.getElem?_eq_some_iff.1 h).1
  split_ifs with hk
  · subst hk; exact List.getElem?_set_self hi
  · exact List.getElem?_set_ne (Ne.symm hk)

/-- **A step on one attempt and its nonce.** The relation holds after a step that changes attempt `j` and its nonce in
both states, the online nonce of the attempt, and the simulator's records of attempt `j` alone, and that appends online
attempts, if the relation holds at the changed places. -/
theorem Inv.put {st : State M} {e : Extra M} {z : SimState M} {ost : Nunatak.State} {l : List AttemptPiece}
    (h : Inv H E c a s piece (st, e) ((z, ost), l)) {j : ℕ} {tL tS tL' tS' : AttemptRec M} {nL nS nL' nS' : NonceRec}
    {nO' : Nunatak.NonceRec}
    (htL : st.attempts[j]? = some tL) (htS : z.st.attempts[j]? = some tS) (hnL : st.nonces[tL.nonce]? = some nL)
    (hnS : z.st.nonces[tL.nonce]? = some nS) (hn1 : tL'.nonce = tL.nonce) (hn2 : tS'.nonce = tL.nonce)
    (moreL : Log) (e' : Extra M) (ost' : Nunatak.State) (started' : ℕ → Option (ℕ × Vec 6 (ZMod 16) × Vec 6 Fq))
    (opening' : ℕ → Option (Vec 5 Fq × Option Rel)) (count' : ℕ)
    (hO1 : ost'.nonces.length = ost.nonces.length) (hO2 : ost'.nonces[tL.nonce]? = some nO')
    (hO3 : ∀ (k : ℕ), k ≠ tL.nonce → ost'.nonces[k]? = ost.nonces[k]?)
    (hA : ∀ (k : ℕ) oa, ost.attempts[k]? = some oa → ost'.attempts[k]? = some oa)
    (hs : ∀ (j' : ℕ), j' ≠ j → started' j' = z.started j') (ho : ∀ (j' : ℕ), j' ≠ j → opening' j' = z.opening j')
    (hcount : count' = ost'.attempts.length) (hstop : ost'.stopped = false)
    (hlog1 : ∀ m, m ∈ ost'.log.map Prod.fst → m ∈ (moreL ++ st.log).map Prod.fst)
    (hlog2 : ∀ m σ, (m, some σ) ∈ ost'.log → (m, some σ) ∈ moreL ++ st.log)
    (hroles : nL'.roles = nL.roles) (hX : nL'.X = nL.X) (hg : nL'.g = nL.g)
    (hatt : AttRel H E c a s piece nL' tL' tS' (l.getD j default))
    (hnr : NonceRel c nL' nS' nO')
    (hstj : ∀ (k : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq), started' j = some (k, w, p) → ∃ oa, ost'.attempts[k]? = some oa ∧
      OnlineRel H E c a s nL' tL' oa ∧ w = oa.view.1 ∧ p = oa.view.2.1)
    (hsiff : started' j ≠ none ↔ Started c nL' tL')
    (hop3 : AtThree c nL'.roles → tL'.sent3 ≠ none → ∃ (k : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq) (oa : Nunatak.AttemptRec), started' j = some (k, w, p) ∧
      ost'.attempts[k]? = some oa ∧ opening' j = some (oa.view.2.2, oa.rel))
    (hop4 : ∀ o, ¬ AtThree c nL'.roles → tL'.sent4 = some (some o) → ∃ (k : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq) (oa : Nunatak.AttemptRec), started' j = some (k, w, p) ∧
      ost'.attempts[k]? = some oa ∧ opening' j = some (oa.view.2.2, oa.rel))
    (c2 : c.At nL'.roles 2 → ∀ (j' : ℕ), nL'.live 0 = some j' → ∃ (k' : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq), started' j' = some (k', w, p) ∧ nO'.last = some k')
    (c1 : ¬ c.At nL'.roles 2 → ∀ (j' : ℕ), nL'.live 1 = some j' → ∃ (k' : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq), started' j' = some (k', w, p) ∧
      nO'.last = some k')
    (l0 : ¬ SignerCorrupt c nL'.roles → ∀ (j' : ℕ) t, nL'.live 0 = some j' → (st.attempts.set j tL')[j']? = some t →
      t.sent2 ≠ none → ∃ (k' : ℕ) (w : Vec 6 (ZMod 16)) (p : Vec 6 Fq), started' j' = some (k', w, p) ∧ nO'.last = some k')
    (pend : ¬ SignerCorrupt c nL'.roles → ∀ (j' : ℕ) t, (st.attempts.set j tL')[j']? = some t → t.nonce = tL.nonce →
      t.sent1 ≠ none → t.message 1 = none → nL'.live 0 = some j' ∨ (nL'.spent 0 = true ∧ nL'.live 0 = none))
    (pendO : ¬ SignerCorrupt c nL'.roles → AtThree c nL'.roles → ∀ (j' : ℕ) t, (st.attempts.set j tL')[j']? = some t →
      t.nonce = tL.nonce → t.sent1 ≠ none → t.message 1 = none → nO'.spent = false)
    (spl : ¬ SignerCorrupt c nL'.roles → nL'.spent 0 = true → ∀ (j' : ℕ) t, nL'.live 0 = some j' →
      (st.attempts.set j tL')[j']? = some t → t.message 1 ≠ none)
    (hlt : ∀ (i : Signer) (j' : ℕ), nL'.live i = some j' → j' < st.attempts.length)
    (hon : ∀ (i : Signer) (j' : ℕ), nL'.live i = some j' → ∃ t, (st.attempts.set j tL')[j']? = some t ∧ t.nonce = tL.nonce)
    (hsp0 : nL.spent 0 = true → nL'.spent 0 = true) :
    Inv H E c a s piece (st.put j tL' nL' moreL, e')
      ((⟨z.st.put j tS' nS' [], started', opening', count'⟩, ost'), l) := by
  set n := tL.nonce with hn
  have hnS' := hn2
  have attL : ∀ k, (st.attempts.set j tL')[k]? = if k = j then some tL' else st.attempts[k]? := getElem?_set_eq htL
  have attS : ∀ k, (z.st.attempts.set j tS')[k]? = if k = j then some tS' else z.st.attempts[k]? :=
    getElem?_set_eq htS
  have nonL : ∀ k, (st.nonces.set n nL')[k]? = if k = n then some nL' else st.nonces[k]? := getElem?_set_eq hnL
  have nonS : ∀ k, (z.st.nonces.set n nS')[k]? = if k = n then some nS' else z.st.nonces[k]? := getElem?_set_eq hnS
  have nonO : ∀ k, ost'.nonces[k]? = if k = n then some nO' else ost.nonces[k]? := fun k => by
    split_ifs with hk
    · rw [hk]; exact hO2
    · exact hO3 k hk
  -- the other attempts on other nonces are not j
  have notj : ∀ {k : ℕ} {nL2 : NonceRec} {i : Signer} {j' : ℕ}, st.nonces[k]? = some nL2 → k ≠ n →
      nL2.live i = some j' → j' ≠ j := fun {k nL2 i j'} a1 a2 a3 e => by
    obtain ⟨t, ht, htn⟩ := h.liveOn k nL2 i j' a1 a3
    subst e; rw [htL] at ht; cases ht; exact a2 htn.symm
  simp only [State.put, hn1, hn2]
  refine { h with
    lenN := by simp [h.lenN]
    lenNO := by simp [hO1, h.lenNO]
    nonce := ?_
    lenA := by simp [h.lenA]
    lenP := by simp [h.lenP]
    att := ?_
    started := ?_
    startedIff := ?_
    startedOut := ?_
    count := hcount
    last2 := ?_
    last1 := ?_
    last0 := ?_
    pending := ?_
    pendingO := ?_
    spentLive := ?_
    opening3 := ?_
    opening4 := ?_
    log1 := hlog1
    log2 := hlog2
    stopped := hstop
    liveLt := ?_
    liveOn := ?_ }
  all_goals dsimp only
  · intro k n1 n2 n3 a1 a2 a3
    rw [nonL] at a1; rw [nonS] at a2; rw [nonO] at a3
    split_ifs at a1 a2 a3 with hk
    · cases a1; cases a2; cases a3; exact hnr
    · exact h.nonce k n1 n2 n3 a1 a2 a3
  · intro j' t1 t2 a1 a2
    rw [attL] at a1; rw [attS] at a2
    split_ifs at a1 a2 with hj
    · cases a1; cases a2; subst hj
      exact ⟨nL', by rw [hn1, nonL, if_pos rfl], hatt⟩
    · obtain ⟨n1, b1, hr1⟩ := h.att j' t1 t2 a1 a2
      by_cases hk : t1.nonce = n
      · rw [hk, hnL] at b1; cases b1
        exact ⟨nL', by rw [nonL, if_pos hk], hr1.renonce H E c a s piece hroles hX hg hsp0⟩
      · exact ⟨n1, by rw [nonL, if_neg hk]; exact b1, hr1⟩
  · intro j' k w p hs'
    by_cases hj : j' = j
    · subst hj
      obtain ⟨oa, b1, b2, b3, b4⟩ := hstj k w p hs'
      exact ⟨tL', nL', oa, by rw [attL, if_pos rfl], by rw [hn1, nonL, if_pos rfl], b1, b2, b3, b4⟩
    · rw [hs j' hj] at hs'
      obtain ⟨t1, n1, oa, a1, a2, a3, a4, a5, a6⟩ := h.started j' k w p hs'
      by_cases hk : t1.nonce = n
      · rw [hk, hnL] at a2; cases a2
        exact ⟨t1, nL', oa, by rw [attL, if_neg hj]; exact a1, by rw [nonL, if_pos hk], hA k oa a3,
          a4.renonce H E c a s hroles hX, a5, a6⟩
      · exact ⟨t1, n1, oa, by rw [attL, if_neg hj]; exact a1, by rw [nonL, if_neg hk]; exact a2, hA k oa a3, a4, a5, a6⟩
  · intro j' t1 n1 a1 a2
    by_cases hj : j' = j
    · subst hj
      rw [attL, if_pos rfl] at a1; cases a1
      rw [hn1, nonL, if_pos rfl] at a2; cases a2
      exact hsiff
    · rw [attL, if_neg hj] at a1
      rw [hs j' hj]
      by_cases hk : t1.nonce = n
      · rw [nonL, if_pos hk] at a2; cases a2
        rw [started_renonce c hroles]
        exact h.startedIff j' t1 nL a1 (by rw [hk]; exact hnL)
      · rw [nonL, if_neg hk] at a2
        exact h.startedIff j' t1 n1 a1 a2
  · intro j' hj'
    have hjl : j < st.attempts.length := (List.getElem?_eq_some_iff.1 htL).1
    have : j' ≠ j := by simp at hj'; omega
    rw [hs j' this]; exact h.startedOut j' (by simpa using hj')
  · intro k n1 n3 j' a1 a3 hc hl
    rw [nonL] at a1; rw [nonO] at a3
    split_ifs at a1 a3 with hk
    · cases a1; cases a3; exact c2 hc j' hl
    · rw [hs j' (notj a1 hk hl)]; exact h.last2 k n1 n3 j' a1 a3 hc hl
  · intro k n1 n3 j' a1 a3 hc hl
    rw [nonL] at a1; rw [nonO] at a3
    split_ifs at a1 a3 with hk
    · cases a1; cases a3; exact c1 hc j' hl
    · rw [hs j' (notj a1 hk hl)]; exact h.last1 k n1 n3 j' a1 a3 hc hl
  · intro k n1 n3 j' t1 a1 a3 hc hl ht hs2
    rw [nonL] at a1; rw [nonO] at a3
    split_ifs at a1 a3 with hk
    · cases a1; cases a3; exact l0 hc j' t1 hl ht hs2
    · have hj' := notj a1 hk hl
      rw [attL, if_neg hj'] at ht; rw [hs j' hj']; exact h.last0 k n1 n3 j' t1 a1 a3 hc hl ht hs2
  · intro k n1 j' t1 a1 hc ht htk hs1 hm
    rw [nonL] at a1
    split_ifs at a1 with hk
    · cases a1; exact pend hc j' t1 ht (htk.trans hk) hs1 hm
    · by_cases hj : j' = j
      · subst hj; rw [attL, if_pos rfl] at ht; cases ht; exact absurd (htk.symm.trans hn1) hk
      · rw [attL, if_neg hj] at ht; exact h.pending k n1 j' t1 a1 hc ht htk hs1 hm
  · intro k n1 n3 j' t1 a1 a3 hc hat ht htk hs1 hm
    rw [nonL] at a1; rw [nonO] at a3
    split_ifs at a1 a3 with hk
    · cases a1; cases a3; exact pendO hc hat j' t1 ht (htk.trans hk) hs1 hm
    · by_cases hj : j' = j
      · subst hj; rw [attL, if_pos rfl] at ht; cases ht; exact absurd (htk.symm.trans hn1) hk
      · rw [attL, if_neg hj] at ht; exact h.pendingO k n1 n3 j' t1 a1 a3 hc hat ht htk hs1 hm
  · intro k n1 j' t1 a1 hc hsp hl ht
    rw [nonL] at a1
    split_ifs at a1 with hk
    · cases a1; exact spl hc hsp j' t1 hl ht
    · rw [attL, if_neg (notj a1 hk hl)] at ht; exact h.spentLive k n1 j' t1 a1 hc hsp hl ht
  · intro j' t1 n1 a1 a2 hat hs3
    by_cases hj : j' = j
    · subst hj
      rw [attL, if_pos rfl] at a1; cases a1
      rw [hn1, nonL, if_pos rfl] at a2; cases a2
      exact hop3 hat hs3
    · rw [attL, if_neg hj] at a1
      have key : ∃ n0, st.nonces[t1.nonce]? = some n0 ∧ n0.roles = n1.roles := by
        by_cases hk : t1.nonce = n
        · rw [nonL, if_pos hk] at a2; cases a2; exact ⟨nL, by rw [hk]; exact hnL, hroles.symm⟩
        · rw [nonL, if_neg hk] at a2; exact ⟨n1, a2, rfl⟩
      obtain ⟨n0, b0, e0⟩ := key
      obtain ⟨k, w, p, oa, b1, b2, b3⟩ := h.opening3 j' t1 n0 a1 b0 (by simp only [AtThree, e0] at hat ⊢; exact hat) hs3
      exact ⟨k, w, p, oa, by rw [hs j' hj]; exact b1, hA k oa b2, by rw [ho j' hj]; exact b3⟩
  · intro j' t1 n1 o a1 a2 hat hs4
    by_cases hj : j' = j
    · subst hj
      rw [attL, if_pos rfl] at a1; cases a1
      rw [hn1, nonL, if_pos rfl] at a2; cases a2
      exact hop4 o hat hs4
    · rw [attL, if_neg hj] at a1
      have key : ∃ n0, st.nonces[t1.nonce]? = some n0 ∧ n0.roles = n1.roles := by
        by_cases hk : t1.nonce = n
        · rw [nonL, if_pos hk] at a2; cases a2; exact ⟨nL, by rw [hk]; exact hnL, hroles.symm⟩
        · rw [nonL, if_neg hk] at a2; exact ⟨n1, a2, rfl⟩
      obtain ⟨n0, b0, e0⟩ := key
      obtain ⟨k, w, p, oa, b1, b2, b3⟩ :=
        h.opening4 j' t1 n0 o a1 b0 (by simp only [AtThree, e0] at hat ⊢; exact hat) hs4
      exact ⟨k, w, p, oa, by rw [hs j' hj]; exact b1, hA k oa b2, by rw [ho j' hj]; exact b3⟩
  · intro k n1 i j' a1 hl
    rw [nonL] at a1
    split_ifs at a1 with hk
    · cases a1; simpa using hlt i j' hl
    · simpa using h.liveLt k n1 i j' a1 hl
  · intro k n1 i j' a1 hl
    rw [nonL] at a1
    split_ifs at a1 with hk
    · cases a1; obtain ⟨t, ht, htn⟩ := hon i j' hl; exact ⟨t, ht, htn.trans hk.symm⟩
    · obtain ⟨t, ht, htn⟩ := h.liveOn k n1 i j' a1 hl
      exact ⟨t, by rw [attL, if_neg (notj a1 hk hl)]; exact ht, htn⟩
end Nunatak.Protocol
