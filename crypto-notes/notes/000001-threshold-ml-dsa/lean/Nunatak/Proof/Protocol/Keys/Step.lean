import Nunatak.Proof.Protocol.Keys.Shift
/-! # The redraw commutes with the steps that read keys

The steps of the honest signers read a hidden key only to check a true value, where the redraw changes nothing, and they
write no key. So a step on a redrawn state is the redrawn step. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators

variable {M : EtaMac}

section Shift
variable (c : Corruption) (A : Mat) (piece : Party → ModPair) (ds : List Chi) (es : List M.F)

/-- The redraw of attempt `j`. -/
abbrev shiftAt (e : Extra M) (j : ℕ) (n : NonceRec) (t : AttemptRec M) : AttemptRec M :=
  shiftAttempt c A piece (ds.getD (e.batchOf.getD j 0) 0) (es.getD j 0) n t

/-- The redrawn state, without its bookkeeping. -/
abbrev shS (st : State M) (e : Extra M) : State M := (shiftState c A piece ds es (st, e)).1

variable {c A piece ds es}

theorem shiftAttempt_nonce_congr {d : Chi} {e0 : M.F} {n n' : NonceRec} (t : AttemptRec M) (hX : n.X = n'.X)
    (hg : n.g = n'.g) : shiftAttempt c A piece d e0 n t = shiftAttempt c A piece d e0 n' t := by
  simp only [shiftAttempt, shiftKeys, attemptValues, hX, hg]

@[simp] theorem shS_batches (st : State M) (e : Extra M) :
    (shS c A piece ds es st e).batches = st.batches.mapIdx fun b bb => shiftBatch c piece (ds.getD b 0) bb := rfl
@[simp] theorem shS_nonces (st : State M) (e : Extra M) : (shS c A piece ds es st e).nonces = st.nonces := rfl
@[simp] theorem shS_log (st : State M) (e : Extra M) : (shS c A piece ds es st e).log = st.log := rfl

theorem shS_attempts_get (st : State M) (e : Extra M) (j : ℕ) : (shS c A piece ds es st e).attempts[j]? =
    st.attempts[j]?.map fun t => match st.nonces[t.nonce]? with
      | some n => shiftAt c A piece ds es e j n t
      | none => t := by
  simp only [shS, shiftState, List.getElem?_mapIdx]; rfl

theorem find_shift (st : State M) (e : Extra M) (j : ℕ) :
    (shS c A piece ds es st e).find j = (st.find j).map fun tn => (shiftAt c A piece ds es e j tn.2 tn.1, tn.2) := by
  simp only [State.find, shS_attempts_get, shS_nonces]
  cases h : st.attempts[j]? with
  | none => rfl
  | some t =>
    cases hn : st.nonces[t.nonce]? with
    | none => simp [hn]
    | some n => simp [hn, shiftAttempt]

theorem put_shift {st : State M} {e : Extra M} {j : ℕ} {t : AttemptRec M} {n : NonceRec} (hf : st.find j = some (t, n))
    (t2 : AttemptRec M) (n2 : NonceRec) (more : Log) (h1 : t2.nonce = t.nonce) (hX : n2.X = n.X) (hg : n2.g = n.g) :
    shS c A piece ds es (st.put j t2 n2 more) e =
      (shS c A piece ds es st e).put j (shiftAt c A piece ds es e j n2 t2) n2 more := by
  obtain ⟨ht, hn⟩ : st.attempts[j]? = some t ∧ st.nonces[t.nonce]? = some n := by
    simp only [State.find] at hf
    cases h : st.attempts[j]? with
    | none => simp [h] at hf
    | some t' =>
      cases h' : st.nonces[t'.nonce]? with
      | none => simp [h, h'] at hf
      | some n' => simp [h, h'] at hf; obtain ⟨rfl, rfl⟩ := hf; exact ⟨rfl, h'⟩
  have hlen : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 hn).1
  have hjlen : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  simp only [shS, shiftState, State.put]
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_mapIdx, List.getElem?_set]
  by_cases hij : j = i
  · subst hij
    simp only [hjlen, if_true, Option.map_some, List.length_mapIdx, h1, if_pos hlen]
  · simp only [hij, if_false]
    cases hti : st.attempts[i]? with
    | none => rfl
    | some ti =>
      simp only [Option.map_some, Option.some.injEq, h1]
      by_cases hn2 : t.nonce = ti.nonce
      · rw [if_pos hn2, if_pos hlen, ← hn2, hn]
        exact shiftAttempt_nonce_congr ti hX hg
      · rw [if_neg hn2]
/-- Ending a session touches nonces alone, and the redraw reads of a nonce only its pieces and rounding. -/
theorem endSession_shift (st : State M) (e : Extra M) (p : Party) :
    shS c A piece ds es (st.endSession p) e = (shS c A piece ds es st e).endSession p := by
  obtain ⟨bs, ns, ats, lg⟩ := st
  simp only [shS, shiftState, State.endSession, State.mk.injEq, true_and, and_true]
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases h : ats[j]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some]
    cases hn : ns[t.nonce]? with
    | none => rfl
    | some n => exact congrArg some (shiftAttempt_nonce_congr t rfl rfl)

theorem abort_shift (st : State M) (e : Extra M) (c' : Corruption) (roles : Roles) (i : Signer) :
    shS c A piece ds es (st.abort c' roles i) e = (shS c A piece ds es st e).abort c' roles i := by
  unfold State.abort
  split
  · rfl
  · exact endSession_shift st e _

section Fields
variable (e : Extra M) (j : ℕ) (n : NonceRec) (t : AttemptRec M)
@[simp] theorem shiftAt_closed : (shiftAt c A piece ds es e j n t).closed = t.closed := rfl
@[simp] theorem shiftAt_nonce : (shiftAt c A piece ds es e j n t).nonce = t.nonce := rfl
@[simp] theorem shiftAt_P : (shiftAt c A piece ds es e j n t).P = t.P := rfl
@[simp] theorem shiftAt_eta : (shiftAt c A piece ds es e j n t).eta = t.eta := rfl
@[simp] theorem shiftAt_maskedW1 : (shiftAt c A piece ds es e j n t).maskedW1 = t.maskedW1 := rfl
@[simp] theorem shiftAt_tag : (shiftAt c A piece ds es e j n t).tag = t.tag := rfl
@[simp] theorem shiftAt_message : (shiftAt c A piece ds es e j n t).message = t.message := rfl
@[simp] theorem shiftAt_challenge : (shiftAt c A piece ds es e j n t).challenge = t.challenge := rfl
@[simp] theorem shiftAt_topHeard : (shiftAt c A piece ds es e j n t).topHeard = t.topHeard := rfl
@[simp] theorem shiftAt_sent1 : (shiftAt c A piece ds es e j n t).sent1 = t.sent1 := rfl
@[simp] theorem shiftAt_sent2 : (shiftAt c A piece ds es e j n t).sent2 = t.sent2 := rfl
@[simp] theorem shiftAt_sent3 : (shiftAt c A piece ds es e j n t).sent3 = t.sent3 := rfl
@[simp] theorem shiftAt_sent4 : (shiftAt c A piece ds es e j n t).sent4 = t.sent4 := rfl
@[simp] theorem shiftAt_roles : (shiftAt c A piece ds es e j n t).batch.roles = t.batch.roles := rfl
@[simp] theorem shiftAt_keyTag : (shiftAt c A piece ds es e j n t).batch.keyTag = t.batch.keyTag := rfl
@[simp] theorem proverTag_shiftAt (ch : Fin 256 → ℤ) (i : Signer) :
    proverTag (shiftAt c A piece ds es e j n t) ch i = proverTag t ch i := rfl
@[simp] theorem responseAt_shiftAt (A' : Mat) (piece' : Party → ModPair) (n' : NonceRec) (ch : Fin 256 → ℤ) (K : Piece) :
    responseAt A' piece' n' (shiftAt c A piece ds es e j n t) ch K = responseAt A' piece' n' t ch K := rfl
end Fields

section Steps
variable (W : World) (a : Rho × Mat) (s : Pair)

theorem parties_step1_shift (st : State M) (e : Extra M) (j : ℕ) (msg : Bytes) :
    parties W c a s piece (.inr (.step1 j msg)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.step1 j msg)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some]
    by_cases h1 : ¬c.At n.roles 1 ∧ t.message 0 = none ∧ n.spent 0 = false ∧ n.live 0 = none
    · simp only [shiftAt_message, shiftAt_eta, shiftAt_tag, h1, not_false_eq_true, and_self, if_true, map_pure]
      rw [put_shift hf] <;> rfl
    · simp only [shiftAt_message, h1, if_false, map_pure]
end Steps
section Checks
variable (W : World) (a : Rho × Mat) (s : Pair)

theorem falseRec_shift (x : Ask M) (st : State M) (e : Extra M) :
    falseRec c A piece x (shS c A piece ds es st e) = falseRec c A piece x st := by
  cases x <;> simp only [falseRec, find_shift] <;>
    (cases st.find _ with
      | none => rfl
      | some tn => (simp only [Option.map_some, shiftAt_message, shiftAt_eta, shiftAt_challenge, shiftAt_topHeard,
          responseAt_shiftAt]) <;> rfl)

theorem refuse_shift (x : Ask M) (st : State M) (e : Extra M) :
    refuse x (shS c A piece ds es st e) = (refuse x st).map fun r => (r.1, shS c A piece ds es r.2 e) := by
  cases x <;> simp only [refuse, find_shift, Option.map_none] <;>
    (cases hf : st.find _ with
      | none => rfl
      | some tn =>
        obtain ⟨t, n⟩ := tn
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        first
          | (rw [endSession_shift, put_shift hf] <;> rfl)
          | rw [endSession_shift])
end Checks
section Checks2
theorem hiddenAt_eq_some0 (roles : Roles) : hiddenAt c roles = some 0 ↔ c.At roles 1 := by
  unfold hiddenAt; split_ifs with h1 h2 <;> simp [h1]

theorem hiddenAt_eq_some1 (roles : Roles) : hiddenAt c roles = some 1 ↔ c.At roles 2 := by
  unfold hiddenAt; split_ifs with h1 h2
  · simp only [Option.some.injEq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, false_iff]
    intro h; have := h1.2.symm.trans h.2; exact absurd this (by decide)
  · simp [h2]
  · simp [h2]

variable (e : Extra M) (j : ℕ) (n : NonceRec) (t : AttemptRec M)

/-- A check of a value under the tag on `η` reads the same on a redrawn attempt, if the value is true where the key is
hidden. -/
theorem etaCheck_shift (hr : n.roles = t.batch.roles) (i : Signer) (v : Eta) (h : hiddenAt c n.roles = some i → v = t.eta i) :
    M.tag ((shiftAt c A piece ds es e j n t).key i).2.2 v = M.tag (t.key i).2.2 v := by
  by_cases hi : hiddenAt c t.batch.roles = some i
  · rw [h (hr ▸ hi)]; exact etaTag_shift hi
  · rw [(shiftAttempt_key_ne hi).1]

/-- A check of a pair of values under the vector tag reads the same on a redrawn attempt, if the pair is true where the key
is hidden. -/
theorem expCheck_shift (hr : n.roles = t.batch.roles) (i : Signer) (ch : Fin 256 → ℤ) (v : ModPair)
    (h : hiddenAt c n.roles = some i → v = responseAt A piece n t ch (pieceOf i)) :
    expectedTag (shiftAt c A piece ds es e j n t) ch i v = expectedTag t ch i v := by
  by_cases hi : hiddenAt c t.batch.roles = some i
  · rw [expectedTag_shift hi, h (hr ▸ hi)]
    simp only [responseAt, responsePiece, attemptValues, hr, sub_self, applyChi_zero_right, add_zero]
  · have := shiftAttempt_key_ne (A := A) (piece := piece) (d := ds.getD (e.batchOf.getD j 0) 0) (e0 := es.getD j 0)
      (n := n) hi
    simp only [expectedTag, this.1, this.2]
end Checks2
section Steps2
variable (W : World) (a : Rho × Mat) (s : Pair)

theorem parties_step2_shift (st : State M) (e : Extra M) (j : ℕ) (msg : Bytes) (m : Msg1 M)
    (hr : ∀ t n, st.find j = some (t, n) → n.roles = t.batch.roles)
    (hv : ∀ t n, st.find j = some (t, n) → c.At n.roles 1 → t.message 1 = none → n.spent 1 = false → m.1 = t.eta 0) :
    parties W c a s piece (.inr (.step2 j msg m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.step2 j msg m)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_sent1, shiftAt_message]
    by_cases h1 : ¬c.At n.roles 2 ∧ t.message 1 = none ∧ n.spent 1 = false
    · simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
      cases hm : received (c.At n.roles 1) m t.sent1 with
      | none =>
        simp only [map_pure]
        rw [abort_shift, put_shift hf] <;> rfl
      | some m' =>
        simp only
        have hk : M.tag ((shiftAt c a.2 piece ds es e j n t).key 0).2.2 m'.1 = M.tag (t.key 0).2.2 m'.1 := by
          refine etaCheck_shift e j n t (hr t n hf) 0 m'.1 fun hh => ?_
          have hc : c.At n.roles 1 := (hiddenAt_eq_some0 _).1 hh
          simp only [received, hc, if_true, Option.some.injEq] at hm
          subst hm
          exact hv t n hf hc h1.2.1 h1.2.2
        simp only [hk, shiftAt_maskedW1, shiftAt_eta, shiftAt_tag, responseAt_shiftAt]
        by_cases h2 : (c.At n.roles 1 ∨ t.message 0 = some msg) ∧ m'.2 = M.tag (t.key 0).2.2 m'.1
        · simp only [h2, not_false_eq_true, and_self, if_true, true_and, and_true]
          simp only [map_bind, map_pure]
          refine congrArg _ (funext fun mu => congrArg _ (funext fun ch => ?_))
          rw [put_shift hf] <;> rfl
        · simp only [h2, if_false]
          simp only [map_pure]
          rw [abort_shift, put_shift hf] <;> rfl
    · simp only [h1, if_false]
      simp only [map_pure, abort_shift]
end Steps2
@[simp] theorem logEntry_shiftAt (W : World) (a : Rho × Mat) (s : Pair) (e : Extra M) (j : ℕ) (n n' : NonceRec)
    (t : AttemptRec M) (msg : Bytes) :
    logEntry W c a s n' (shiftAt c a.2 piece ds es e j n t) msg = logEntry W c a s n' t msg := rfl

section Steps3
variable (W : World) (a : Rho × Mat) (s : Pair)

theorem parties_step3_shift (st : State M) (e : Extra M) (j : ℕ) (m : Msg2 M)
    (hr : ∀ t n, st.find j = some (t, n) → n.roles = t.batch.roles)
    (hv : ∀ t n, st.find j = some (t, n) → c.At n.roles 2 → t.message 0 ≠ none → n.live 0 = some j →
      n.spent 0 = false → m.1 = t.eta 1) :
    parties W c a s piece (.inr (.step3 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.step3 j m)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_sent2, shiftAt_message]
    cases hm : received (c.At n.roles 2) m t.sent2 with
    | none => simp [abort_shift]
    | some m' =>
      cases hmsg : t.message 0 with
      | none => simp [abort_shift]
      | some msg =>
        simp only
        by_cases h1 : ¬c.At n.roles 1 ∧ n.live 0 = some j ∧ n.spent 0 = false
        · have hk : M.tag ((shiftAt c a.2 piece ds es e j n t).key 1).2.2 m'.1 = M.tag (t.key 1).2.2 m'.1 := by
            refine etaCheck_shift e j n t (hr t n hf) 1 m'.1 fun hh => ?_
            have hc : c.At n.roles 2 := (hiddenAt_eq_some1 _).1 hh
            simp only [received, hc, if_true, Option.some.injEq] at hm
            subst hm
            exact hv t n hf hc (by rw [hmsg]; simp) h1.2.1 h1.2.2
          simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
          simp only [hk, shiftAt_maskedW1, shiftAt_eta]
          by_cases h2 : m'.2.1 = M.tag (t.key 1).2.2 m'.1
          · simp only [h2, not_false_eq_true, and_self, if_true, true_and, and_true]
            simp only [map_bind, map_pure, responseAt_shiftAt, proverTag_shiftAt]
            refine congrArg _ (funext fun mu => congrArg _ (funext fun ch => ?_))
            split
            · rename_i h3
              simp only [h3, if_true, logEntry_shiftAt, map_bind, map_pure]
              refine congrArg _ (funext fun more => ?_)
              rw [put_shift hf] <;> rfl
            · rename_i h3
              simp only [h3, if_false]
              by_cases hd : EarlyRule.drops m'.2.2
              · simp only [hd, if_true, map_pure, abort_shift]
              · simp only [hd, if_false, map_pure]
                rw [put_shift hf] <;> rfl
          · simp only [h2, if_false]
            simp only [map_pure, abort_shift]
        · simp only [h1, if_false]
          simp only [map_pure, abort_shift]

theorem parties_step4_shift (st : State M) (e : Extra M) (j : ℕ) (m : Msg3)
    (hr : ∀ t n, st.find j = some (t, n) → n.roles = t.batch.roles)
    (hv : ∀ t n msg ch, st.find j = some (t, n) → t.message 1 = some msg → t.challenge 1 = some ch → c.At n.roles 1 →
      n.live 1 = some j → n.spent 1 = false → m.1 = responseAt a.2 piece n t ch.2.2 0) :
    parties W c a s piece (.inr (.step4 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.step4 j m)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_sent3, shiftAt_message, shiftAt_challenge]
    cases hm : received (c.At n.roles 1) m t.sent3 with
    | none => simp [abort_shift]
    | some m' =>
      cases hmsg : t.message 1 with
      | none => simp [abort_shift]
      | some msg =>
        cases hch : t.challenge 1 with
        | none => simp [abort_shift]
        | some ch =>
          simp only
          by_cases h1 : ¬c.At n.roles 2 ∧ n.live 1 = some j ∧ n.spent 1 = false
          · have hk : expectedTag (shiftAt c a.2 piece ds es e j n t) ch.2.2 0 m'.1 = expectedTag t ch.2.2 0 m'.1 := by
              refine expCheck_shift e j n t (hr t n hf) 0 ch.2.2 m'.1 fun hh => ?_
              have hc : c.At n.roles 1 := (hiddenAt_eq_some0 _).1 hh
              simp only [received, hc, if_true, Option.some.injEq] at hm
              subst hm
              exact hv t n msg ch hf hmsg hch hc h1.2.1 h1.2.2
            simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
            simp only [hk]
            by_cases h2 : m'.2 = expectedTag t ch.2.2 0 m'.1
            · simp only [h2, not_false_eq_true, and_self, if_true, true_and, and_true]
              simp only [map_bind, map_pure, responseAt_shiftAt, logEntry_shiftAt]
              refine congrArg _ (funext fun more => ?_)
              split
              · rename_i h3
                simp only [h3, if_true, map_pure, proverTag_shiftAt, shiftAt_P]
                rw [put_shift hf] <;> rfl
              · rename_i h3
                simp only [h3, if_false, map_pure]
                rw [put_shift hf] <;> rfl
            · simp only [h2, if_false]
              simp only [map_pure, abort_shift]
          · simp only [h1, if_false]
            simp only [map_pure, abort_shift]

theorem parties_step5_shift (st : State M) (e : Extra M) (j : ℕ) (m : Option Msg4)
    (hr : ∀ t n, st.find j = some (t, n) → n.roles = t.batch.roles)
    (hv : ∀ t n msg ch hi lo psi tag u mask, st.find j = some (t, n) → t.message 0 = some msg →
      t.challenge 0 = some ch → t.topHeard = some hi → m = some (lo, psi, tag, u, mask) → c.At n.roles 2 →
      n.live 0 = some j → n.spent 0 = true → (psi, joinBits hi lo) = responseAt a.2 piece n t ch.2.2 1) :
    parties W c a s piece (.inr (.step5 j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.step5 j m)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_sent4, shiftAt_message, shiftAt_challenge, shiftAt_topHeard]
    cases hm : received (c.At n.roles 2) m t.sent4 with
    | none => simp [abort_shift]
    | some m' =>
      cases hmsg : t.message 0 with
      | none => simp [abort_shift]
      | some msg =>
        cases hch : t.challenge 0 with
        | none => simp [abort_shift]
        | some ch =>
          cases hhi : t.topHeard with
          | none => simp [abort_shift]
          | some hi =>
            simp only
            by_cases h1 : ¬c.At n.roles 1 ∧ n.live 0 = some j ∧ n.spent 0 = true
            · simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
              have hp := put_shift (c := c) (A := a.2) (piece := piece) (ds := ds) (es := es) (e := e) hf t
                (n.serve 0 none) [] rfl rfl rfl
              cases m' with
              | none => simp only [map_pure]; rw [hp]; rfl
              | some w =>
                obtain ⟨lo, psi, tag, u, mask⟩ := w
                have hk : expectedTag (shiftAt c a.2 piece ds es e j n t) ch.2.2 1 (psi, joinBits hi lo) =
                    expectedTag t ch.2.2 1 (psi, joinBits hi lo) := by
                  refine expCheck_shift e j n t (hr t n hf) 1 ch.2.2 _ fun hh => ?_
                  have hc : c.At n.roles 2 := (hiddenAt_eq_some1 _).1 hh
                  simp only [received, hc, if_true, Option.some.injEq] at hm
                  exact hv t n msg ch hi lo psi tag u mask hf hmsg hch hhi hm hc h1.2.1 h1.2.2
                simp only [hk, responseAt_shiftAt, shiftAt_P]
                by_cases h2 : InRange hi lo ∧ MaskRange mask ∧ tag = expectedTag t ch.2.2 1 (psi, joinBits hi lo)
                · simp only [h2, not_false_eq_true, and_self, if_true, true_and, and_true]
                  split_ifs with h3
                  · simp only [h3, and_self, if_true, map_bind]
                    refine congrArg _ (funext fun b => ?_)
                    split_ifs with h4
                    · simp only [h4, and_self, if_true, map_pure]; rw [hp]; rfl
                    · simp only [h4, if_false, map_pure, abort_shift]
                  · simp only [h3, if_false, map_pure, abort_shift]
                · simp only [h2, if_false]
                  simp only [map_pure, abort_shift]
            · simp only [h1, if_false]
              simp only [map_pure, abort_shift]

theorem parties_close_shift (st : State M) (e : Extra M) (j : ℕ) :
    parties W c a s piece (.inr (.close j)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.close j)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_closed]
    by_cases h1 : ¬c.At n.roles 2 ∧ (c.At n.roles 1 ∨ t.closed = true) ∧ n.live 1 = some j ∧ n.spent 1 = false
    · simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
      simp only [map_pure]
      rw [put_shift hf] <;> rfl
    · simp only [h1, if_false]
      simp only [map_pure, abort_shift]

theorem parties_skip_shift (st : State M) (e : Extra M) (j : ℕ) (m : Msg3) :
    parties W c a s piece (.inr (.skip j m)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.skip j m)) st := by
  simp only [parties, find_shift]
  cases hf : st.find j with
  | none => simp
  | some tn =>
    obtain ⟨t, n⟩ := tn
    simp only [Option.map_some, shiftAt_sent3]
    cases hm : received (c.At n.roles 1) m t.sent3 with
    | none => simp [abort_shift]
    | some m' =>
      simp only
      by_cases h1 : ¬c.At n.roles 2 ∧ n.live 1 = some j ∧ n.spent 1 = false
      · simp only [h1, not_false_eq_true, and_self, if_true, true_and, and_true]
        simp only [map_pure]
        rw [put_shift hf] <;> rfl
      · simp only [h1, if_false]
        simp only [map_pure, abort_shift]

theorem parties_abandon_shift (st : State M) (e : Extra M) (p : Party) :
    parties W c a s piece (.inr (.abandon p)) (shS c a.2 piece ds es st e) =
      (fun r => (r.1, shS c a.2 piece ds es r.2 e)) <$> parties W c a s piece (.inr (.abandon p)) st := by
  simp only [parties, map_pure, endSession_shift]
end Steps3
end Shift
end Nunatak.Protocol
