import Nunatak.Proof.Protocol.Couple.Nonce
import Nunatak.Proof.Protocol.Couple.Unif
/-! # The step that prepares an attempt -/
noncomputable section
set_option linter.unusedSimpArgs false
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common

variable (H : Bytes → Out) (E : Rho → Mat) {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair)
  (piece named : Party → ModPair)

theorem coupled_map {γ X Y : Type} {Rel : X → Y → Prop} (μ : PMF γ) (fL : γ → X) (fO : γ → Y)
    (h : ∀ g, Rel (fL g) (fO g)) {pL : PMF X} {pO : PMF Y} (hL : pL = μ.map fL) (hO : pO = μ.map fO) :
    Coupled Rel 1 0 pL pO :=
  hL ▸ hO ▸ Coupled.of_joint (μ.map fun g => (fL g, fO g)) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl)
    fun r hr => by obtain ⟨g, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h g

section Proj
variable {c : Corruption} {A : Mat} {b : BatchRec} {k : ℕ} {n : NonceRec} {P : Piece → AttemptPiece} {eta : Signer → Eta}
  {m : Eta} {named uniform : Signer → AttemptKey M} {given : Signer → AttemptTags M}
@[simp] theorem newAttempt_batch : (newAttempt c A b k n P eta m named uniform given).batch = b := rfl
@[simp] theorem newAttempt_nonce : (newAttempt c A b k n P eta m named uniform given).nonce = k := rfl
@[simp] theorem newAttempt_P : (newAttempt c A b k n P eta m named uniform given).P = P := rfl
@[simp] theorem newAttempt_eta : (newAttempt c A b k n P eta m named uniform given).eta = eta := rfl
@[simp] theorem newAttempt_maskedW1 : (newAttempt c A b k n P eta m named uniform given).maskedW1 = m := rfl
@[simp] theorem newAttempt_key :
    (newAttempt c A b k n P eta m named uniform given).key = macKeys (c.role n.roles) named uniform := rfl
theorem newAttempt_tag : (newAttempt c A b k n P eta m named uniform given).tag = fun i =>
    if c.At n.roles 0 then given i else attemptTags (b.key i).1 (macKeys (c.role n.roles) named uniform i)
      (xi (n.X (pieceOf i)), xi' A n.g (pieceOf i) (n.X (pieceOf i)) (P (pieceOf i))) (eta i) := rfl
@[simp] theorem newAttempt_message : (newAttempt c A b k n P eta m named uniform given).message = fun _ => none := rfl
@[simp] theorem newAttempt_challenge : (newAttempt c A b k n P eta m named uniform given).challenge = fun _ => none := rfl
@[simp] theorem newAttempt_topHeard : (newAttempt c A b k n P eta m named uniform given).topHeard = none := rfl
@[simp] theorem newAttempt_sent1 : (newAttempt c A b k n P eta m named uniform given).sent1 = none := rfl
@[simp] theorem newAttempt_sent2 : (newAttempt c A b k n P eta m named uniform given).sent2 = none := rfl
@[simp] theorem newAttempt_sent3 : (newAttempt c A b k n P eta m named uniform given).sent3 = none := rfl
@[simp] theorem newAttempt_sent4 : (newAttempt c A b k n P eta m named uniform given).sent4 = none := rfl
@[simp] theorem newAttempt_closed : (newAttempt c A b k n P eta m named uniform given).closed = false := rfl
end Proj

theorem Inv.append_attempt {st : State M} {e : Extra M} {z : SimState M} {ost : Nunatak.State} {l : List AttemptPiece}
    (h : Inv H E c a s piece (st, e) ((z, ost), l)) (tL tS : AttemptRec M) (p : AttemptPiece) (nL : NonceRec)
    (hn : st.nonces[tL.nonce]? = some nL) (hr : AttRel H E c a s piece nL tL tS p)
    (hm : tL.message = fun _ => none) (hc : tL.challenge = fun _ => none) (h1 : tL.sent1 = none) (h2 : tL.sent2 = none)
    (h3 : tL.sent3 = none) (h4 : tL.sent4 = none) (e' : Extra M) :
    Inv H E c a s piece ({ st with attempts := st.attempts ++ [tL] }, e')
      (({ z with st := { z.st with attempts := z.st.attempts ++ [tS] } }, ost), l ++ [p]) := by
  have hl : l.length = st.attempts.length := h.lenP
  have old : ∀ {j : ℕ} {t : AttemptRec M}, (st.attempts ++ [tL])[j]? = some t → j ≠ st.attempts.length →
      st.attempts[j]? = some t := fun {j t} ht hj => by
    rw [getElem?_append_one] at ht
    split_ifs at ht <;> simp_all
  have isNew : ∀ {j : ℕ} {t : AttemptRec M}, (st.attempts ++ [tL])[j]? = some t → ¬ j < st.attempts.length →
      j = st.attempts.length ∧ t = tL := fun {j t} ht hj => by
    rw [getElem?_append_one, if_neg hj] at ht
    by_cases a2 : j = st.attempts.length
    · rw [if_pos a2] at ht; cases ht; exact ⟨a2, rfl⟩
    · rw [if_neg a2] at ht; cases ht
  refine { h with
    lenA := by simp [h.lenA]
    lenP := by simp [hl]
    att := ?_
    started := ?_
    startedIff := ?_
    startedOut := ?_
    last0 := ?_
    pending := ?_
    pendingO := ?_
    spentLive := ?_
    opening3 := ?_
    opening4 := ?_
    liveLt := ?_
    liveOn := ?_ }
  · intro j t1 t2 a1 a2
    simp only [getElem?_append_one, ← h.lenA] at a1 a2
    split_ifs at a1 a2 with b1 b2
    · obtain ⟨n1, hn1, hr1⟩ := h.att j t1 t2 a1 a2
      refine ⟨n1, hn1, ?_⟩
      have hj : j < l.length := hl ▸ b1
      rw [List.getD_eq_getElem?_getD, getElem?_append_of (List.getElem?_eq_getElem hj) [p], Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hr1
      exact hr1
    · cases a1; cases a2; subst b2
      refine ⟨nL, hn, ?_⟩
      rw [List.getD_eq_getElem?_getD, ← hl]; simpa using hr
  · intro j k w q hs
    obtain ⟨t1, n1, oa, a1, a2, a3, a4, a5, a6⟩ := h.started j k w q hs
    exact ⟨t1, n1, oa, getElem?_append_of a1 _, a2, a3, a4, a5, a6⟩
  · intro j t1 n1 a1 a2
    by_cases hj : j < st.attempts.length
    · exact h.startedIff j t1 n1 (old a1 (Nat.ne_of_lt hj)) a2
    · obtain ⟨rfl, rfl⟩ := isNew a1 hj
      rw [h.startedOut _ le_rfl]
      simp [Started, hm, hc]
  · intro j hj
    exact h.startedOut j (le_trans (by simp) hj)
  · intro k n1 n3 j t1 a1 a3 a2 a4 a5 a6
    by_cases hj : j < st.attempts.length
    · exact h.last0 k n1 n3 j t1 a1 a3 a2 a4 (old a5 (Nat.ne_of_lt hj)) a6
    · obtain ⟨rfl, rfl⟩ := isNew a5 hj; exact absurd h2 a6
  · intro k n1 j t1 a1 a2 a3 a4 a5 a6
    by_cases hj : j < st.attempts.length
    · exact h.pending k n1 j t1 a1 a2 (old a3 (Nat.ne_of_lt hj)) a4 a5 a6
    · obtain ⟨rfl, rfl⟩ := isNew a3 hj; exact absurd h1 a5
  · intro k n1 n3 j t1 a1 a3 a2 hat a4 a5 a6 a7
    by_cases hj : j < st.attempts.length
    · exact h.pendingO k n1 n3 j t1 a1 a3 a2 hat (old a4 (Nat.ne_of_lt hj)) a5 a6 a7
    · obtain ⟨rfl, rfl⟩ := isNew a4 hj; exact absurd h1 a6
  · intro k n1 j t1 a1 a2 a3 a4 a5
    by_cases hj : j < st.attempts.length
    · exact h.spentLive k n1 j t1 a1 a2 a3 a4 (old a5 (Nat.ne_of_lt hj))
    · exact absurd (h.liveLt k n1 0 j a1 a4) hj
  · intro j t1 n1 a1 a2 a3 a4
    by_cases hj : j < st.attempts.length
    · exact h.opening3 j t1 n1 (old a1 (Nat.ne_of_lt hj)) a2 a3 a4
    · obtain ⟨rfl, rfl⟩ := isNew a1 hj; exact absurd h3 a4
  · intro j t1 n1 o a1 a2 a3 a4
    by_cases hj : j < st.attempts.length
    · exact h.opening4 j t1 n1 o (old a1 (Nat.ne_of_lt hj)) a2 a3 a4
    · obtain ⟨rfl, rfl⟩ := isNew a1 hj; rw [h4] at a4; cases a4
  · intro k n1 i j a1 a2
    exact lt_of_lt_of_le (h.liveLt k n1 i j a1 a2) (by simp)
  · intro k n1 i j a1 a2
    obtain ⟨t, ht, htn⟩ := h.liveOn k n1 i j a1 a2
    exact ⟨t, getElem?_append_of ht _, htn⟩

theorem masked_shift {roles : Roles} (hsc : SignerCorrupt c roles) (eta : Signer → Eta) (w : Eta) (x : Eta) :
    w + etaValues (c.role roles) eta x 0 + etaValues (c.role roles) eta x 1 =
      (w + etaValues (c.role roles) eta 0 0 + etaValues (c.role roles) eta 0 1) + x := by
  rcases hsc with h1 | h2
  · simp only [etaValues, h1.2]
    simp (config := {decide := true})
  · simp only [etaValues, h2.2]
    simp (config := {decide := true})
    abel

/-- The draws of the simulator from those of the ideal parties, when a signer is corrupt: the mask `ŵ₁` is the ideal
one, and the simulator's own uniform `η` is a fresh draw. -/
def drawsSC (t : AttemptPiece → Eta) : AttemptPiece × Eta × (Signer → AttemptKey M) × Eta ≃
    Eta × Eta × (Signer → AttemptKey M) × AttemptPiece where
  toFun x := (x.2.2.2, t x.1 + x.2.1, x.2.2.1, x.1)
  invFun y := (y.2.2.2, y.2.1 - t y.2.2.2, y.2.2.1, y.1)
  left_inv x := by simp
  right_inv y := by simp

/-- The same when no signer is corrupt: the simulator's uniform `η` is the ideal one, and its mask a fresh draw. -/
def drawsNC : AttemptPiece × Eta × (Signer → AttemptKey M) × Eta ≃
    Eta × Eta × (Signer → AttemptKey M) × AttemptPiece where
  toFun x := (x.2.1, x.2.2.2, x.2.2.1, x.1)
  invFun y := (y.2.2.2, y.1, y.2.2.1, y.2.1)
  left_inv x := rfl
  right_inv y := rfl

theorem etaValues_ne {r : Role} {eta : Signer → Eta} {x : Eta} {i : Signer} (hi : pieceOf i ≠ lackedBy r) :
    etaValues r eta x i = eta i := if_neg hi

theorem reply_of_attRel {nL : NonceRec} {tL tS : AttemptRec M} {p : AttemptPiece}
    (hr : AttRel H E c a s piece nL tL tS p) :
    Option.map (fun x => (tL.maskedW1, x)) (c.entry nL.roles tL.tag) =
      Option.map (fun x => (tS.maskedW1, x)) (c.entry nL.roles tS.tag) := by
  simp only [Corruption.entry]
  split_ifs with h1 h2
  · rw [hr.maskedS (Or.inl h1), hr.tagS 0 (by rw [hid, h1.2]; decide)]
  · rw [hr.maskedS (Or.inr h2), hr.tagS 1 (by rw [hid, h2.2]; decide)]
  · rfl

theorem attRel_new {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) {b k : ℕ} {bL bS : BatchRec} {nL nS : NonceRec} {nO : Nunatak.NonceRec}
    (hbL : u.1.batches[b]? = some bL) (hb : BatchRel c bL bS) (hn : NonceRel c nL nS nO) (hr : bL.roles = nL.roles)
    (P : Piece → AttemptPiece) (eta : Signer → Eta) (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M)
    (p : AttemptPiece) (e e' m : Eta) (κ : Signer → AttemptKey M)
    (hm : SignerCorrupt c nL.roles → m = w1Of (x's a.2 nL.X (fun K => maskImage a.2 (update P (hid c nL.roles) p K))
          fun K => dither'Of (update P (hid c nL.roles) p K)) +
        etaValues (c.role nL.roles) eta e 0 + etaValues (c.role nL.roles) eta e 1)
    (he : ¬ SignerCorrupt c nL.roles → e' = e) :
    AttRel H E c a s piece nL
      (newAttempt c a.2 bL k nL (update P (hid c nL.roles) p) (etaValues (c.role nL.roles) eta e)
        (w1Of (x's a.2 nL.X (fun K => maskImage a.2 (update P (hid c nL.roles) p K))
          fun K => dither'Of (update P (hid c nL.roles) p K)) +
          etaValues (c.role nL.roles) eta e 0 + etaValues (c.role nL.roles) eta e 1) keys κ tags)
      (newAttempt c a.2 bS k nS P (etaValues (c.role nS.roles) eta e') m keys κ tags) p := by
  have hrs : nS.roles = nL.roles := hn.roles.symm
  have etaEq : ∀ i, (pieceOf i ≠ hid c nL.roles ∨ ¬ SignerCorrupt c nL.roles) →
      etaValues (c.role nL.roles) eta e i = etaValues (c.role nS.roles) eta e' i := fun i hi => by
    rw [hrs]
    rcases hi with hi | hi
    · rw [etaValues_ne hi, etaValues_ne hi]
    · rw [he hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [newAttempt_batch, newAttempt_nonce, newAttempt_P, newAttempt_eta, newAttempt_maskedW1, newAttempt_key,
      newAttempt_message, newAttempt_challenge, newAttempt_topHeard, newAttempt_sent1, newAttempt_sent2, newAttempt_sent3,
      newAttempt_sent4, newAttempt_closed]
  · exact hb
  · exact hr
  · exact fun K hK => update_of_ne hK _ _
  · exact update_self _ _ _
  · exact etaEq
  · simp only [trueW1, newAttempt_P]
  · exact fun hs => (hm hs).symm
  · rw [hrs]
  · intro h0; rw [newAttempt_tag, newAttempt_tag, hrs]; funext i; simp only [if_pos h0]
  · intro i hi
    rw [newAttempt_tag, newAttempt_tag, hrs]
    simp only
    split_ifs with h0
    · rfl
    · rw [hb.key, ← hn.XS _ hi, ← hn.g, update_of_ne hi, etaEq i (Or.inl hi), hrs]
  · intro h0 i; rw [newAttempt_tag]; simp only [newAttempt_batch, newAttempt_key, newAttempt_P, newAttempt_eta, if_neg h0]
  · intro h0 i
    have := h.batchTrue b bL i hbL (by rw [hr]; exact h0)
    rw [hr] at this; exact this
  · intro h0 i; rw [newAttempt_tag, hrs]; simp only [if_neg h0, newAttempt_key, newAttempt_eta, hrs, attemptTags]
  · intro i w ch hc; cases hc
  · intro e; exact absurd rfl e
  · intro _ e; exact absurd rfl e
  · intro e; exact absurd rfl e
  · intro e; exact absurd rfl e
  · intro _ e; exact absurd rfl e
  · intro e; exact absurd rfl e
  · intro _ e; exact absurd rfl e
  · intro _ e; exact absurd rfl e
  · intro e; exact absurd rfl e
  · intro _ e; exact absurd rfl e
  · intro m e; cases e
  · intro m e; cases e
  · intro _ hi m e; cases e
  · intro m w ch e; cases e
  · intro o w ch e; cases e
  · intro e; exact absurd rfl e

theorem Inv.extra {u : State M × Extra M} {v : (SimState M × Nunatak.State) × List AttemptPiece}
    (h : Inv H E c a s piece u v) (e' : Extra M) : Inv H E c a s piece (u.1, e') ((v.1.1, v.1.2), v.2) := { h with }

/-- **A prepared attempt.** -/
theorem coupled_prepare (hpn : ∀ p, p ≠ c.party → piece p = named p) (b k : ℕ) (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (keys : Signer → AttemptKey M) (tags : Signer → AttemptTags M) (u : State M × Extra M)
    (v : (SimState M × Nunatak.State) × List AttemptPiece) (h : Inv H E c a s piece u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv H E c a s piece r.2 r'.2) 1 0
      (hostIX H E c a s piece (.inr (.prepare b k P eta keys tags)) u)
      (hostP H E c a s named (.inr (.prepare b k P eta keys tags)) v) := by
  rw [hostIX_eq, hostP_eq]
  simp only [partiesI, falseRec, refuse, parties, simulator]
  cases hbL : u.1.batches[b]? with
  | none =>
    have hbS : v.1.1.st.batches[b]? = none := by
      rw [List.getElem?_eq_none_iff] at hbL ⊢; rw [← h.lenB]; exact hbL
    simp only [hbS]
    simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
    simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h.extra H E c a s piece _⟩
  | some bL =>
  obtain ⟨bS, hbS⟩ : ∃ bS, v.1.1.st.batches[b]? = some bS := by
    have := (List.getElem?_eq_some_iff.1 hbL).1; rw [h.lenB] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  cases hnL : u.1.nonces[k]? with
  | none =>
    have hnS : v.1.1.st.nonces[k]? = none := by
      rw [List.getElem?_eq_none_iff] at hnL ⊢; rw [← h.lenN]; exact hnL
    simp only [hbS, hnS]
    simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
    simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h.extra H E c a s piece _⟩
  | some nL =>
  obtain ⟨nS, hnS⟩ : ∃ nS, v.1.1.st.nonces[k]? = some nS := by
    have := (List.getElem?_eq_some_iff.1 hnL).1; rw [h.lenN] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  obtain ⟨nO, hnO⟩ : ∃ nO, v.1.2.nonces[k]? = some nO := by
    have := (List.getElem?_eq_some_iff.1 hnL).1; rw [h.lenNO] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have hb := h.batch b bL bS hbL hbS
  have hn := h.nonce k nL nS nO hnL hnS hnO
  by_cases hr : bL.roles = nL.roles
  swap
  · have hr' : ¬ bS.roles = nS.roles := by rw [← hb.roles, ← hn.roles]; exact hr
    simp only [hbS, hnS, hr, hr', if_false]
    simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
    simp only [grow, lt_self_iff_false, if_false, PMF.pure_map]
    exact Coupled.pure ⟨rfl, h.extra H E c a s piece _⟩
  have hr' : bS.roles = nS.roles := by rw [← hb.roles, ← hn.roles]; exact hr
  simp only [hbS, hnS, hr, hr', if_true]
  simp only [serve_seq, serve_sample, serve_pure, serve_map, lawW_bind, lawW_map, lawW_sample, lawW_pure, PMF.map_bind, PMF.bind_map, PMF.pure_bind, PMF.bind_pure_comp, PMF.map_comp, PMF.pure_map, Function.comp_def, PMF.bind_bind]
  simp only [grow, List.length_append, List.length_singleton, lt_add_one, if_true, PMF.map_comp]
  rw [unif_nest_pure (δ := Eta), unif_nest_map]
  have hrs : nS.roles = nL.roles := hn.roles.symm
  have hlen : v.2.length = u.1.attempts.length := h.lenP
  have hk : u.1.nonces[k]? = some nL := hnL
  by_cases hsc : SignerCorrupt c nL.roles
  · refine coupled_unif_equiv (drawsSC (M := M) fun p => w1Of (x's a.2 nL.X
      (fun K => maskImage a.2 (update P (hid c nL.roles) p K)) fun K => dither'Of (update P (hid c nL.roles) p K)) +
        etaValues (c.role nL.roles) eta 0 0 + etaValues (c.role nL.roles) eta 0 1) _ _ fun x => ?_
    obtain ⟨p, e, κ, e2⟩ := x
    have hA := attRel_new H E c a s piece h (k := k) hbL hb hn hr P eta keys tags p e e2 _ κ
      (fun _ => (masked_shift c hsc eta _ e).symm) (fun hn => absurd hsc hn)
    refine ⟨?_, ?_⟩
    · have := reply_of_attRel H E c a s piece hA
      simp only [drawsSC, Equiv.coe_fn_mk, Function.comp_apply]
      rw [hrs] at this ⊢; exact this
    · simp only [drawsSC, Equiv.coe_fn_mk, Function.comp_apply]
      exact Inv.append_attempt H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) { h with }
        _ _ p nL hk hA rfl rfl rfl rfl rfl rfl _
  · refine coupled_unif_equiv (drawsNC (M := M)) _ _ fun x => ?_
    obtain ⟨p, e, κ, e2⟩ := x
    have hA := attRel_new H E c a s piece h (k := k) hbL hb hn hr P eta keys tags p e e e2 κ (fun hs => absurd hs hsc)
      (fun _ => rfl)
    refine ⟨?_, ?_⟩
    · have := reply_of_attRel H E c a s piece hA
      simp only [drawsNC, Equiv.coe_fn_mk, Function.comp_apply]
      rw [hrs] at this ⊢; exact this
    · simp only [drawsNC, Equiv.coe_fn_mk, Function.comp_apply]
      exact Inv.append_attempt H E c a s piece (st := u.1) (e := u.2) (z := v.1.1) (ost := v.1.2) (l := v.2) { h with }
        _ _ p nL hk hA rfl rfl rfl rfl rfl rfl _
end Nunatak.Protocol
