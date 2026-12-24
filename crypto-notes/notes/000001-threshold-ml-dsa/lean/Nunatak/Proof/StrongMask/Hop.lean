import Nunatak.Proof.StrongMask.Own
/-! # One hop of the strong hybrid

At attempt `τ` the four games differ also in what keeps `τ` clear of the forgery: not being near it (true attempt), not
being its own triple (simulated attempt), or nothing (the probes). Being near is implied by being the attempt's own triple,
so on the true attempt the first test is at most the second, and a probe shows no accepted outcome, so there the second is
no test. After that all four continuations are one, which reads of attempt `τ` only what it shows and the signature of an
accepted outcome (`val_eraseAt`), and `strongStep` compares the four answers. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

theorem clearAll_iff (c : ℕ → Clear) (o : Bytes × Sig) (st : State) :
    clearAll c o st ↔ ∀ j r, st.attempts[j]? = some r → st.Opened j ∨ c j r st.nonces[r.nonce]? o := by
  constructor
  · intro h j r hr
    obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 hr
    have := h ⟨j, hj⟩
    simp only [Fin.getElem_fin, e] at this
    exact this
  · intro h j
    exact h j _ (List.getElem?_eq_getElem j.isLt)

theorem lastC_congr (H : Bytes → Out) (pk : PK) {c c' : ℕ → Clear} (o : Bytes × Sig) (st : State)
    (h : ∀ j, j < st.attempts.length → c j = c' j) : lastC H pk c o st = lastC H pk c' o st := by
  unfold lastC clearAll
  refine congrArg _ (ind_congr (and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_))
  rw [h j j.isLt]

theorem opened_eraseAt (τ : ℕ) (st : State) (j : ℕ) : (st.eraseAt τ).Opened j ↔ st.Opened j := by
  unfold State.Opened
  rw [State.eraseAt_attempts_get]
  constructor
  · rintro ⟨r, hr, n, hn, hs, hl⟩
    rcases e : st.attempts[j]? with _ | r0
    · rw [e] at hr; cases hr
    · rw [e] at hr
      obtain rfl := Option.some.inj hr
      have hnn : (eraseIdx τ j r0).nonce = r0.nonce := by unfold eraseIdx; split_ifs <;> rfl
      rw [hnn, State.eraseAt_nonces_get] at hn
      rcases e' : st.nonces[r0.nonce]? with _ | n0
      · rw [e'] at hn; cases hn
      · rw [e'] at hn
        obtain rfl := Option.some.inj hn
        exact ⟨r0, rfl, n0, e', hs, hl⟩
  · rintro ⟨r, hr, n, hn, hs, hl⟩
    have hr' : st.attempts[j]? = some r := hr
    refine ⟨eraseIdx τ j r, by rw [hr']; rfl, n.canon, ?_, hs, hl⟩
    have hnn : (eraseIdx τ j r).nonce = r.nonce := by unfold eraseIdx; split_ifs <;> rfl
    rw [hnn, State.eraseAt_nonces_get, show st.nonces[r.nonce]? = some n from hn]
    rfl

theorem lastC_eraseAt (H : Bytes → Out) (pk : PK) (c : ℕ → Clear) (τ : ℕ)
    (hτ : ∀ r n o, c τ r.eraseS n o = c τ r n o)
    (hJ : ∀ j r n n' o, Option.map NonceRec.J n = Option.map NonceRec.J n' → c j r n o = c j r n' o)
    (o : Bytes × Sig) (st : State) : lastC H pk c o (st.eraseAt τ) = lastC H pk c o st := by
  unfold lastC
  refine congrArg _ (ind_congr (and_congr_right fun _ => and_congr_right fun _ => ?_))
  simp only [clearAll_iff]
  constructor
  · intro h j r hr
    have := h j (eraseIdx τ j r) (by rw [State.eraseAt_attempts_get, hr]; rfl)
    rw [opened_eraseAt] at this
    refine this.imp id fun hc => ?_
    have hnn : (eraseIdx τ j r).nonce = r.nonce := by unfold eraseIdx; split_ifs <;> rfl
    rw [hnn, State.eraseAt_nonces_get, hJ j _ _ (st.nonces[r.nonce]?) o (by simp [Option.map_map, Function.comp_def, NonceRec.canon])] at hc
    unfold eraseIdx at hc
    split_ifs at hc with hj
    · subst hj; rwa [hτ] at hc
    · exact hc
  · intro h j r' hr'
    rw [State.eraseAt_attempts_get] at hr'
    rcases e : st.attempts[j]? with _ | r
    · rw [e] at hr'; cases hr'
    rw [e] at hr'
    obtain rfl := Option.some.inj hr'
    rw [opened_eraseAt]
    refine (h j r e).imp id fun hc => ?_
    have hnn : (eraseIdx τ j r).nonce = r.nonce := by unfold eraseIdx; split_ifs <;> rfl
    rw [hnn, State.eraseAt_nonces_get, hJ j _ _ (st.nonces[r.nonce]?) o (by simp [Option.map_map, Function.comp_def, NonceRec.canon])]
    unfold eraseIdx
    split_ifs with hj
    · subst hj; rwa [hτ]
    · exact hc

theorem afterAttempt_eraseAt_eq (τ : ℕ) (st : State) (hlen : st.attempts.length = τ) (n : ℕ) (r : NonceRec) (msg : Bytes)
    {res res' : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h1 : canon r.J res.1 = canon r.J res'.1) (h2 : res.2.2.1.1 = res'.2.2.1.1) (h3 : res.2.2.2 = res'.2.2.2)
    (h4 : (if res.2.2.1.1.2.isSome then res.2.2.1.2 else none) = (if res'.2.2.1.1.2.isSome then res'.2.2.1.2 else none)) :
    (st.afterAttempt n r msg res).eraseAt τ = (st.afterAttempt n r msg res').eraseAt τ := by
  simp only [State.eraseAt, State.afterAttempt, List.map_set, List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil,
    zero_add, State.mk.injEq, and_true, NonceRec.canon, h1]
  refine ⟨trivial, ?_⟩
  simp only [eraseIdx, hlen, if_true, AttemptRec.eraseS, h2, h3]
  rw [show res.2.2.1.1.2 = res'.2.2.1.1.2 from by rw [h2]] at h4
  rw [h4]

/-! ## What runs keep -/
section Keep
variable (H : Bytes → Out) (pk : PK)

theorem host_keeps (ans : Ans) (x : Empty ⊕ Ask) (st : State) : ∀ r ∈ (host H pk ans x st).support,
    (∀ (j : ℕ) (t : AttemptRec), st.attempts[j]? = some t → r.2.attempts[j]? = some t) ∧
    (∀ (i : ℕ) (nr : NonceRec), st.nonces[i]? = some nr → ∃ nr' : NonceRec, r.2.nonces[i]? = some nr' ∧ nr'.J = nr.J) ∧
    r.2.attempts.length ≤ st.attempts.length + (Sum.elim (fun _ => false) Ask.isAttempt x).toNat := by
  rcases x with y | x; · exact y.elim
  cases x with
  | nonce J X =>
    intro r hr
    rw [host_nonce, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    refine ⟨fun j t h => h, fun i nr h => ⟨nr, ?_, rfl⟩, by simp [Ask.isAttempt]⟩
    have : i < st.nonces.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.getElem?_append_left this, h]
  | attempt m P msg =>
    intro r hr
    rw [host_attempt] at hr
    rcases e : st.nonces[m]? with _ | rec
    · rw [e] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨fun j t h => h, fun i nr h => ⟨nr, h, rfl⟩, by simp⟩
    rw [e] at hr; dsimp only at hr
    split_ifs at hr
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨fun j t h => h, fun i nr h => ⟨nr, h, rfl⟩, by simp⟩
    obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨fun j t h => ?_, fun i nr h => ?_, by simp [State.afterAttempt, Ask.isAttempt]⟩
    · have : j < st.attempts.length := (List.getElem?_eq_some_iff.1 h).1
      simp only [State.afterAttempt, List.getElem?_append_left this, h]
    · simp only [State.afterAttempt, List.getElem?_set]
      by_cases hi : m = i
      · subst hi
        rw [e] at h; cases h
        have : m < st.nonces.length := (List.getElem?_eq_some_iff.1 e).1
        exact ⟨{ rec with X := res.1, last := some st.attempts.length }, by simp [this], rfl⟩
      · exact ⟨nr, by simp [hi, h], rfl⟩
  | reveal a =>
    intro r hr
    rw [host_reveal, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    unfold State.reveal
    rcases s1 : st.attempts[a]? with _ | t
    · exact ⟨fun j t h => h, fun i nr h => ⟨nr, h, rfl⟩, by simp⟩
    dsimp only
    rcases s2 : st.nonces[t.nonce]? with _ | rec
    · exact ⟨fun j t h => h, fun i nr h => ⟨nr, h, rfl⟩, by simp⟩
    dsimp only
    by_cases hc : rec.spent = false ∧ rec.last = some a
    · rw [if_pos hc]
      refine ⟨fun j t h => h, fun i nr h => ?_, by simp⟩
      simp only [List.getElem?_set]
      by_cases hi : t.nonce = i
      · subst hi
        rw [s2] at h; cases h
        have : t.nonce < st.nonces.length := (List.getElem?_eq_some_iff.1 s2).1
        exact ⟨{ rec with spent := true }, by simp [this], rfl⟩
      · exact ⟨nr, by simp [hi, h], rfl⟩
    · rw [if_neg hc]
      exact ⟨fun j t h => h, fun i nr h => ⟨nr, h, rfl⟩, by simp⟩

/-- A last test that is smaller on the states of an invariant gives a smaller value. -/
theorem val_mono_inv {ans : Ans} {last1 last2 : Bytes × Sig → State → ℝ≥0∞} (Inv : State → Prop)
    (hInv : ∀ x s, Inv s → ∀ r ∈ (host H pk ans x s).support, Inv r.2) (p : Run) {s : State} (hs : Inv s)
    (hle : ∀ o t, Inv t → last1 o t ≤ last2 o t) : val H pk ans last1 p s ≤ val H pk ans last2 p s :=
  mean_mono _ fun r hr => hle r.1 r.2 (lawWith_inv hInv p hs r hr)

/-- Attempt `τ` stays as it was made, and its nonce keeps its hidden piece's name. -/
def Fixed (τ : ℕ) (rec : AttemptRec) (J : Piece) (t : State) : Prop :=
  t.attempts[τ]? = some rec ∧ ∃ nr, t.nonces[rec.nonce]? = some nr ∧ nr.J = J

theorem fixed_step (ans : Ans) (τ : ℕ) (rec : AttemptRec) (J : Piece) (x : Empty ⊕ Ask) (t : State)
    (h : Fixed τ rec J t) : ∀ r ∈ (host H pk ans x t).support, Fixed τ rec J r.2 := by
  intro r hr
  obtain ⟨k1, k2, -⟩ := host_keeps H pk ans x t r hr
  obtain ⟨h1, nr, hn, hJ⟩ := h
  obtain ⟨nr', hn', hJ'⟩ := k2 _ nr hn
  exact ⟨k1 _ _ h1, nr', hn', hJ'.trans hJ⟩
end Keep

/-! ## The answers at attempt `τ` -/
section Answers
variable (H : Bytes → Out)

theorem real_support {A : Mat} {s : Pair} {j : ℕ} {J : Piece} {X : Piece → NoncePiece} {prev : Option ℕ}
    {P : Piece → AttemptPiece} {msg mu : Bytes} {res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h : res ∈ (law (lazy (realBody H A s) j J X prev P msg mu)).support) : ∃ x p,
      res = (update X J x, update P J p, settleOut H A s J (update X J x) (update P J p) mu, false) := by
  rw [law_lazy, PMF.mem_support_bind_iff] at h
  obtain ⟨x, -, h⟩ := h
  simp only [realBody, Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.mem_support_bind_iff, settle_fixed,
    Gyre.Online.law_pure, PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨p, -, rfl⟩ := h
  exact ⟨x, p, rfl⟩

theorem lazy_canon {F : Body} (hF : Keeps F) {j : ℕ} {J : Piece} {X : Piece → NoncePiece} {prev : Option ℕ}
    {P : Piece → AttemptPiece} {msg mu : Bytes} {res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h : res ∈ (law (lazy F j J X prev P msg mu)).support) : canon J res.1 = canon J X := by
  rw [law_lazy, PMF.mem_support_bind_iff] at h
  obtain ⟨x, hx, h⟩ := h
  rw [hF _ _ _ _ _ _ res h]
  exact canon_update (redrawn_passes hx)

theorem probe_rel {A : Mat} {s : Pair} {b : Vec 6 Fq} {j : ℕ} {J : Piece} {X : Piece → NoncePiece} {prev : Option ℕ}
    {P : Piece → AttemptPiece} {msg mu : Bytes} {res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h : res ∈ (law (lazy (probeBody H true A s b) j J X prev P msg mu)).support) : res.2.2.1.1.2 = none := by
  have z : mean (law (lazy (probeBody H true A s b) j J X prev P msg mu)) (fun r => ind (r.2.2.1.1.2.isSome)) = 0 := by
    rw [law_lazy, mean_bind]
    refine (mean_congr _ fun x _ => ?_).trans (mean_const _ _)
    simp only [probeBody, Gyre.Online.law_map, mean_map]
    rw [mean_probe_true]
    simp
  have := (mean_ind_eq_zero _ _).1 z res h
  simpa using this

theorem mid_rel {L τ : ℕ} {a : Rho × Mat} {s : Pair} {ν : PMF (Vec 6 Fq)} {J : Piece} {X : Piece → NoncePiece}
    {prev : Option ℕ} {P : Piece → AttemptPiece} {msg mu : Bytes}
    {res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool}
    (h : res ∈ (law (lazy (midBody H L τ a s ν) τ J X prev P msg mu)).support) : res.2.2.1.1.2 = none := by
  rw [law_lazy, PMF.mem_support_bind_iff] at h
  obtain ⟨x, hx, h⟩ := h
  simp only [midBody, if_true, Gyre.Online.law_bind, Gyre.Online.law_sample, PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, h⟩ := h
  exact probe_rel H (j := τ) (prev := prev) (X := X) (msg := msg) (by
    rw [law_lazy, PMF.mem_support_bind_iff]; exact ⟨x, hx, h⟩)
end Answers

/-! ## The hop -/
section Hop
variable (H : Bytes → Out) (L : ℕ) (a : Rho × Mat) (s : Pair)

theorem lazy_prev (F : Body) (j : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ) :
    lazy F j J X prev = lazy F j J X none := rfl

theorem triple_eraseS (r : AttemptRec) (o : Bytes × Sig) : triple r.eraseS o ↔ triple r o := by
  unfold triple AttemptRec.eraseS
  by_cases h : r.rel.isSome = true <;> simp [h]

/-- **One hop of the strong hybrid**, from a state before attempt `τ`. -/
theorem hopS (ho : OneLaw) (hu : UniformView) (hL : 6 ≤ L) (hs : Gyre.Online.Short s) (τ : ℕ) (p : Run) (st : State)
    (hst : st.attempts.length ≤ τ) :
    val H (pkOf a s) (lazy (hybBody H L τ a s)) (lastC H (pkOf a s) (cHyb H (pkOf a s) a.2 τ)) p st +
      val H (pkOf a s) (lazy (midBody H L τ a s (unif _))) (lastC H (pkOf a s) (cTest H (pkOf a s) a.2 τ)) p st ≤
    val H (pkOf a s) (lazy (hybBody H L (τ + 1) a s)) (lastC H (pkOf a s) (cHyb H (pkOf a s) a.2 (τ + 1))) p st +
      val H (pkOf a s) (lazy (midBody H L τ a s (maskKey.map (Common.image a.2))))
        (lastC H (pkOf a s) (cTest H (pkOf a s) a.2 τ)) p st + .ofReal (Gyre.Online.stepLoss a.2) := by
  set pk := pkOf a s
  set A := a.2
  set F1 := hybBody H L τ a s
  set F2 := midBody H L τ a s (unif (Vec 6 Fq))
  set F3 := hybBody H L (τ + 1) a s
  set F4 := midBody H L τ a s (maskKey.map (Common.image A))
  set l1 := lastC H pk (cHyb H pk A τ)
  set l2 := lastC H pk (cTest H pk A τ)
  set l3 := lastC H pk (cHyb H pk A (τ + 1))
  have b2 : ∀ j, j ≠ τ → F2 j = F1 j := fun j hj => by funext J X P msg mu; simp only [F2, F1, midBody, hj, if_false]
  have b3 : ∀ j, j ≠ τ → F3 j = F1 j := fun j hj => by
    have : j < τ + 1 ↔ j < τ := by omega
    funext J X P msg mu; simp only [F3, F1, hybBody, this]
  have b4 : ∀ j, j ≠ τ → F4 j = F1 j := fun j hj => by funext J X P msg mu; simp only [F4, F1, midBody, hj, if_false]
  have c3 : ∀ j, j ≠ τ → cHyb H pk A (τ + 1) j = cHyb H pk A τ j := fun j hj => by
    have : j < τ + 1 ↔ j < τ := by omega
    simp only [cHyb, this]
  have cT : ∀ j, j ≠ τ → cTest H pk A τ j = cHyb H pk A (τ + 1) j := fun j hj => by
    unfold cTest cHyb
    by_cases h1 : j < τ
    · simp [h1, show j < τ + 1 by omega]
    · simp [h1, hj, show ¬ j < τ + 1 by omega]
  induction p generalizing st with
  | ret o =>
    simp only [val, lawWith, mean_pure]
    rw [show l3 o st = l1 o st from lastC_congr H pk o st fun j hj => c3 j (by omega)]
    exact le_self_add
  | draw q k ih =>
    simp only [val_draw, ← mean_add]
    exact (mean_mono q fun b _ => ih b st hst).trans_eq (by rw [mean_add_const, mean_add])
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [val_ask]
    have same (h2 : host H pk (lazy F2) (.inr x) st = host H pk (lazy F1) (.inr x) st)
        (h3 : host H pk (lazy F3) (.inr x) st = host H pk (lazy F1) (.inr x) st)
        (h4 : host H pk (lazy F4) (.inr x) st = host H pk (lazy F1) (.inr x) st)
        (hlen : ∀ r ∈ (host H pk (lazy F1) (.inr x) st).support, r.2.attempts.length ≤ τ) :
        ((mean (host H pk (lazy F1) (.inr x) st) fun r => val H pk (lazy F1) l1 (k r.1) r.2) +
          mean (host H pk (lazy F2) (.inr x) st) fun r => val H pk (lazy F2) l2 (k r.1) r.2) ≤
        ((mean (host H pk (lazy F3) (.inr x) st) fun r => val H pk (lazy F3) l3 (k r.1) r.2) +
          mean (host H pk (lazy F4) (.inr x) st) fun r => val H pk (lazy F4) l2 (k r.1) r.2) +
        .ofReal (Gyre.Online.stepLoss A) := by
      rw [h2, h3, h4, ← mean_add, ← mean_add]
      exact (mean_mono _ fun r hr => ih r.1 r.2 (hlen r hr)).trans_eq (by rw [mean_add_const])
    by_cases hτ : st.attempts.length = τ
    swap
    · have hlt : st.attempts.length < τ := lt_of_le_of_ne hst hτ
      refine same (host_congr H pk _ st (lazy_congr (b2 _ hτ))) (host_congr H pk _ st (lazy_congr (b3 _ hτ)))
        (host_congr H pk _ st (lazy_congr (b4 _ hτ))) fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      have : (Sum.elim (fun _ => false) Ask.isAttempt (Sum.inr x : Empty ⊕ Ask)).toNat ≤ 1 := Bool.toNat_le _
      omega
    cases x with
    | nonce J X =>
      refine same (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce]) (by rw [host_nonce, host_nonce])
        fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, add_zero] at this
      omega
    | reveal a' =>
      refine same (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal]) (by rw [host_reveal, host_reveal])
        fun r hr => ?_
      have := (host_keeps H pk _ _ st r hr).2.2
      simp only [Sum.elim_inr, Ask.isAttempt, Bool.toNat_false, add_zero] at this
      omega
    | attempt m P msg =>
      simp only [host_attempt]
      rcases hr : st.nonces[m]? with _ | r
      · simp only [mean_pure]; exact ih _ st hst
      dsimp only
      by_cases hsp : r.spent = true
      · simp only [hsp, if_true, mean_pure]; exact ih _ st hst
      simp only [if_neg hsp, mean_map]
      set mu := Gyre.Online.muOf H pk msg
      have hlen (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
          (st.afterAttempt m r msg res).attempts.length = τ + 1 := by
        simp only [State.afterAttempt, List.length_append, List.length_singleton, hτ]
      have later (F : Body) (hF : ∀ j, j ≠ τ → F j = F1 j) (l : Bytes × Sig → State → ℝ≥0∞) (res) :
          val H pk (lazy F) l (k (some (replyOf res))) (st.afterAttempt m r msg res) =
            val H pk (lazy F1) l (k (some (replyOf res))) (st.afterAttempt m r msg res) :=
        val_later H pk _ _ fun j hj => hF j (by rw [hlen] at hj; omega)
      have hl3 : ∀ o t, l3 o (t.eraseAt τ) = l3 o t := lastC_eraseAt H pk _ τ
        (fun r n o => by simp only [cHyb, Nat.lt_succ_self, if_true, cTriple, triple_eraseS])
        (fun j r n n' o h => cHyb_alike H pk A (τ + 1) j r n n' o h)
      set ψ : (Shown × Option Sig) × Bool → ℝ≥0∞ := fun z => val H pk (lazy F1) l3 (k (some (z.1.1.1.1, z.1.1.1.2.1)))
        ((st.afterAttempt m r msg (canon r.J r.X, (fun _ => Classical.ofNonempty), z.1, z.2)).eraseAt τ) with hψ
      have toψ (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool)
          (hc : canon r.J res.1 = canon r.J r.X) :
          val H pk (lazy F1) l3 (k (some (replyOf res))) (st.afterAttempt m r msg res) = ψ (keyS res) := by
        rw [val_eraseAt H pk F1 τ hl3]
        simp only [hψ]
        congr 1
        exact afterAttempt_eraseAt_eq τ st hτ m r msg (by rw [hc, canon_canon]) rfl rfl rfl
      have hψ1 : ∀ z, ψ z ≤ 1 := fun z => val_le_one H pk _ (fun o t => lastC_le_one H pk _ o t) _ _
      have hψn : ∀ v σ b, ψ (((v, none), some σ), b) = ψ (((v, none), none), b) := by
        intro v σ b
        simp only [hψ]
        congr 1
        exact afterAttempt_eraseAt_eq τ st hτ m r msg rfl rfl rfl (by simp)
      have eq23 : ∀ rec : AttemptRec, rec.rel = none → ∀ o (t : State), t.attempts[τ]? = some rec → l2 o t = l3 o t := by
        intro rec hrel o t ht
        simp only [l2, l3, lastC]
        refine congrArg _ (ind_congr (and_congr_right fun _ => and_congr_right fun _ => ?_))
        simp only [clearAll_iff]
        refine forall_congr' fun j => forall_congr' fun r' => forall_congr' fun hj => or_congr_right ?_
        by_cases hjτ : j = τ
        · subst hjτ; rw [ht] at hj; obtain rfl := Option.some.inj hj
          simp [cTest, cHyb, cNone, cTriple, triple, hrel]
        · rw [cT j hjτ]
      have le13 : ∀ (rec : AttemptRec) (J : Piece), (∀ o, triple rec o → nearP H pk A J rec (maskImage A (rec.P J)) o) →
          ∀ o (t : State), Fixed τ rec J t → l1 o t ≤ l3 o t := by
        intro rec J hn o t ⟨ht, nr, hnr, hJ⟩
        simp only [l1, l3, lastC]
        refine mul_le_mul' le_rfl (ind_mono fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩)
        rw [clearAll_iff] at h3 ⊢
        intro j r' hj
        refine (h3 j r' hj).imp id fun hc => ?_
        by_cases hjτ : j = τ
        · subst hjτ; rw [ht] at hj; obtain rfl := Option.some.inj hj
          simp only [cHyb, lt_irrefl, if_false, Nat.lt_succ_self, if_true, cTriple] at hc ⊢
          rw [hnr] at hc
          simp only [cNear] at hc
          rw [hJ] at hc
          exact fun htr => hc (hn o htr)
        · rw [c3 j hjτ]; exact hc
      have fixed0 (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
          Fixed τ ⟨m, msg, res.1, res.2.1, res.2.2.1.1.1, res.2.2.1.1.2, res.2.2.1.2, res.2.2.2⟩ r.J
            (st.afterAttempt m r msg res) := by
        have hm : m < st.nonces.length := (List.getElem?_eq_some_iff.1 hr).1
        refine ⟨?_, { r with X := res.1, last := some st.attempts.length }, ?_, rfl⟩
        · simp only [State.afterAttempt]
          rw [List.getElem?_append_right (by omega), show τ - st.attempts.length = 0 by omega]
          rfl
        · simp only [State.afterAttempt, List.getElem?_set_self hm]
      rw [hτ]
      have e1 : (mean (law (lazy F1 τ r.J r.X r.last P msg mu)) fun res =>
            val H pk (lazy F1) l1 (k (some (replyOf res))) (st.afterAttempt m r msg res)) ≤
          mean (law (lazy (realBody H A s) τ r.J r.X none P msg mu)) fun res => ψ (keyS res) := by
        rw [lazy_congr (show F1 τ = realBody H A s τ from if_neg (lt_irrefl τ)), lazy_prev]
        refine mean_mono _ fun res hres => ?_
        have hc := lazy_canon (realBody_keeps H A s) hres
        obtain ⟨x, p, rfl⟩ := real_support H hres
        rw [← toψ _ hc]
        refine val_mono_inv H pk (Fixed τ _ r.J) (fun x t ht => fixed_step H pk _ τ _ r.J x t ht) _ (fixed0 _)
          (le13 _ r.J fun o htr => ?_)
        exact own_near H pk A s hs r.J _ _ m msg false o htr
      have e2 (ν : PMF (Vec 6 Fq)) : (mean (law (lazy (midBody H L τ a s ν) τ r.J r.X r.last P msg mu)) fun res =>
            val H pk (lazy (midBody H L τ a s ν)) l2 (k (some (replyOf res))) (st.afterAttempt m r msg res)) =
          mean (law (lazy (midBody H L τ a s ν) τ r.J r.X none P msg mu)) fun res => ψ (keyS res) := by
        rw [lazy_prev]
        refine mean_congr _ fun res hres => ?_
        have hrel := mid_rel H hres
        rw [later _ (fun j hj => by funext J X P msg mu; simp only [F1, midBody, hj, if_false]), ← toψ _
          (lazy_canon (midBody_keeps H L τ a s ν) hres)]
        refine le_antisymm (val_mono_inv H pk (Fixed τ _ r.J) (fun x t ht => fixed_step H pk _ τ _ r.J x t ht) _ (fixed0 _)
          fun o t ht => le_of_eq (eq23 _ hrel o t ht.1)) (val_mono_inv H pk (Fixed τ _ r.J)
          (fun x t ht => fixed_step H pk _ τ _ r.J x t ht) _ (fixed0 _) fun o t ht => le_of_eq (eq23 _ hrel o t ht.1).symm)
      have e3 : (mean (law (lazy F3 τ r.J r.X r.last P msg mu)) fun res =>
            val H pk (lazy F3) l3 (k (some (replyOf res))) (st.afterAttempt m r msg res)) =
          mean (law (lazy (simBody H L a s) τ r.J r.X none P msg mu)) fun res => ψ (keyS res) := by
        rw [lazy_congr (show F3 τ = simBody H L a s τ from if_pos (Nat.lt_succ_self τ)), lazy_prev]
        refine mean_congr _ fun res hres => ?_
        rw [later F3 b3, ← toψ _ (lazy_canon (simBody_keeps H L a s) hres)]
      rw [e2, e2, e3]
      refine (add_le_add e1 le_rfl).trans ?_
      rw [mid_mean, mid_mean, mean_map]
      exact strongStep ho hu H L a s r.J r.X P msg τ ψ hs hL hψ1 hψn
end Hop

end Nunatak
