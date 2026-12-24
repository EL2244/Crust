import Nunatak.Band.Proof.FromStart
import Nunatak.Band.Proof.Rare
import Nunatak.Band.Witness.Rate
/-! # Honest runs: a rate with numbers, the two ends with no output, and a run that does not end in order -/
noncomputable section
namespace Nunatak.Band.Witness
open Classical Function Common Common.Regularity
open Finset hiding image
open Nunatak.Band.Protocol Nunatak.Band.Protocol.FromStartProof
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys Challenge)
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

/-! ## A rate with numbers -/

/-- An attempt passes with chance at most `19/100` and `lossOf A`, for a short key. -/
theorem attempt_le (H : Bytes → Out) (A : Mat) (s : Pair) (n : Named) (mu : Bytes) (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) :
    Env.closed.Pr ((·.2 ≠ none) <$> attempt (fixedHash H) A s n mu) ≤ 19 / 100 + lossOf A := by
  have hf := rare H A (image A s) n mu
  have hgap := Chain.gapAt_le H A s n mu ⟨h1, h2⟩
  have hfine : 0 ≤ fine A := Common.Regularity.Main.meanFine.1 A
  have hloss : gapAt A H s n mu ≤ lossOf A := by unfold lossOf; linarith
  have hev := event_le_add_statDist (law ((·.1.1) <$> attempt (fixedHash H) A s n mu))
    (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)) {e | e.pass = true}
  have hg : gapAt A H s n mu = statDist (law ((·.1.1) <$> attempt (fixedHash H) A s n mu))
      (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)) := rfl
  rw [flat_pr_event] at hf
  rw [attempt_pr_event]
  linarith

/-- Under some matrix, an honest run from a state with no value of `𝖦` at the number of the new attempt signs with chance at most
`1/5` at every short key, and at least `9/100` at the zero key. So most honest runs take one of the two ends with no output. -/
theorem runRate : ∃ A : Mat, ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (rho : Rho) (s : Pair)
    (piece : Party → ModPair) (st : Protocol.State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither)
    (own : Signer → Eta × Omega) (keys : Signer → M.F × M.F) (tags : Signer → M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top)
    (m₃ : Fine) (m₄ : Low), size s.1 ≤ 4 → size s.2 ≤ 4 → ∑ p, piece p = (modq s.1, modq s.2) →
    (∀ ω, st.table (st.attempts.length, ω) = none) →
    signsFrom H expandA p (rho, A) s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ ≤ 1 / 5 ∧
      (s = 0 → 9 / 100 ≤ signsFrom H expandA p (rho, A) s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄) := by
  have hs : 𝔼 A, min 1 (lossOf A) ≤ 1 / 2 ^ 199 := small
  obtain ⟨A, -, hA⟩ := Finset.exists_le_of_expect_le univ_nonempty hs
  have h0 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 100 := by norm_num
  have hl : lossOf A ≤ 1 / 100 := by
    rcases le_total 1 (lossOf A) with l | l
    · rw [min_eq_left l] at hA; linarith
    · rw [min_eq_right l] at hA; linarith
  refine ⟨A, fun H E M p rho s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT => ⟨?_, fun e => ?_⟩⟩
  · rw [fromStart H E M p (rho, A) s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT]
    show (law _ True).toReal ≤ _
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
    rw [← mean_ind_true]
    simp only [LowerBounds.Exact.law_bind, LowerBounds.Exact.law_sample, mean_bind]
    refine mean_le _ fun g _ => mean_le _ fun ζ _ => ?_
    have hp := attempt_le H A s ⟨lackedBy ((⟨p, false⟩ : Corruption).role roles), g, X, u, keyPieceAt piece roles, ζ⟩
      (fixedMu H (.of (rho, A) (image A s)) msg) h1 h2
    refine le_of_eq_of_le ?_ ((ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by norm_num)).mpr
      (hp.trans (by linarith)))
    change _ = law _ True
    rw [← mean_ind_true, LowerBounds.Exact.law_map, mean_map]
    simp only [LowerBounds.Exact.law_pure, mean_pure]
  · have h := honestRate_of attemptPasses H E M p (rho, A) s piece st roles X u own keys tags msg m₁ m₂ m₃ m₄ h1 h2 hsum hT
    have z : image A s = 0 := by subst e; funext k; simp [image, Mat.app, modq, ringMul]
    dsimp only at h
    rw [z, calm_zero] at h
    linarith

/-! ## Both ends with no output occur -/

/-- If `ψ` is 0 on `S` and lies in the middle of `[0, q)` elsewhere, `ψ'` lies in the middle and `δ = 0`, then the band is `S`, and the
test fails unless `S` is empty. -/
theorem band_eq (p : Shared) (v : Signer → ModPair) (S : Finset (Fin (5 * 256))) (hd : ∀ k, p.delta k = 0)
    (hu : ∀ k, p.uC k = 0) (hz : ∀ i, (p.base.1 i + (v 0).1 i + (v 1).1 i).val = if i ∈ S then 0 else 4190000)
    (hr : ∀ k, (p.base.2 k + (v 0).2 k + (v 1).2 k).val = 4190208) :
    bandOf p (topsOf v) = (S, ∅) ∧ (S.Nonempty → ¬ Accepts p (topsOf v) (finesOf p v)) := by
  have z (i) : ¬ InsideZ (coarseZ p (topsOf v) i) ↔ i ∈ S := by
    have h := hz i
    split_ifs at h with hi
    · refine iff_of_true (fun hin => ?_) hi
      have := coarseZ_mem p v i (by have := hin.2; omega)
      have := hin.1
      omega
    · refine iff_of_false (not_not.2 ?_) hi
      have := arc_near (p.base.1 i) ((v 0).1 i) ((v 1).1 i) _ _ (2 ^ 18) (cell_mem 18 _).1 (cell_mem 18 _).2
        (cell_mem 18 _).1 (cell_mem 18 _).2 (cell_len _ _) (cell_len _ _) (by norm_num) (by omega)
      unfold InsideZ coarseZ
      simp only [topsOf, topZ_val, q]
      omega
  have r (k) : InsideR (coarseR p (topsOf v) k) ∧ ¬ MayHint p k (coarseR p (topsOf v) k) := by
    have h := hr k
    have := arc_near (p.base.2 k) ((v 0).2 k) ((v 1).2 k) _ _ (2 ^ 17) (cell_mem 17 _).1 (cell_mem 17 _).2
      (cell_mem 17 _).1 (cell_mem 17 _).2 (cell_len _ _) (cell_len _ _) (by norm_num) (by omega)
    have w := ZMod.val_lt (p.w1 k)
    unfold InsideR MayHint rHigh rLow bottom coarseR
    simp only [topsOf, topR_val, q, G, hd k, hu k]
    split_ifs <;> omega
  have e : bandOf p (topsOf v) = (S, ∅) := by
    unfold bandOf
    refine Prod.ext ?_ (filter_eq_empty_iff.2 fun k _ h => h.elim (fun h => h (r k).1) fun h => (r k).2 h.1)
    ext i
    simp only [mem_filter, mem_univ, true_and, z]
  refine ⟨e, fun ⟨i, hi⟩ ok => ?_⟩
  have hi' : i ∈ (bandAt p v).1 := by rw [bandAt, e]; exact hi
  have hin := ok.2.1 i hi'
  have := fineZ_mem p v hi' (by have := hin.2; omega)
  have := hin.1
  have h := hz i
  rw [if_pos hi] at h
  omega

/-- Under the zero matrix and the zero key, with all named values 0, the hidden nonce piece that is 0 on `S` and lies in the middle
elsewhere gives the band `S`, and no signature unless `S` is empty. -/
theorem true_at {M : Mac} (H : Bytes → Out) (p : Party) (rho : Rho) (roles : Roles) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (fr : Eta × Omega) (ks : Signer → M.F × M.F) (ζ : Offsets) (msg : Bytes)
    (S : Finset (Fin (5 * 256))) :
    let t := prepared (rho, 0) ⟨p, false⟩ roles 0 0 own keys tags (fun i => if i ∈ S then 0 else 4190000) 0 fr ks
    trueBand H (rho, 0) 0 0 ⟨p, false⟩ t ζ msg = (S, ∅) ∧ (S.Nonempty → trueOut H (rho, 0) 0 0 ⟨p, false⟩ t ζ msg = none) := by
  intro t
  have hsum : ∑ p, (0 : Party → ModPair) p = (modq (0 : Pair).1, modq (0 : Pair).2) := by
    ext i <;> simp [modq]
  have hg : t.g = gOf t.X := rfl
  have hu : t.u = 0 := update_eq_self _ (0 : Piece → Dither)
  have hX : t.X = update (0 : Piece → NoncePiece) (lackedBy ((⟨p, false⟩ : Corruption).role roles)) fun i => if i ∈ S then 0 else 4190000 := rfl
  obtain ⟨ch, hch⟩ : ∃ ch : Challenge, ch = (highOf 0 t.X t.u,
    ctOf H (fixedMu H (.of (rho, 0) (image 0 0)) msg) (highOf 0 t.X t.u),
    cOf H (fixedMu H (.of (rho, 0) (image 0 0)) msg) (highOf 0 t.X t.u)) := ⟨_, rfl⟩
  have sum := (base_add_sent (image 0 0) ch.2.2 (partAt 0 0 t ch.2.2) ζ ch.1 (ditherInt (t.u 2))).trans
    (sum_partAt 0 0 t ch.2.2 0 hsum hg)
  have z0 (n : ℕ) : scale ch.2.2 (modq (0 : Vec n ℤ)) = 0 := by funext k; simp [scale, ringMul, modq]
  obtain ⟨e, fail⟩ := band_eq (sharedAt 0 (image 0 0) 0 t ch ζ) (sentAt 0 0 t ch.2.2 ζ) S
    (fun k => by
      have z : image (0 : Mat) (0 : Pair) = 0 := by funext k; simp [image, Mat.app, modq, ringMul]
      have z' : low (0 : Vec 6 Fq) = 0 := by funext k; rfl
      simp [sharedAt, z, z', scale, ringMul])
    (fun k => by simp [sharedAt, hu, ditherInt])
    (fun i => by
      refine (congrArg ZMod.val (congrFun (congrArg Prod.fst sum) i)).trans ?_
      simp only [psiOf, Prod.fst_zero, z0, Pi.zero_apply, mul_zero, add_zero, hX]
      rw [Finset.sum_eq_single (lackedBy ((⟨p, false⟩ : Corruption).role roles)) (fun K _ hK => by simp [update_of_ne hK])
        (by simp), update_self]
      split_ifs
      · simp
      · decide +kernel)
    (fun k => by
      refine (congrArg ZMod.val (congrFun (congrArg Prod.snd sum) k)).trans ?_
      have w (K) : wOf 0 K (gOf t.X) (t.X K) 0 = 0 := by funext k; simp [wOf, Mat.app, ringMul]
      simp only [psi'Of, commit, commitPiece, x'Of, w, hu, Prod.snd_zero, z0, Pi.zero_apply, mul_zero, sub_zero,
        Fin.sum_univ_three]
      decide +kernel)
  refine ⟨(settle_true (a := (rho, 0)) _ hsum hg ch hch).1.trans e, fun hS => ?_⟩
  by_contra h
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 h
  exact fail hS (accepts_of_gives (a := (rho, 0)) (msg := msg) (σ := σ) hsum hg
    ⟨_, by rw [settle_fixed]; exact congrArg pure (Prod.ext rfl hσ)⟩ ch hch)

/-- The chance that an honest run from the first state, under the zero matrix and the zero key and with all named pieces 0,
leaves an attempt with the property `P`. -/
def leaves (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (msg : Bytes) (P : Protocol.AttemptRec M → Prop) : ℝ :=
  let W : World := .plain H expandA
  W.Pr do
    let (_, st) ← (honestRun W (Equiv.refl _) 0 0 0 0 0 0 msg 0 0 default 0).serve (Protocol.parties W ⟨p, false⟩ (0, 0) 0 0)
      ⟨fun _ => none, [], []⟩
    pure (∃ t ∈ st.attempts, P t)

theorem leaves_pos (H : Bytes → Out) (E : Rho → Mat) (M : Mac) (p : Party) (msg : Bytes) (P : Protocol.AttemptRec M → Prop)
    (F : Places → Option Sig → Prop) (S : Finset (Fin (5 * 256))) (hS : S.Nonempty) (hF : F (S, ∅) none)
    (h : ∀ π out t, Ends out t → (t.stopped 1 = true ↔ ¬ members π ≤ 190) → (P t ↔ F π out)) : 0 < leaves H E M p msg P := by
  have hsum : ∑ p, (0 : Party → ModPair) p = (modq (0 : Pair).1, modq (0 : Pair).2) := by
    ext i <;> simp [modq]
  show 0 < (lawW H E _ True).toReal
  refine ENNReal.toReal_pos (fun h0 => ?_) (PMF.apply_ne_top _ _)
  have e := run_mean H E (0, 0) 0 0 p (Equiv.refl _) 0 0 0 0 0 msg 0 0 default 0 (⟨fun _ => none, [], []⟩ : Protocol.State M)
    (by simp [size]) (by simp [size]) hsum (fun y => pure (∃ t ∈ y.2.attempts, P t)) (fun π out => ind (F π out))
    fun π out st' ho _ cap => by
      obtain ⟨t, ht, -, -, ends⟩ := ho
      rw [lawW_pure, mean_pure, ht]
      exact ind_congr (by simpa using h π out t ends (cap t ht))
  have zero : ∀ {α : Type} {q : PMF α} {g : α → ℝ≥0∞}, mean q g = 0 → ∀ b ∈ q.support, g b = 0 := fun h b hb =>
    (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h b)).resolve_left hb
  have h1 := zero (zero (zero (zero (e.symm.trans ((mean_ind_true _).trans h0)) (fun i => if i ∈ S then 0 else 4190000)
    (PMF.mem_support_uniformOfFintype _)) 0 (PMF.mem_support_uniformOfFintype _)) 0 (PMF.mem_support_uniformOfFintype _)) 0
    (PMF.mem_support_uniformOfFintype _)
  obtain ⟨z, hz⟩ := PMF.support_nonempty _
  have h2 := zero h1 z hz
  obtain ⟨hb, ho⟩ := true_at (M := M) H p 0 (Equiv.refl _) 0 0 0 0 0 z.1 msg S
  rw [hb, ho hS, ind_pos hF] at h2
  exact one_ne_zero h2

/-- Under the zero matrix and the zero key, for every hash and message, an honest run from the first state ends above the cap
with a positive chance, and in a reject with a positive chance. So `Orderly` needs both ends with no output. -/
theorem bothEnds (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (p : Party) (msg : Bytes) :
    0 < leaves H expandA M p msg (fun t => ∀ i, t.topHeard i ≠ none ∧ t.band i = none ∧ t.stopped i = true) ∧
      0 < leaves H expandA M p msg fun t => ∀ i, t.verdict i = some false ∧ t.stopped i = false := by
  refine ⟨leaves_pos H expandA M p msg _ (fun π _ => ¬ members π ≤ 190) univ univ_nonempty (by simp [members]) ?_,
    leaves_pos H expandA M p msg _ (fun π out => members π ≤ 190 ∧ out = none) {0} (singleton_nonempty _)
      (by simp [members]) ?_⟩
  · refine fun π out t ends cap => ⟨fun h => cap.1 (h 1).2.2, fun h => ?_⟩
    have := cap.2 h
    rcases ends with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, -, e⟩
    · exact e
    · simp [(e 1).2] at this
    · simp [e] at this
  · refine fun π out t ends cap => ⟨fun h => ?_, fun h => ?_⟩
    · refine ⟨not_not.1 fun n => by simpa [(h 1).2] using cap.2 n, ?_⟩
      rcases ends with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · exact e
      · simpa [e 1] using (h 1).1
    · rcases ends with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd h.1 (cap.1 (e 1).2.2)
      · exact e
      · exact absurd h.2 e

/-! ## A run that does not end in order -/

/-- Control: if the dealer is corrupt and gives false tags, the same network never ends in order. -/
theorem falseTags (H : Bytes → Out) (expandA : Rho → Mat) (M : Mac) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (st : Protocol.State M) (roles : Roles) (X : Piece → NoncePiece) (u : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (msg : Bytes) (m₁ : Opening M) (m₂ : Top) (m₃ : Fine) (m₄ : Low) :
    let W : World := .plain H expandA
    W.Pr (do
      let (out, st') ← (honestRun W roles X u own keys (fun i => M.tag (keys i) (own i) + 1) st.attempts.length msg
        m₁ m₂ m₃ m₄).serve (Protocol.parties W ⟨roles 0, true⟩ a s piece) st
      pure (Orderly st msg out st')) = 0 := by
  generalize hc : (⟨roles 0, true⟩ : Corruption) = c
  have hr : c.role roles = 0 := by rw [← hc]; exact roles.symm_apply_apply 0
  have h0 : c.At roles 0 := ⟨by rw [← hc], hr⟩
  have hA : ∀ i : Signer, c.At roles (roleOf i) = False := fun i =>
    eq_false fun h => Fin.succ_ne_zero i (h.2.symm.trans hr)
  show (lawW H expandA _ True).toReal = 0
  rw [← mean_ind_true, run_law H expandA a s piece c roles X u own keys _ msg m₁ m₂ m₃ m₄ st hA]
  simp only [mean_bind]
  rw [ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm (mean_le _ fun x _ => mean_le _ fun d _ => mean_le _ fun fr _ => mean_le _ fun ks _ =>
    mean_le _ fun z _ => ?_) zero_le)
  generalize ht : prepared a c roles X u own keys (fun i => M.tag (keys i) (own i) + 1) x d fr ks = t
  have bad : ∀ i, ¬ t.tag i = M.tag (t.key i) (t.own i) := fun i => by
    have e1 : pieceOf i ≠ lackedBy 0 := by fin_cases i <;> decide
    have e2 : (0 : Fin 3) ≠ roleOf i := (Fin.succ_ne_zero i).symm
    subst ht
    simp only [prepared, newAttempt, macKeys, hr, if_pos h0, if_neg e1, if_neg e2]
    simp
  let R (sp : Signer → Bool) : Protocol.AttemptRec M := { t with message := fun _ => some msg, trueOffsets := z.1, stopped := sp }
  have s2 : ∀ (i : Signer) sp L, sp i = false → Protocol.parties (PW H expandA) c a s piece (.inr (.step2 st.attempts.length i m₁))
      ⟨z.2, st.attempts ++ [R sp], L⟩ = pure (none, ⟨z.2, st.attempts ++ [R (update sp i true)], L⟩) := by
    intro i sp L hsp
    have hro : t.roles = roles := ht ▸ rfl
    have hse : t.seen = fun _ => none := ht ▸ rfl
    simp only [Protocol.parties, List.getElem?_concat_length, R, hro, hA, if_false, false_or, not_false_eq_true, true_and, hse, hsp]
    rw [if_pos trivial, if_neg (bad _)]
    simp only [Protocol.State.put, set_last]
    rfl
  have run := toBoth_stop (x := (.step2 st.attempts.length · m₁))
    (next := toBoth (PW H expandA) (.step3 st.attempts.length · m₂) <| toBoth _ (.step4 st.attempts.length · m₃) <|
      .ask (.inr (.step5 st.attempts.length m₄)) .ret)
    (s2 0 t.stopped ((msg, trueOut H a s piece c t z.1 msg) :: st.log) (ht ▸ rfl)) (s2 1 _ _ (ht ▸ rfl)) rfl
  rw [afterFirst, tail, run]
  change mean (lawW H expandA (pure _)) ind ≤ 0
  rw [lawW_pure, mean_pure, ind_neg]
  rintro ⟨t', e, -, -, ends⟩
  obtain rfl := List.singleton_inj.1 (List.append_cancel_left e)
  have h3 : t.topHeard 0 = none := ht ▸ rfl
  have h6 : t.verdict 0 = none := ht ▸ rfl
  rcases ends with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
  · exact (e 0).1 h3
  · exact Option.some_ne_none _ ((e 0).1.symm.trans h6)
  · exact e rfl
end Nunatak.Band.Witness
