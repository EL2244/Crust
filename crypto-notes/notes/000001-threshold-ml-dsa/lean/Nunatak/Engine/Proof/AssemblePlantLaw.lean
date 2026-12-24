import Nunatak.Engine.Proof.SimHop.A1Laws
import Nunatak.Engine.Proof.AssemblePlantAsks
/-! # The law of planting

The simulator plants a hidden seed by one ask of the ideal preprocessing for the batch, one for each fresh nonce and one for
each attempt whose nonce has a record, with draws between them. Each of the two loops draws one slot at each turn, so the whole
has the law of planting slot by slot (`slots`), which is the law of the compact simulator's planting. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.SimHop
open Nunatak.Engine.Posterior LowerBounds.Exact
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The two loops of planting -/
section Steps
variable (W : World) (A : Mat) (J : Piece) (i : Signer) (kn : Piece → Seed F M) (nb : ℕ)
/-- One turn of the loop over fresh nonces. -/
def nonceStep (k : ℕ) : SimProg (M := M) W NoncePiece := do
  let X : Piece → NoncePiece := fun L => if L = J then 0 else (kn L).nonce (toCap k)
  let g := ((← askIdeal W (.nonce nb X)) : Option (Vec 5 (ZMod 8))).getD 0
  pure (← sample (given (unif NoncePiece) fun x => Nunatak.gOf (update X J x) = g))
/-- What the loop over attempts gathers: for each attempt the seed's values and its ideal number, and the count of attempts. -/
abbrev Gathered (M : EtaMac) := List (AttemptPiece × Eta × AttemptKey M × Option ℕ) × ℕ
/-- One turn of the loop over attempts, where `no` gives the ideal number of the attempt's nonce and `X` its pieces. -/
def attemptStep (χ : Chi) (be : Fin cap → Eta) (bκ : Fin cap → AttemptKey M) (no : ℕ → Option ℕ)
    (X : ℕ → Piece → NoncePiece) (acc : Gathered M) (t : ℕ) : SimProg (M := M) W (Gathered M) := do
  let P : Piece → AttemptPiece := fun L => if L = J then 0 else (kn L).attempt (toCap t)
  let eta : Signer → Eta := fun j' => if pieceOf j' = J then 0 else (kn (pieceOf j')).eta (toCap t)
  let keys : Signer → AttemptKey M := fun j' => (kn (verifierPiece j')).attemptKey (toCap t)
  let p ← sample (unif AttemptPiece)
  let Δ ← sample (unif M.F)
  let uniform := (acc.1 ++ [(p, be (toCap t), bκ (toCap t), none)], acc.2)
  match no t with
  | none => pure uniform
  | some n => do
    match ← askIdeal W (.prepare nb n P eta keys 0) with
    | none => pure uniform
    | some (w1h, T) =>
      let P' := update P J p
      let w1 := w1Of (x's A (X t) (fun L => maskImage A (P' L)) fun L => dither'Of (P' L))
      let other := if J = 0 then eta 1 else eta 0
      let v : ModPair := (xi (X t (pieceOf i)), xi' A 0 (pieceOf i) (X t (pieceOf i)) (P (pieceOf i)))
      pure (acc.1 ++ [(p, w1h - w1 - other, keyFor χ v (eta i) T Δ, some acc.2)], acc.2 + 1)
end Steps

/-- The pieces of the nonce at place `j` as planting reads them, from the list `ys` of the seed's fresh pieces. -/
def seedPieces (J : Piece) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (rq : Request) (sd : Sid)
    (ys : List NoncePiece) (j : ℕ) : Piece → NoncePiece := fun L =>
  if L = J then (if j < rq.plan.fresh then ys.getD (toCap j).val 0 else
    match rq.plan.oldAt j with | some x => (hidden x.1).nonce x.2 | none => 0)
  else noncePiece (known L) sd rq.plan j
/-- The planted seed, from the uniform seed `base` and what the two loops gathered. -/
def plantedSeed (rq : Request) (key : BatchKey) (base : Seed F M) (ys : List NoncePiece)
    (vs : List (AttemptPiece × Eta × AttemptKey M × Option ℕ)) : Seed F M :=
  base.withFields ⟨fun k => if k.val < rq.plan.fresh then ys.getD k.val 0 else base.nonce k,
    fun t => if t.val < rq.plan.attempts.length then (vs.getD t.val (0, 0, 0, none)).1 else base.attempt t,
    fun t => if t.val < rq.plan.attempts.length then (vs.getD t.val (0, 0, 0, none)).2.1 else base.eta t, key,
    fun t => if t.val < rq.plan.attempts.length then (vs.getD t.val (0, 0, 0, none)).2.2.1 else base.attemptKey t⟩

theorem plant_eq (W : World) (c : Corruption) (a : Rho × Mat) (rq : Request) (sd : Sid) (known : Piece → Sid → Seed F M)
    (hidden : Sid → Seed F M) (named : Party → ModPair) (z : SimState F M) : plant W c a rq sd known hidden named z = (do
  let J := lackedBy (c.role rq.plan.roles)
  let i := (signerOf c rq.plan.roles).getD 0
  let U := ((← askIdeal W (.batch rq.plan.roles (fun j => (known (verifierPiece j) sd).batchKey) 0)) :
    Option (Fin 256 → Tag)).getD 0
  let χ ← sample (unif Chi)
  let base ← sample (unif (Seed F M))
  let ys ← (List.range rq.plan.fresh).mapM (nonceStep W J (fun L => known L sd) z.counts.1)
  let g ← (List.range rq.plan.attempts.length).foldlM (attemptStep W a.2 J i (fun L => known L sd) z.counts.1 χ base.eta
    base.attemptKey (fun t => plantNo z rq.plan (rq.plan.placeOf t))
    fun t => seedPieces J known hidden rq sd ys (rq.plan.placeOf t)) ([], z.counts.2.2)
  let θ := plantedSeed rq (χ, keyMasks χ (keyPieceAt named rq.plan.roles (pieceOf i)) U) base ys g.1
  pure (θ, { z with
    seeds := update z.seeds (c.party, sd) (some θ)
    planted := z.planted ++ [(sd, z.counts.1, (List.range rq.plan.fresh).map (z.counts.2.1 + ·),
      g.1.map fun v => v.2.2.2.getD 0)]
    counts := (z.counts.1 + 1, z.counts.2.1 + rq.plan.fresh, g.2) })) := rfl

section Laws
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
  (i : Signer) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) (rq : Request) (sd : Sid)
  (oX : Sid → Fin cap → NoncePiece)
/-- The record of fresh nonce `k` with the hidden piece `x`. -/
def freshRec (k : ℕ) (x : NoncePiece) : Protocol.NonceRec :=
  ⟨rq.plan.roles, nonceAt i known sd (toCap k) x, Nunatak.gOf (nonceAt i known sd (toCap k) x), fun _ => none,
    fun _ => false⟩
variable {c i rq}
theorem nonceStep_law (hc : c.At rq.plan.roles (roleOf i)) (hOk : rq.plan.Ok) {nb k : ℕ} (hk : k < rq.plan.fresh)
    {b : Protocol.BatchRec} {st : Protocol.State M} (hb : st.batches[nb]? = some b) (hr : b.roles = rq.plan.roles) :
    lawWith (idealParties H E c a s named) (nonceStep (EW H E) (pieceOf (1 - i)) (fun L => known L sd) nb k) st =
      (nonceSlot (planting a.2 named i known hidden rq sd oX) (toCap k)).map fun y =>
        (y.2, { st with nonces := st.nonces ++ [freshRec i known rq sd k y.1] }) := by
  have hJ : lackedBy (c.role b.roles) = pieceOf (1 - i) := hr ▸ hidden_of_at hc
  refine ext_mean fun φ => ?_
  refine (mean_lawWith_call_seq _ _ _ _ _).trans ?_
  rw [ideal_nonce H E c a s named _ hb, hJ, hr, mean_map, mean_map, nonceSlot,
    if_pos (show (toCap k).val < (planting a.2 named i known hidden rq sd oX).rq.plan.fresh from
      (toCap_val' (lt_of_lt_of_le hk hOk.1)).symm ▸ hk), mean_bind]
  refine mean_congr _ fun x _ => ?_
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans ?_
  simp only [update_hole, Option.getD_some, planting_gAt, mean_map]
  exact mean_congr _ fun y _ => mean_pure _ _

/-- The loop over fresh nonces draws the slots of the nonces. -/
theorem nonceLoop_law (hc : c.At rq.plan.roles (roleOf i)) (hOk : rq.plan.Ok) {nb : ℕ} {b : Protocol.BatchRec}
    {st : Protocol.State M} (hb : st.batches[nb]? = some b) (hr : b.roles = rq.plan.roles) :
    lawWith (idealParties H E c a s named)
        ((List.range rq.plan.fresh).mapM (nonceStep (EW H E) (pieceOf (1 - i)) (fun L => known L sd) nb)) st =
      (each cap (nonceSlot (planting a.2 named i known hidden rq sd oX))).map fun v =>
        ((List.range rq.plan.fresh).map fun k => (v (toCap k)).2,
          { st with nonces := st.nonces ++ (List.range rq.plan.fresh).map fun k => freshRec i known rq sd k (v (toCap k)).1 }) := by
  refine mapM_law _ _ _ _ (fun n (v : Fin cap → NoncePiece × NoncePiece) => ((List.range n).map fun k => (v (toCap k)).2,
    { st with nonces := st.nonces ++ (List.range n).map fun k => freshRec i known rq sd k (v (toCap k)).1 }))
    (fun v => ?_) _ fun n hn v => ?_
  · simp only [List.range_zero, List.map_nil, List.append_nil]
  · have hn' : n < cap := lt_of_lt_of_le hn hOk.1
    rw [nonceStep_law H E a s named known hidden sd oX hc hOk hn (by exact hb) hr, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp, List.range_succ, List.map_append, List.map_singleton, update_self, List.append_assoc,
      map_update hn' (fun _ h => List.mem_range.1 h) (fun _ (u : NoncePiece × NoncePiece) => u.2),
      map_update hn' (fun _ h => List.mem_range.1 h) fun k (u : NoncePiece × NoncePiece) => freshRec i known rq sd k u.1]

/-- The record of attempt `t` of batch `b` on the nonce `n` with number `idx`, with the hidden values `w`. -/
def slotRec (c : Corruption) (roles : Roles) (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (t : ℕ) (w : Trip M) :
    Protocol.AttemptRec M :=
  attemptRec c a.2 b idx n (fieldsAt c roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w)) t 0
theorem prepared_eq (hc : c.At rq.plan.roles (roleOf i)) (b : Protocol.BatchRec) (idx : ℕ) {n : Protocol.NonceRec}
    (hr : n.roles = rq.plan.roles) (t : ℕ) (p : AttemptPiece) (e : Eta) (u : Signer → AttemptKey M) :
    prepared c a b idx n (fun L => if L = pieceOf (1 - i) then 0 else (known L sd).attempt (toCap t))
        (fun j => if pieceOf j = pieceOf (1 - i) then 0 else (known (pieceOf j) sd).eta (toCap t))
        (fun j => (known (verifierPiece j) sd).attemptKey (toCap t)) p e u =
      newAttempt c a.2 b idx n (attemptAt i known sd (toCap t) p)
        (fun j => if pieceOf j = pieceOf (1 - i) then e else (known (pieceOf j) sd).eta (toCap t))
        (w1Of (x's a.2 n.X (fun K => maskImage a.2 (attemptAt i known sd (toCap t) p K))
            fun K => dither'Of (attemptAt i known sd (toCap t) p K)) +
          (if pieceOf 0 = pieceOf (1 - i) then e else (known (pieceOf 0) sd).eta (toCap t)) +
          if pieceOf 1 = pieceOf (1 - i) then e else (known (pieceOf 1) sd).eta (toCap t))
        (fun j => if verifierPiece j = pieceOf (1 - i) then u i else (known (verifierPiece j) sd).attemptKey (toCap t))
        (fun j => if verifierPiece j = pieceOf (1 - i) then u i else (known (verifierPiece j) sd).attemptKey (toCap t)) 0 := by
  have hR : c.role n.roles = roleOf i := hr ▸ hc.2
  have hJ : lackedBy (roleOf i) = pieceOf (1 - i) := hc.2 ▸ hidden_of_at hc
  unfold prepared newAttempt
  simp only [hR, hJ, update_hole, etaValues_at i (fun K => (known K sd).eta (toCap t)),
    macKeys_at i (fun K => (known K sd).attemptKey (toCap t)) u]
  rfl
theorem slotRec_eq (hc : c.At rq.plan.roles (roleOf i)) (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (t : ℕ)
    (w : Trip M) : slotRec a known sd c rq.plan.roles b idx n t w =
      newAttempt c a.2 b idx n (attemptAt i known sd (toCap t) w.1)
        (fun j => if pieceOf j = pieceOf (1 - i) then w.2.1 else (known (pieceOf j) sd).eta (toCap t))
        (w1Of (x's a.2 n.X (fun K => maskImage a.2 (attemptAt i known sd (toCap t) w.1 K))
            fun K => dither'Of (attemptAt i known sd (toCap t) w.1 K)) +
          (if pieceOf 0 = pieceOf (1 - i) then w.2.1 else (known (pieceOf 0) sd).eta (toCap t)) +
          if pieceOf 1 = pieceOf (1 - i) then w.2.1 else (known (pieceOf 1) sd).eta (toCap t))
        (fun j => if verifierPiece j = pieceOf (1 - i) then w.2.2 else (known (verifierPiece j) sd).attemptKey (toCap t))
        (fun j => if verifierPiece j = pieceOf (1 - i) then w.2.2 else (known (verifierPiece j) sd).attemptKey (toCap t)) 0 := by
  have e₁ (K : Piece) : (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w) K).attempt (toCap t) =
      attemptAt i known sd (toCap t) w.1 K := by
    unfold fieldsAt attemptAt; rw [hidden_of_at hc]; split <;> rfl
  have e₂ (K : Piece) : (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w) K).eta (toCap t) =
      if K = pieceOf (1 - i) then w.2.1 else (known K sd).eta (toCap t) := by
    unfold fieldsAt; rw [hidden_of_at hc]; split <;> rfl
  have e₃ (K : Piece) : (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w) K).attemptKey (toCap t) =
      if K = pieceOf (1 - i) then w.2.2 else (known K sd).attemptKey (toCap t) := by
    unfold fieldsAt; rw [hidden_of_at hc]; split <;> rfl
  unfold slotRec attemptRec
  simp only [e₁, e₂, e₃]
theorem slotRec_masked (hc : c.At rq.plan.roles (roleOf i)) (ho : ∀ o ∈ rq.plan.old, o.1 ≠ sd) (b : Protocol.BatchRec)
    (idx : ℕ) {n : Protocol.NonceRec} {t : ℕ} (hv : (toCap t).val = t) {xw : Fin cap → NoncePiece}
    (hX : n.X = placeAt i known rq sd oX xw (rq.plan.placeOf t)) (w : Trip M) (w' : Eta) :
    (slotRec a known sd c rq.plan.roles b idx n t w).maskedW1 - w' -
      (if pieceOf (1 - i) = 0 then (if pieceOf 1 = pieceOf (1 - i) then 0 else (known (pieceOf 1) sd).eta (toCap t))
        else if pieceOf 0 = pieceOf (1 - i) then 0 else (known (pieceOf 0) sd).eta (toCap t)) =
      wAt (planting a.2 named i known hidden rq sd oX) xw (toCap t) w.1 + w.2.1 - w' := by
  rw [slotRec_eq a known sd hc, planting_wAt _ _ _ _ _ _ _ _ ho, hv, ← hX]
  exact eta_fit i (fun K => (known K sd).eta (toCap t)) _ _ _
theorem placeAt_own (x : Fin cap → NoncePiece) (j : ℕ) :
    placeAt i known rq sd oX x j (pieceOf i) = noncePiece (known (pieceOf i)) sd rq.plan j := if_neg (pieceOf_ne i)
theorem slotRec_tag (hc : c.At rq.plan.roles (roleOf i)) (b : Protocol.BatchRec) (idx : ℕ) {n : Protocol.NonceRec}
    (hr : n.roles = rq.plan.roles) {t : ℕ} (hv : (toCap t).val = t) {xw : Fin cap → NoncePiece}
    (hX : n.X = placeAt i known rq sd oX xw (rq.plan.placeOf t)) (w : Trip M) :
    (slotRec a known sd c rq.plan.roles b idx n t w).tag i =
      attemptTags (b.key i).1 w.2.2 ((planting a.2 named i known hidden rq sd oX).tagValue (toCap t))
        ((planting a.2 named i known hidden rq sd oX).ownEta (toCap t)) := by
  have e : attemptAt i known sd (toCap t) w.1 (pieceOf i) = (known (pieceOf i) sd).attempt (toCap t) := if_neg (pieceOf_ne i)
  rw [slotRec_eq a known sd hc, planting_tagValue, planting_ownEta, hv]
  simp only [newAttempt, hr, if_neg (not_dealer hc), hc.2, macKeys_own, verifierPiece, if_true, if_neg (pieceOf_ne i), hX,
    placeAt_own, e]
  rw [Facts.xi'_g a.2 n.g 0 _ _ _ (two_ne i).symm]

variable (planted : Sid → Option Request) (o : Sid → Fin cap → NoncePiece) (χ : Chi) (be : Fin cap → Eta)
  (bκ : Fin cap → AttemptKey M) (xw xs : Fin cap → NoncePiece)
/-- A turn of the loop over attempts, for an attempt whose nonce has a record. -/
theorem attemptStep_recorded (hc : c.At rq.plan.roles (roleOf i)) (hOk : rq.plan.Ok) (ho : ∀ o ∈ rq.plan.old, o.1 ≠ sd)
    {nb t idx : ℕ} (ht : t < rq.plan.attempts.length) (hrec : HasRecord planted rq (rq.plan.placeOf t))
    {b : Protocol.BatchRec} {n : Protocol.NonceRec} {st : Protocol.State M} (hb : st.batches[nb]? = some b)
    (hbr : b.roles = rq.plan.roles) (hn : st.nonces[idx]? = some n) (hr : n.roles = rq.plan.roles)
    (hX : n.X = placeAt i known rq sd oX xw (rq.plan.placeOf t)) {no : ℕ → Option ℕ} (hno : no t = some idx)
    {X : ℕ → Piece → NoncePiece} (hX' : X t = placeAt i known rq sd o xs (rq.plan.placeOf t)) (acc : Gathered M) :
    lawWith (idealParties H E c a s named)
        (attemptStep (EW H E) a.2 (pieceOf (1 - i)) i (fun L => known L sd) nb χ be bκ no X acc t) st =
      (attemptSlot (planting a.2 named i known hidden rq sd oX) (planting a.2 named i known hidden rq sd o).old planted
        (b.key i) χ xw xs (toCap t)).map fun y => ((acc.1 ++ [(y.2.1, y.2.2.1, y.2.2.2, some acc.2)], acc.2 + 1),
          { st with attempts := st.attempts ++ [slotRec a known sd c rq.plan.roles b idx n t y.1] }) := by
  have hv := toCap_val' (lt_of_lt_of_le ht hOk.2.2.1)
  have hK : Recorded planted (planting a.2 named i known hidden rq sd oX).rq (toCap t) := by
    unfold Recorded; rw [hv]; exact ⟨ht, hrec⟩
  have hne := pieceOf_ne i
  refine ext_mean fun φ => ?_
  rw [mean_map, attemptSlot, if_pos hK, mean_bind]
  unfold attemptStep
  simp only [hno, mean_lawWith_sample_seq]
  have ask (f : Option (Eta × AttemptTags M) → SimProg (M := M) (EW H E) (Gathered M)) P eta keys :
      mean (lawWith (idealParties H E c a s named) (askIdeal (EW H E) (.prepare nb idx P eta keys 0) >>= f) st) φ =
        mean (idealParties H E c a s named (.inr (.prepare nb idx P eta keys 0)) st) fun r =>
          mean (lawWith (idealParties H E c a s named) (f r.1) r.2) φ := mean_lawWith_call_seq _ _ _ _ _
  have prep (p : AttemptPiece) (e : Eta) (u : Signer → AttemptKey M) :=
    (prepared_eq a known sd hc b idx hr t p e u).trans (slotRec_eq a known sd hc b idx n t (p, e, u i)).symm
  simp only [ask, ideal_prepare H E c a s named _ _ _ hb hn (hbr.trans hr.symm), mean_bind, mean_map, prep,
    entry_at (hr ▸ hc : c.At n.roles (roleOf i)), Option.map_some, mean_lawWith_pure, update_hole, if_neg hne,
    slotRec_masked a named known hidden sd oX hc ho b idx hv hX, slotRec_tag a named known hidden sd oX hc b idx hr hv hX, hX',
    placeAt_own]
  refine Eq.trans ?_ (mean_order i _)
  refine mean_congr _ fun p _ => mean_congr _ fun Δ _ => mean_congr _ fun P _ => mean_congr _ fun e _ =>
    mean_congr _ fun u _ => ?_
  have e₁ := planting_wAt a.2 named i known hidden rq sd o ho xs (toCap t) p
  have e₂ := planting_tagValue a.2 named i known hidden rq sd oX (toCap t)
  rw [hv] at e₁ e₂
  unfold attemptAt at e₁
  rw [← e₁, ← e₂, ← planting_ownEta a.2 named i known hidden rq sd oX]
  rfl

/-- A turn of the loop over attempts, for an attempt whose nonce has no record. -/
theorem attemptStep_other {nb t : ℕ} {b : Protocol.BatchRec} {st : Protocol.State M} (hb : st.batches[nb]? = some b)
    {no : ℕ → Option ℕ} (hno : ∀ idx, no t = some idx → ∃ n, st.nonces[idx]? = some n ∧ b.roles ≠ n.roles)
    (X : ℕ → Piece → NoncePiece) (acc : Gathered M) :
    lawWith (idealParties H E c a s named)
        (attemptStep (EW H E) a.2 (pieceOf (1 - i)) i (fun L => known L sd) nb χ be bκ no X acc t) st =
      (unif (Trip M)).map fun y => ((acc.1 ++ [(y.1, be (toCap t), bκ (toCap t), none)], acc.2), st) := by
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_unif_prod]
  unfold attemptStep
  simp only [mean_lawWith_sample_seq, mean_const]
  refine mean_congr _ fun p _ => (mean_congr _ fun Δ _ => ?_).trans (mean_const _ _)
  cases e : no t with
  | none => exact mean_pure _ _
  | some idx =>
    obtain ⟨n, hn, hr⟩ := hno idx e
    refine (mean_lawWith_call_seq _ _ _ _ _).trans ?_
    rw [ideal_refuse H E c a s named _ _ _ hb hn hr, mean_pure]
    exact mean_pure _ _

omit [EarlyRule] in
theorem recorded_succ (n : ℕ) : recorded planted rq (n + 1) =
    if HasRecord planted rq (rq.plan.placeOf n) then recorded planted rq n ++ [n] else recorded planted rq n := by
  by_cases h : HasRecord planted rq (rq.plan.placeOf n) <;> simp [recorded, List.range_succ, List.filter_append, h]
omit [EarlyRule] in
theorem mem_recorded {n k : ℕ} (h : k ∈ recorded planted rq n) : k < n ∧ HasRecord planted rq (rq.plan.placeOf k) := by
  simpa [recorded] using h
variable (rq) in
/-- What the loop over attempts gathers of attempt `t`, from its slot `y`. -/
def gathered (na t : ℕ) (y : Trip M × Trip M) : AttemptPiece × Eta × AttemptKey M × Option ℕ :=
  if HasRecord planted rq (rq.plan.placeOf t) then (y.2.1, y.2.2.1, y.2.2.2, some (na + (recorded planted rq t).length))
  else (y.2.1, be (toCap t), bκ (toCap t), none)

/-- The loop over attempts draws the slots of the attempts. -/
theorem attemptLoop_law (hc : c.At rq.plan.roles (roleOf i)) (hOk : rq.plan.Ok) (ho : ∀ o ∈ rq.plan.old, o.1 ≠ sd)
    {nb : ℕ} (na : ℕ) {b : Protocol.BatchRec} {st : Protocol.State M} (hb : st.batches[nb]? = some b)
    (hbr : b.roles = rq.plan.roles) {no : ℕ → Option ℕ}
    (hrec : ∀ t < rq.plan.attempts.length, HasRecord planted rq (rq.plan.placeOf t) → ∃ idx n, no t = some idx ∧
      st.nonces[idx]? = some n ∧ n.roles = rq.plan.roles ∧ n.X = placeAt i known rq sd oX xw (rq.plan.placeOf t))
    (hnot : ∀ t < rq.plan.attempts.length, ¬ HasRecord planted rq (rq.plan.placeOf t) → ∀ idx, no t = some idx →
      ∃ n, st.nonces[idx]? = some n ∧ b.roles ≠ n.roles)
    {X : ℕ → Piece → NoncePiece}
    (hX : ∀ t < rq.plan.attempts.length, X t = placeAt i known rq sd o xs (rq.plan.placeOf t)) :
    lawWith (idealParties H E c a s named) ((List.range rq.plan.attempts.length).foldlM
        (attemptStep (EW H E) a.2 (pieceOf (1 - i)) i (fun L => known L sd) nb χ be bκ no X) ([], na)) st =
      (each cap (attemptSlot (planting a.2 named i known hidden rq sd oX) (planting a.2 named i known hidden rq sd o).old planted
        (b.key i) χ xw xs)).map fun v =>
        (((List.range rq.plan.attempts.length).map fun t => gathered rq planted be bκ na t (v (toCap t)),
          na + (recorded planted rq rq.plan.attempts.length).length),
          { st with attempts := st.attempts ++ ((recorded planted rq rq.plan.attempts.length).map fun t =>
            slotRec a known sd c rq.plan.roles b ((no t).getD 0) (st.nonces.getD ((no t).getD 0) (noNonce rq.plan.roles)) t
              (v (toCap t)).1) }) := by
  refine foldlM_law _ _ _ _ _ (fun n (v : Fin cap → Trip M × Trip M) =>
    (((List.range n).map fun t => gathered rq planted be bκ na t (v (toCap t)), na + (recorded planted rq n).length),
      { st with attempts := st.attempts ++ ((recorded planted rq n).map fun t =>
        slotRec a known sd c rq.plan.roles b ((no t).getD 0) (st.nonces.getD ((no t).getD 0) (noNonce rq.plan.roles)) t
          (v (toCap t)).1) })) (fun v => ?_) _ fun n hn v => ?_
  · simp only [recorded, List.range_zero, List.filter_nil, List.map_nil, List.append_nil, List.length_nil, Nat.add_zero]
  have hn' : n < cap := lt_of_lt_of_le hn hOk.2.2.1
  have u₁ := map_update hn' (fun _ h => List.mem_range.1 h) (gathered rq planted be bκ na) v
  have u₂ := map_update hn' (fun _ h => (mem_recorded (rq := rq) planted h).1) (fun t (y : Trip M × Trip M) =>
    slotRec a known sd c rq.plan.roles b ((no t).getD 0) (st.nonces.getD ((no t).getD 0) (noNonce rq.plan.roles)) t y.1) v
  by_cases h : HasRecord planted rq (rq.plan.placeOf n)
  · obtain ⟨idx, r, h₁, h₂, h₃, h₄⟩ := hrec n hn h
    have e : st.nonces.getD idx (noNonce rq.plan.roles) = r := by rw [List.getD_eq_getElem?_getD, h₂]; rfl
    rw [attemptStep_recorded H E a s named known hidden sd oX planted o χ be bκ xw xs hc hOk ho hn h (by exact hb) hbr
      (by exact h₂) h₃ h₄ h₁ (hX n hn)]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [List.range_succ, recorded_succ, if_pos h, List.map_append, List.map_singleton, update_self, u₁, u₂,
      List.append_assoc, List.length_append, List.length_singleton, Nat.add_assoc, h₁, Option.getD_some, e]
    rw [gathered, if_pos h]
  · rw [attemptStep_other H E a s named known sd χ be bκ (by exact hb) (by exact hnot n hn h), attemptSlot,
      if_neg fun e => h (toCap_val' hn' ▸ e.2), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun y => ?_)
    simp only [Function.comp, List.range_succ, recorded_succ, if_neg h, List.map_append, List.map_singleton, update_self, u₁, u₂]
    rw [gathered, if_neg h]
end Laws

/-! ## The slots that planting takes from the uniform seed -/
section Mix
variable (planted : Sid → Option Request) (rq : Request)
/-- A slot of a nonce: the loop's draw for a fresh nonce, and else the uniform seed's piece `x`. -/
def nonceMix (k : Fin cap) (y : NoncePiece × NoncePiece) (x : NoncePiece) : NoncePiece × NoncePiece :=
  if k.val < rq.plan.fresh then y else (0, x)
/-- A slot of an attempt: the loop's draw if the attempt has a record, and else values `w` of the uniform seed, with the
loop's piece for an attempt of the plan. -/
def attemptMix (a : Fin cap) (y : Trip M × Trip M) (w : Trip M) : Trip M × Trip M :=
  if Recorded planted rq a then y else if a.val < rq.plan.attempts.length then (0, y.2.1, w.2) else (0, w)
variable (S : Setting F M) (o : Sid → Seed F M)
theorem nonceMix_law (k : Fin cap) :
    ((nonceSlot S k).bind fun y => (unif NoncePiece).map (nonceMix S.rq k y)) = nonceSlot S k := by
  refine ext_mean fun φ => ?_
  unfold nonceMix
  by_cases hk : k.val < S.rq.plan.fresh
  · simp only [if_pos hk, mean_bind, mean_map, mean_const]
  · simp only [nonceSlot, if_neg hk, mean_bind, mean_map, mean_const]
theorem attemptMix_law (b : BatchKey) (χ : Chi) (xw xs : Fin cap → NoncePiece) (a : Fin cap) :
    ((attemptSlot S o planted b χ xw xs a).bind fun y => (unif (Trip M)).map (attemptMix planted S.rq a y)) =
      attemptSlot S o planted b χ xw xs a := by
  refine ext_mean fun φ => ?_
  unfold attemptMix
  by_cases hr : Recorded planted S.rq a
  · simp only [if_pos hr, mean_bind, mean_map, mean_const]
  · by_cases ha : a.val < S.rq.plan.attempts.length
    · simp only [attemptSlot, if_neg hr, if_pos ha, mean_bind, mean_map, mean_unif_prod, mean_const]
    · simp only [attemptSlot, if_neg hr, if_neg ha, mean_bind, mean_map, mean_const]
theorem mean_reorder {α β γ δ : Type} (p₁ : PMF α) (p₂ : PMF β) (p₃ : PMF γ) (p₄ : α → γ → PMF δ)
    (G : α → β → γ → δ → ℝ≥0∞) :
    (mean p₁ fun a => mean p₂ fun b => mean p₃ fun c => mean (p₄ a c) fun d => G a b c d) =
      mean p₃ fun c => mean p₁ fun a => mean (p₄ a c) fun d => mean p₂ fun b => G a b c d :=
  (mean_congr _ fun _ _ => (mean_comm _ _ _).trans (mean_congr _ fun _ _ => mean_comm _ _ _)).trans (mean_comm _ _ _)
/-- The loops' slots with the uniform seed's values put in are the slots of planting. -/
theorem mean_mix (b : BatchKey) (χ : Chi) (Ψ : (Fin cap → NoncePiece × NoncePiece) → (Fin cap → Trip M × Trip M) → ℝ≥0∞) :
    (mean (unif (Fin cap → NoncePiece)) fun x => mean (unif (Fin cap → Trip M)) fun w => mean (each cap (nonceSlot S)) fun m =>
      mean (each cap (attemptSlot S o planted b χ (fun k => (nonceMix S.rq k (m k) (x k)).1)
        fun k => (nonceMix S.rq k (m k) (x k)).2)) fun t =>
        Ψ (fun k => nonceMix S.rq k (m k) (x k)) fun a => attemptMix planted S.rq a (t a) (w a)) =
    mean (each cap (nonceSlot S)) fun m =>
      mean (each cap (attemptSlot S o planted b χ (fun k => (m k).1) fun k => (m k).2)) (Ψ m) := by
  rw [mean_reorder]
  conv_rhs => rw [← funext (nonceMix_law S), ← mean_each_mix, Ladder.each_unif]
  refine mean_congr _ fun m _ => mean_congr _ fun x _ => ?_
  conv_rhs => rw [← funext (attemptMix_law planted S o b χ _ _), ← mean_each_mix, Ladder.each_unif]
end Mix

/-! ## What the loops gathered -/
section Gathered
variable {c : Corruption} {i : Signer} (a : Rho × Mat) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M) {rq : Request}
  (sd : Sid) (planted : Sid → Option Request) (m : Fin cap → NoncePiece × NoncePiece) (x : Fin cap → NoncePiece)
  (t : Fin cap → Trip M × Trip M) (w : Fin cap → Trip M)
theorem place_lt (hOk : rq.plan.Ok) {t : ℕ} (ht : t < rq.plan.attempts.length) : rq.plan.placeOf t < rq.plan.nonces := by
  refine hOk.2.2.2.2.1 _ ?_
  unfold Plan.placeOf
  rw [List.getD_eq_getElem _ _ ht]
  exact List.getElem_mem ht
theorem oldAt_some {j : ℕ} (hj : j < rq.plan.nonces) (hf : ¬ j < rq.plan.fresh) : ∃ y, rq.plan.oldAt j = some y := by
  have hl : j - rq.plan.fresh < rq.plan.old.length := by unfold Plan.nonces at hj; omega
  exact ⟨_, (if_neg hf).trans (List.getElem?_eq_getElem hl)⟩
theorem seedPieces_eq (hOk : rq.plan.Ok) {j : ℕ} (hj : j < rq.plan.nonces) :
    seedPieces (pieceOf (1 - i)) known hidden rq sd ((List.range rq.plan.fresh).map fun k => (m (toCap k)).2) j =
      placeAt i known rq sd (fun s' => (hidden s').nonce) (fun k => (nonceMix rq k (m k) (x k)).2) j := by
  funext L
  unfold seedPieces placeAt
  split
  · by_cases hf : j < rq.plan.fresh
    · have hv := toCap_val' (lt_of_lt_of_le hf hOk.1)
      rw [if_pos hf, show rq.plan.oldAt j = none from if_pos hf, hv, getD_range _ hf]
      exact congrArg Prod.snd (if_pos (hv.symm ▸ hf)).symm
    · obtain ⟨y, hy⟩ := oldAt_some hj hf
      rw [if_neg hf, hy]
  · rfl
theorem plantedSeed_eq (v : Seed F M) (b key : BatchKey) (na : ℕ) :
    plantedSeed rq key (v.withFields (fieldsOf x b w)) ((List.range rq.plan.fresh).map fun k => (m (toCap k)).2)
        ((List.range rq.plan.attempts.length).map fun n =>
          gathered rq planted (fun a => (w a).2.1) (fun a => (w a).2.2) na n (t (toCap n))) =
      v.withFields (fieldsOf (fun k => (nonceMix rq k (m k) (x k)).2) key fun a => (attemptMix planted rq a (t a) (w a)).2) := by
  have e (a : Fin cap) : (if a.val < rq.plan.attempts.length then
      (fun y : AttemptPiece × Eta × AttemptKey M × Option ℕ => (y.1, y.2.1, y.2.2.1))
        (((List.range rq.plan.attempts.length).map fun n => gathered rq planted (fun a => (w a).2.1) (fun a => (w a).2.2) na n
          (t (toCap n))).getD a.val (0, 0, 0, none)) else w a) = (attemptMix planted rq a (t a) (w a)).2 := by
    unfold attemptMix Recorded
    by_cases ha : a.val < rq.plan.attempts.length
    · rw [if_pos ha, getD_range _ ha, gathered, toCap_fin]
      by_cases hr : HasRecord planted rq (rq.plan.placeOf a.val)
      · rw [if_pos hr, if_pos ⟨ha, hr⟩]
      · rw [if_neg hr, if_neg fun h => hr h.2, if_pos ha]
    · rw [if_neg ha, if_neg fun h => ha h.1, if_neg ha]
  refine congrArg v.withFields ?_
  unfold fieldsOf
  congr 1
  · funext k
    unfold nonceMix
    split
    · next hk => rw [getD_range _ hk, toCap_fin]
    · rfl
  all_goals
    funext a
    beta_reduce
    rw [← e a]
    split <;> rfl
theorem gathered_numbers (be : Fin cap → Eta) (bκ : Fin cap → AttemptKey M) (na : ℕ) :
    (((List.range rq.plan.attempts.length).map fun n => gathered rq planted be bκ na n (t (toCap n))).map
      fun v => v.2.2.2.getD 0) = plantAttempts planted rq na := by
  rw [List.map_map]
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp, gathered]
  split <;> rfl
theorem batchRec_eq (hc : c.At rq.plan.roles (roleOf i)) (piece : Party → ModPair) (u : Signer → BatchKey) :
    batchRec c piece rq.plan.roles (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf x (u i) w)) 0 =
      newBatch c piece rq.plan.roles (fun j => (known (verifierPiece j) sd).batchKey) u 0 := by
  have e (K : Piece) : (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf x (u i) w) K).batchKey =
      if K = pieceOf (1 - i) then u i else (known K sd).batchKey := by
    unfold fieldsAt; rw [hidden_of_at hc]; split <;> rfl
  unfold batchRec newBatch
  simp only [e, hc.2, macKeys_at i (fun K => (known K sd).batchKey) u]
theorem nonceRec_eq (hc : c.At rq.plan.roles (roleOf i)) (b : BatchKey) (k : ℕ) :
    nonceRec rq.plan.roles (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf x b w)) k =
      freshRec i known rq sd k (x (toCap k)) := by
  have e : (fun K => (fieldsAt c rq.plan.roles (fun K => known K sd) (fieldsOf x b w) K).nonce (toCap k)) =
      nonceAt i known sd (toCap k) (x (toCap k)) := by
    funext K; unfold fieldsAt nonceAt; rw [hidden_of_at hc]; split <;> rfl
  unfold nonceRec freshRec
  rw [e]
theorem attemptRec_eq (roles : Roles) (b : Protocol.BatchRec) (idx : ℕ) (n : Protocol.NonceRec) (k : BatchKey) (j : ℕ) :
    attemptRec c a.2 b idx n (fieldsAt c roles (fun K => known K sd) (fieldsOf x k w)) j 0 =
      slotRec a known sd c roles b idx n j (w (toCap j)) := by
  have e (K : Piece) : (fieldsAt c roles (fun K => known K sd) (fieldsOf x k w) K).attempt (toCap j) =
        (fieldsAt c roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w (toCap j)) K).attempt (toCap j) ∧
      (fieldsAt c roles (fun K => known K sd) (fieldsOf x k w) K).eta (toCap j) =
        (fieldsAt c roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w (toCap j)) K).eta (toCap j) ∧
      (fieldsAt c roles (fun K => known K sd) (fieldsOf x k w) K).attemptKey (toCap j) =
        (fieldsAt c roles (fun K => known K sd) (fieldsOf 0 0 fun _ => w (toCap j)) K).attemptKey (toCap j) := by
    unfold fieldsAt; split <;> exact ⟨rfl, rfl, rfl⟩
  unfold slotRec attemptRec
  simp only [(e _).1, (e _).2.1, (e _).2.2]
end Gathered

/-- **The law of planting.** -/
theorem plantLaw_holds : PlantLaw := by
  intro _ H E F M c a s named rq sd known hidden planted oX zs st hp ho hcnt hold
  obtain ⟨ha, hi, hOk⟩ := hp
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hi
  have hc := at_of_signerOf ha hi
  have hJ : lackedBy (c.role rq.plan.roles) = pieceOf (1 - i) := hidden_of_at hc
  have eS (o : Sid → Fin cap → NoncePiece) :
      plantSetting c a.2 named rq sd known hidden o = planting a.2 named i known hidden rq sd o := by
    unfold plantSetting; rw [hi]; rfl
  have c₁ : zs.counts.1 = st.batches.length := by rw [hcnt]
  have c₂ : zs.counts.2.1 = st.nonces.length := by rw [hcnt]
  refine ext_mean fun φ => ?_
  rw [mean_map]
  refine Eq.trans ?_ (Eq.trans (plant_slots (planting a.2 named i known hidden rq sd oX)
    (planting a.2 named i known hidden rq sd fun s' => (hidden s').nonce).old planted ⟨hOk, ho⟩ _).symm
    (by unfold plantLaw; rw [eS, eS]; rfl))
  rw [plant_eq]
  simp only [hJ, hi, Option.getD_some]
  refine (mean_lawWith_call_seq _ _ _ _ _).trans ?_
  rw [ideal_batch, mean_map, slots]
  refine Eq.trans (mean_congr _ fun u _ => ?_) (mean_unif_slot i _)
  generalize hb : newBatch c (truePiece c s named) rq.plan.roles (fun j => (known (verifierPiece j) sd).batchKey) u 0 = b
  have hbr : b.roles = rq.plan.roles := hb ▸ rfl
  have hbk : b.key i = u i := by rw [← hb]; simp only [newBatch, hc.2, macKeys_own]
  have hbt : b.keyTag i = keyTags (u i) (keyPieceAt named rq.plan.roles (pieceOf i)) := by
    have e : keyPieceAt (truePiece c s named) rq.plan.roles (pieceOf i) = keyPieceAt named rq.plan.roles (pieceOf i) :=
      update_of_ne (lacking_ne (hidden_of_at hc ▸ pieceOf_ne i)) _ _
    rw [← hb]; simp only [newBatch, hc.2, macKeys_own, if_neg (not_dealer hc), e]
  have hb₁ : (st.batches ++ [b])[zs.counts.1]? = some b := by rw [c₁]; exact List.getElem?_concat_length
  simp only [entry_at hc, Option.getD_some, mean_lawWith_sample_seq, hbt]
  refine mean_congr _ fun χ _ => ?_
  rw [mean_unif_seed]
  refine mean_congr _ fun v _ => ?_
  rw [mean_unif_fieldsOf, ← mean_mix, ← mean_const (unif BatchKey) (mean (unif (Fin cap → NoncePiece)) _)]
  refine mean_congr _ fun bk _ => mean_congr _ fun x _ => mean_congr _ fun w _ => ?_
  rw [mean_lawWith_seq, nonceLoop_law H E a s named known hidden sd oX hc hOk (by exact hb₁) hbr, mean_map]
  refine mean_congr _ fun m _ => ?_
  have hN : ((List.range rq.plan.fresh).map fun k => freshRec i known rq sd k (m (toCap k)).1) =
      (List.range rq.plan.fresh).map fun k => freshRec i known rq sd k (nonceMix rq (toCap k) (m (toCap k)) (x (toCap k))).1 :=
    List.map_congr_left fun k hk => by
      have hk := List.mem_range.1 hk
      rw [nonceMix, if_pos ((toCap_val' (lt_of_lt_of_le hk hOk.1)).symm ▸ hk)]
  rw [mean_lawWith_seq, hN, attemptLoop_law H E a s named known hidden sd oX planted (fun s' => (hidden s').nonce) χ _ _
    (fun k => (nonceMix rq k (m k) (x k)).1) (fun k => (nonceMix rq k (m k) (x k)).2) hc hOk ho _ (by exact hb₁) hbr ?rec ?other
    fun t ht => seedPieces_eq known hidden sd m x hOk (place_lt hOk ht), mean_map, hbk]
  case rec =>
    intro t ht hr
    by_cases hf : rq.plan.placeOf t < rq.plan.fresh
    · refine ⟨_, freshRec i known rq sd (rq.plan.placeOf t) ((fun k => (nonceMix rq k (m k) (x k)).1)
        (toCap (rq.plan.placeOf t))), if_pos hf, ?_, rfl, funext fun L => ?_⟩
      · dsimp only
        rw [c₂, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
          List.getElem?_range hf]
        rfl
      · have e : rq.plan.oldAt (rq.plan.placeOf t) = none := if_pos hf
        simp only [freshRec, nonceAt, placeAt, noncePiece, e]
    · obtain ⟨y, hy⟩ := oldAt_some (place_lt hOk ht) hf
      obtain ⟨idx, n, h₁, h₂, h₃, h₄⟩ := (hold _ y hy).1 hr
      refine ⟨idx, n, h₁, ?_, h₃, funext fun L => ?_⟩
      · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1).trans h₂
      · simp only [h₄, placeAt, noncePiece, hy, hidden_of_at hc]
  case other =>
    intro t ht hr idx e
    obtain ⟨y, hy⟩ := oldAt_some (place_lt hOk ht) fun hf => hr (.inl hf)
    obtain ⟨n, h₁, h₂⟩ := (hold _ y hy).2 hr idx e
    exact ⟨n, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₁).1).trans h₁, fun h => h₂ (h.symm.trans hbr)⟩
  refine mean_congr _ fun t _ => (mean_lawWith_pure _ _ _ _).trans (congrArg φ ?_)
  have eθ := plantedSeed_eq planted (rq := rq) m x t w v bk (χ, keyMasks χ (keyPieceAt named rq.plan.roles (pieceOf i))
    (keyTags (u i) (keyPieceAt named rq.plan.roles (pieceOf i)))) zs.counts.2.2
  refine Prod.ext (Prod.ext eθ ?_) ?_
  · unfold plantedSim
    dsimp only
    rw [gathered_numbers]
    exact congrArg (fun θ => ({ zs with
      seeds := update zs.seeds (c.party, sd) (some θ)
      planted := _
      counts := _ } : SimState F M)) eθ
  · unfold plantedIdeal fromSlots
    dsimp only
    rw [batchRec_eq known sd _ _ hc, hb, List.map_congr_left fun k _ => nonceRec_eq known sd _ _ hc (u i) k]
    congr 2
    refine List.map_congr_left fun n hn => ?_
    obtain ⟨h₁, h₂⟩ := mem_recorded planted hn
    have hv := toCap_val' (lt_of_lt_of_le h₁ hOk.2.2.1)
    rw [attemptRec_eq, attemptMix, if_pos (show Recorded planted (planting a.2 named i known hidden rq sd oX).rq (toCap n) from
      ⟨hv.symm ▸ h₁, hv.symm ▸ h₂⟩)]
    rfl
end Nunatak.Engine.Assemble
