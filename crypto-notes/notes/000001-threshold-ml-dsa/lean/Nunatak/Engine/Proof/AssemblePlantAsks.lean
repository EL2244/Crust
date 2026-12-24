import Nunatak.Engine.Proof.AssemblePlantForm
import Nunatak.Engine.Proof.AssembleSettle
import Nunatak.Engine.Proof.Facts.Dealer
/-! # Planting: loops, settings and the asks of the ideal preprocessing

The simulator plants a hidden seed by a sequence of asks of the ideal preprocessing and draws. This file gives the law of a loop
that draws one slot at each turn, what the setting of a planted batch reads, and the law of each ask. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws Nunatak.Engine.SimHop
open Nunatak.Engine.Posterior LowerBounds.Exact
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## Loops that draw one slot at each turn -/
section Loops
variable {Q σ α β γ V : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
/-- A loop whose turn `n` draws slot `n` of a vector has the law of one draw of the vector. -/
theorem loop_law (run : ℕ → PMF γ) (step : ℕ → γ → PMF γ) (ν : Fin cap → PMF V) (G : ℕ → (Fin cap → V) → γ)
    (h0 : ∀ v, run 0 = PMF.pure (G 0 v)) (hs : ∀ n, run (n + 1) = (run n).bind (step n)) (N : ℕ)
    (hG : ∀ n < N, ∀ v, step n (G n v) = (ν (toCap n)).map fun y => G (n + 1) (update v (toCap n) y)) :
    run N = (each cap ν).map (G N) := by
  refine ext_mean fun φ => ?_
  induction N generalizing φ with
  | zero =>
    rw [mean_map, ← mean_const (each cap ν) (mean (run 0) φ)]
    exact mean_congr _ fun v _ => by rw [h0 v, mean_pure]
  | succ n ih =>
    rw [hs, mean_bind, ih fun k hk => hG k (Nat.lt_succ_of_lt hk), mean_map, mean_map]
    refine Eq.trans ?_ ((mean_each_update ν (toCap n) _).trans (mean_comm _ _ _)).symm
    exact mean_congr _ fun v _ => by rw [hG n (Nat.lt_succ_self n), mean_map]
theorem lawWith_mapM_succ (f : ℕ → Prog Q R α) (s : σ) (n : ℕ) : lawWith h ((List.range (n + 1)).mapM f) s =
    (lawWith h ((List.range n).mapM f) s).bind fun r => (lawWith h (f n) r.2).map fun q => (r.1 ++ [q.1], q.2) := by
  rw [List.range_succ, List.mapM_append, lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  rw [lawWith_seq]
  rfl
theorem lawWith_foldlM_succ (g : β → ℕ → Prog Q R β) (b : β) (s : σ) (n : ℕ) :
    lawWith h ((List.range (n + 1)).foldlM g b) s =
      (lawWith h ((List.range n).foldlM g b) s).bind fun r => lawWith h (g r.1 n) r.2 := by
  rw [List.range_succ, List.foldlM_append, lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
/-- The law of a loop that gathers one value at each turn. -/
theorem mapM_law (f : ℕ → Prog Q R α) (s : σ) (ν : Fin cap → PMF V) (G : ℕ → (Fin cap → V) → List α × σ)
    (h0 : ∀ v, G 0 v = ([], s)) (N : ℕ) (hG : ∀ n < N, ∀ v, ((lawWith h (f n) (G n v).2).map fun q =>
      ((G n v).1 ++ [q.1], q.2)) = (ν (toCap n)).map fun y => G (n + 1) (update v (toCap n) y)) :
    lawWith h ((List.range N).mapM f) s = (each cap ν).map (G N) :=
  loop_law (fun n => lawWith h ((List.range n).mapM f) s)
    (fun n r => (lawWith h (f n) r.2).map fun q => (r.1 ++ [q.1], q.2)) ν G (fun v => by rw [h0]; rfl)
    (lawWith_mapM_succ h f s) N hG
/-- The law of a loop that folds. -/
theorem foldlM_law (g : β → ℕ → Prog Q R β) (b : β) (s : σ) (ν : Fin cap → PMF V) (G : ℕ → (Fin cap → V) → β × σ)
    (h0 : ∀ v, G 0 v = (b, s)) (N : ℕ) (hG : ∀ n < N, ∀ v, lawWith h (g (G n v).1 n) (G n v).2 =
      (ν (toCap n)).map fun y => G (n + 1) (update v (toCap n) y)) :
    lawWith h ((List.range N).foldlM g b) s = (each cap ν).map (G N) :=
  loop_law (fun n => lawWith h ((List.range n).foldlM g b) s) (fun n r => lawWith h (g r.1 n) r.2) ν G
    (fun v => by rw [h0]; rfl) (lawWith_foldlM_succ h g b s) N hG
theorem map_update {l : List ℕ} {n : ℕ} (hn : n < cap) (hl : ∀ k ∈ l, k < n) (f : ℕ → V → γ) (v : Fin cap → V) (y : V) :
    (l.map fun k => f k (update v (toCap n) y (toCap k))) = l.map fun k => f k (v (toCap k)) :=
  List.map_congr_left fun k hk => by
    have := hl k hk
    rw [update_of_ne fun e => by
      have e' := congrArg Fin.val e
      simp only [toCap, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (lt_trans this hn)] at e'
      omega]
theorem toCap_val' {k : ℕ} (hk : k < cap) : (toCap k).val = k := Nat.mod_eq_of_lt hk
theorem toCap_fin (k : Fin cap) : toCap k.val = k := Fin.ext (toCap_val' k.2)
theorem getD_range (f : ℕ → γ) {n k : ℕ} (hk : k < n) (d : γ) : ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]
theorem mean_order {δ ε : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] [Fintype δ]
    [Nonempty δ] [Fintype ε] [Nonempty ε] (i : Signer) (Φ : α × β → γ × δ × ε → ℝ≥0∞) :
    (mean (unif α) fun p => mean (unif β) fun d => mean (unif γ) fun P => mean (unif δ) fun e =>
      mean (unif (Signer → ε)) fun u => Φ (p, d) (P, e, u i)) =
      mean (unif (γ × δ × ε)) fun w => mean (unif (α × β)) fun y => Φ y w := by
  rw [mean_comm (unif (γ × δ × ε))]
  simp only [mean_unif_prod]
  exact mean_congr _ fun p _ => mean_congr _ fun d _ => mean_congr _ fun P _ => mean_congr _ fun e _ =>
    mean_unif_slot i fun k => Φ (p, d) (P, e, k)
end Loops

/-! ## Pieces, values `η` and keys with one hidden entry -/
section Entries
variable {α : Type} (i : Signer)
theorem update_hole [Zero α] (J : Piece) (g : Piece → α) (y : α) :
    update (fun L => if L = J then 0 else g L) J y = fun L => if L = J then y else g L := by
  funext L
  by_cases h : L = J
  · rw [h, update_self, if_pos rfl]
  · rw [update_of_ne h, if_neg h, if_neg h]
theorem macKeys_at (g : Piece → α) (u : Signer → α) : macKeys (roleOf i) (fun j => g (verifierPiece j)) u =
    macKeys (roleOf i) (fun j => if verifierPiece j = pieceOf (1 - i) then u i else g (verifierPiece j))
      fun j => if verifierPiece j = pieceOf (1 - i) then u i else g (verifierPiece j) := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl
theorem macKeys_own (n u : Signer → α) : macKeys (roleOf i) n u i = u i := if_pos rfl
theorem etaValues_at (g : Piece → Eta) (e : Eta) :
    etaValues (roleOf i) (fun j => if pieceOf j = pieceOf (1 - i) then 0 else g (pieceOf j)) e =
      fun j => if pieceOf j = pieceOf (1 - i) then e else g (pieceOf j) := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl
theorem eta_fit (g : Piece → Eta) (e w w' : Eta) :
    w + (if pieceOf 0 = pieceOf (1 - i) then e else g (pieceOf 0)) + (if pieceOf 1 = pieceOf (1 - i) then e else g (pieceOf 1)) -
      w' - (if pieceOf (1 - i) = 0 then (if pieceOf 1 = pieceOf (1 - i) then 0 else g (pieceOf 1))
        else if pieceOf 0 = pieceOf (1 - i) then 0 else g (pieceOf 0)) = w + e - w' := by
  fin_cases i
  · show w + g (pieceOf 0) + e - w' - g (pieceOf 0) = _
    abel
  · show w + e + g (pieceOf 1) - w' - g (pieceOf 1) = _
    abel
variable {i}
theorem entry_at {c : Corruption} {roles : Roles} (h : c.At roles (roleOf i)) (f : Signer → α) :
    c.entry roles f = some (f i) := by
  unfold Corruption.entry
  fin_cases i
  · exact if_pos h
  · exact (if_neg fun e => absurd (h.2.symm.trans e.2) (by decide)).trans (if_pos h)
theorem not_dealer {c : Corruption} {roles : Roles} (h : c.At roles (roleOf i)) : ¬ c.At roles 0 :=
  fun e => absurd (h.2.symm.trans e.2) (Fin.succ_ne_zero i)
end Entries

variable {F : Field₂} {M : EtaMac}
/-! ## The setting of a planted batch -/
section Setting
variable (A : Mat) (piece : Party → ModPair) (i : Signer) (known : Piece → Sid → Seed F M) (hidden : Sid → Seed F M)
  (rq : Request) (sd : Sid) (oX : Sid → Fin cap → NoncePiece)
/-- The setting of a planted batch whose corrupt signer is `i`, with the hidden pieces `oX` of old nonces. -/
abbrev planting : Setting F M := postSetting A piece i (plantSeeds i known hidden) rq sd oX
/-- The pieces of fresh nonce `k` with the hidden piece `x`. -/
def nonceAt (k : Fin cap) (x : NoncePiece) : Piece → NoncePiece := fun L => if L = pieceOf (1 - i) then x else (known L sd).nonce k
/-- The pieces of attempt `a` with the hidden piece `p`. -/
def attemptAt (a : Fin cap) (p : AttemptPiece) : Piece → AttemptPiece :=
  fun L => if L = pieceOf (1 - i) then p else (known L sd).attempt a
/-- The pieces of the nonce at place `j` of the plan, with the hidden pieces `x` of fresh nonces and `oX` of old ones. -/
def placeAt (x : Fin cap → NoncePiece) (j : ℕ) : Piece → NoncePiece := fun L =>
  if L = pieceOf (1 - i) then (match rq.plan.oldAt j with | none => x (toCap j) | some y => oX y.1 y.2)
  else noncePiece (known L) sd rq.plan j

theorem planting_seeds (ω : Hidden M) (L : Piece) : (planting A piece i known hidden rq sd oX).seeds ω L =
    if L = pieceOf (1 - i) then (planting A piece i known hidden rq sd oX).hiddenSeed ω else known L := by
  show (if L = pieceOf i then plantSeeds i known hidden (pieceOf i) else if L = 2 then plantSeeds i known hidden 2 else _) = _
  by_cases hL : L = pieceOf (1 - i)
  · rw [if_pos hL, hL, if_neg (pieceOf_ne i).symm, if_neg (two_ne (1 - i)).symm]
  · rw [if_neg hL]
    split
    · next h => subst h; exact funext fun _ => if_neg hL
    · next h =>
      have e : L = 2 := by revert hL h; generalize i = j; revert j L; decide
      subst e
      exact (if_pos rfl).trans (funext fun _ => if_neg hL)
theorem planting_own : (planting A piece i known hidden rq sd oX).own = known (pieceOf i) :=
  funext fun _ => if_neg (pieceOf_ne i)
theorem planting_nonce (ω : Hidden M) : ((planting A piece i known hidden rq sd oX).hiddenSeed ω sd).nonce = ω.1.nonce := by
  simp only [Setting.hiddenSeed, postSetting, if_true]
theorem planting_attempt (ω : Hidden M) :
    ((planting A piece i known hidden rq sd oX).hiddenSeed ω sd).attempt = ω.1.attempt := by
  simp only [Setting.hiddenSeed, postSetting, if_true]
theorem planting_old (ω : Hidden M) {s' : Sid} (h : s' ≠ sd) :
    ((planting A piece i known hidden rq sd oX).hiddenSeed ω s').nonce = oX s' := by
  simp only [Setting.hiddenSeed, postSetting, if_neg h]
theorem planting_gAt (k : Fin cap) (y : NoncePiece) :
    gAt (planting A piece i known hidden rq sd oX) k y = Nunatak.gOf (nonceAt i known sd k y) := by
  unfold gAt
  refine congrArg Nunatak.gOf (funext fun L => ?_)
  show ((planting A piece i known hidden rq sd oX).seeds (shell (fun _ => y) 0) L sd).nonce k = _
  unfold nonceAt
  rw [planting_seeds]
  split
  · rw [planting_nonce]; rfl
  · rfl
theorem planting_wAt (ho : ∀ o ∈ rq.plan.old, o.1 ≠ sd) (x : Fin cap → NoncePiece) (a : Fin cap) (p : AttemptPiece) :
    wAt (planting A piece i known hidden rq sd oX) x a p =
      w1Of (x's A (placeAt i known rq sd oX x (rq.plan.placeOf a.val)) (fun L => maskImage A (attemptAt i known sd a p L))
        fun L => dither'Of (attemptAt i known sd a p L)) := by
  have e₁ (L : Piece) : noncePiece ((planting A piece i known hidden rq sd oX).seeds (shell x fun _ => p) L) sd rq.plan
      (rq.plan.placeOf a.val) = placeAt i known rq sd oX x (rq.plan.placeOf a.val) L := by
    unfold placeAt
    rw [planting_seeds]
    split
    · unfold noncePiece
      cases e : rq.plan.oldAt (rq.plan.placeOf a.val) with
      | none => dsimp only; rw [planting_nonce]; rfl
      | some y => dsimp only; rw [planting_old _ _ _ _ _ _ _ _ _ (ho y (oldAt_mem e))]
    · rfl
  have e₂ (L : Piece) : ((planting A piece i known hidden rq sd oX).seeds (shell x fun _ => p) L sd).attempt a =
      attemptAt i known sd a p L := by
    unfold attemptAt
    rw [planting_seeds]
    split
    · rw [planting_attempt]; rfl
    · rfl
  show w1Of (x's A (fun L => noncePiece ((planting A piece i known hidden rq sd oX).seeds (shell x fun _ => p) L) sd rq.plan
    (rq.plan.placeOf a.val)) (fun L => maskImage A (((planting A piece i known hidden rq sd oX).seeds (shell x fun _ => p) L
      sd).attempt a)) fun L => dither'Of (((planting A piece i known hidden rq sd oX).seeds (shell x fun _ => p) L
        sd).attempt a)) = _
  simp only [e₁, e₂]
theorem planting_tagValue (a : Fin cap) : (planting A piece i known hidden rq sd oX).tagValue a =
    (xi (noncePiece (known (pieceOf i)) sd rq.plan (rq.plan.placeOf a.val)),
      xi' A 0 (pieceOf i) (noncePiece (known (pieceOf i)) sd rq.plan (rq.plan.placeOf a.val))
        ((known (pieceOf i) sd).attempt a)) := by
  unfold Setting.tagValue
  rw [planting_own]
  rfl
theorem planting_ownEta (a : Fin cap) : (planting A piece i known hidden rq sd oX).ownEta a = (known (pieceOf i) sd).eta a := by
  unfold Setting.ownEta
  rw [planting_own]
  rfl
end Setting

/-! ## The asks of the ideal preprocessing -/
section Asks
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
theorem ideal_batch (roles : Roles) (keys : Signer → BatchKey) (tags : Signer → Fin 256 → Tag) (st : Protocol.State M) :
    idealParties H E c a s named (.inr (.batch roles keys tags)) st = (unif (Signer → BatchKey)).map fun u =>
      (c.entry roles (newBatch c (truePiece c s named) roles keys u tags).keyTag,
        { st with batches := st.batches ++ [newBatch c (truePiece c s named) roles keys u tags] }) :=
  (law_sample_bind _ _).trans (congrArg _ (funext fun _ => law_pure _))
theorem ideal_nonce {nb : ℕ} {b : Protocol.BatchRec} (X : Piece → NoncePiece) {st : Protocol.State M}
    (hb : st.batches[nb]? = some b) :
    idealParties H E c a s named (.inr (.nonce nb X)) st = (unif NoncePiece).map fun x =>
      (some (Nunatak.gOf (update X (lackedBy (c.role b.roles)) x)),
        { st with nonces := st.nonces ++ [⟨b.roles, update X (lackedBy (c.role b.roles)) x,
          Nunatak.gOf (update X (lackedBy (c.role b.roles)) x), fun _ => none, fun _ => false⟩] }) := by
  unfold idealParties
  simp only [Protocol.parties, hb]
  exact (law_sample_bind _ _).trans (congrArg _ (funext fun _ => law_pure _))
/-- The attempt that the ideal preprocessing prepares from its three draws. -/
def prepared (b : Protocol.BatchRec) (k : ℕ) (n : Protocol.NonceRec) (P : Piece → AttemptPiece) (eta : Signer → Eta)
    (keys : Signer → AttemptKey M) (p : AttemptPiece) (e : Eta) (u : Signer → AttemptKey M) : Protocol.AttemptRec M :=
  let P := update P (lackedBy (c.role n.roles)) p
  let eta := etaValues (c.role n.roles) eta e
  newAttempt c a.2 b k n P eta (w1Of (x's a.2 n.X (fun K => maskImage a.2 (P K)) fun K => dither'Of (P K)) + eta 0 + eta 1)
    keys u 0
theorem ideal_prepare {nb k : ℕ} {b : Protocol.BatchRec} {n : Protocol.NonceRec} (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (keys : Signer → AttemptKey M) {st : Protocol.State M} (hb : st.batches[nb]? = some b)
    (hn : st.nonces[k]? = some n) (hr : b.roles = n.roles) :
    idealParties H E c a s named (.inr (.prepare nb k P eta keys 0)) st = (unif AttemptPiece).bind fun p =>
      (unif Eta).bind fun e => (unif (Signer → AttemptKey M)).map fun u =>
        ((c.entry n.roles (prepared c a b k n P eta keys p e u).tag).map ((prepared c a b k n P eta keys p e u).maskedW1, ·),
          { st with attempts := st.attempts ++ [prepared c a b k n P eta keys p e u] }) := by
  unfold idealParties
  simp only [Protocol.parties, hb, hn, if_pos hr]
  exact (law_sample_bind _ _).trans (congrArg _ (funext fun _ => (law_sample_bind _ _).trans (congrArg _ (funext fun _ =>
    (law_sample_bind _ _).trans (congrArg _ (funext fun _ => law_pure _))))))
theorem ideal_refuse {nb k : ℕ} {b : Protocol.BatchRec} {n : Protocol.NonceRec} (P : Piece → AttemptPiece)
    (eta : Signer → Eta) (keys : Signer → AttemptKey M) {st : Protocol.State M} (hb : st.batches[nb]? = some b)
    (hn : st.nonces[k]? = some n) (hr : b.roles ≠ n.roles) :
    idealParties H E c a s named (.inr (.prepare nb k P eta keys 0)) st = PMF.pure (none, st) := by
  unfold idealParties
  simp only [Protocol.parties, hb, hn, if_neg hr]
  exact law_pure _
end Asks
end Nunatak.Engine.Assemble
