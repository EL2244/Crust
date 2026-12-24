import Nunatak.Engine.Proof.Facts.Mod
import Nunatak.Engine.Proof.Facts.Rounds
/-! # Which openings a signer's values read -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

/-! ## Reading opened bits -/

theorem shareAt_congr_e (S : Nunatak.Adder.Shape) (L : Local S.n) (r e e' : ℕ → Bit) :
    ∀ p, (∀ q, S.w ≤ q → q < p → e q = e' q) → Engine.shareAt S L r e p = Engine.shareAt S L r e' p
  | 0, _ => rfl
  | p + 1, h => by
    simp only [Engine.shareAt]
    split_ifs with h1 h2
    · rfl
    · rw [h p (by omega) (by omega)]
    · rw [h p (by omega) (by omega), shareAt_congr_e S L r e e' p fun q hq hqp => h q hq (by omega)]

theorem halfAt_congr_e (S : Nunatak.Adder.Shape) (L : Local S.n) (r e e' : ℕ → Bit) (p : ℕ)
    (h : ∀ q, S.w ≤ q → q < p → e q = e' q) : halfAt S L r e p = halfAt S L r e' p := by
  unfold halfAt; rw [shareAt_congr_e S L r e e' p h]

theorem halfAt_congr_re (S : Nunatak.Adder.Shape) (L : Local S.n) (r r' e e' : ℕ → Bit) (p : ℕ) (hr : r = r')
    (h : ∀ q, S.w ≤ q → q < p → e q = e' q) : halfAt S L r e p = halfAt S L r' e' p := by
  subst hr; exact halfAt_congr_e S L r e e' p h

theorem outputOf_congr (S : Nunatak.Adder.Shape) (e e' : ℕ → Bit) (h : ∀ p, S.b ≤ p → p < S.n → e p = e' p) :
    outputOf S e = outputOf S e' := by
  unfold outputOf
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_range] at hp
  split_ifs with hb
  · rw [h p hb hp]
  · rfl

theorem alphaBeta_congr (S : Nunatak.Adder.Shape) (r r' e e' : ℕ → Bit) :
    ∀ j, (∀ j' < j, r (S.b + j') = r' (S.b + j') ∧ e (S.b + j') = e' (S.b + j')) →
      Engine.Adder.alphaBeta S r e j = Engine.Adder.alphaBeta S r' e' j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [Engine.Adder.alphaBeta, alphaBeta_congr S r r' e e' j (fun j' hj' => h j' (by omega)),
      (h j (by omega)).1, (h j (by omega)).2]

theorem signerRel₂_congr (S : Nunatak.Adder.Shape) (hS : S.Ok) (hwb' : S.w < S.b) (ε : Fin 2) (r r' e e' t t' : ℕ → Bit)
    (hr : ∀ i < S.n, r i = r' i) (he : ∀ i, i + 1 < S.n → e i = e' i) (ht : ∀ i, S.w ≤ i → i < S.n → t i = t' i) :
    Engine.Adder.signerRel₂ S ε r e t = Engine.Adder.signerRel₂ S ε r' e' t' := by
  obtain ⟨hw, hwb, hbn⟩ := hS
  rw [signerRel₂_low S ⟨hw, hwb, hbn⟩ ε r r' e t hr]
  unfold Engine.Adder.signerRel₂
  congr 1
  · congr 1
    · rw [ht S.w le_rfl (by omega)]
    · refine List.map_congr_left fun j hj => ?_
      simp only [List.mem_range] at hj
      rw [he (S.w + j) (by omega), ht (S.w + j + 1) (by omega) (by omega)]
  · refine List.map_congr_left fun j hj => ?_
    simp only [List.mem_range] at hj
    rw [alphaBeta_congr S r' r' e e' j (fun j' hj' => ⟨rfl, he (S.b + j') (by omega)⟩), he (S.b - 1) (by omega),
      ht (S.b + j) (by omega) (by omega)]

/-! ## A run's values -/

section Run
variable {F : Field₂} {M : EtaMac}

theorem loc_st (I : Inputs F M) (P : Part F M) (st st' : RunState F M) : I.loc P st = I.loc P st' := by
  funext s k c
  have e : (I.indices st s k c).1 = (I.indices st' s k c).1 := by
    cases s
    · rfl
    · exact Eq.trans (b := commitIndex I.A (pieceOf I.me) 0 (noncePiece I.seedD I.sid I.rq.plan (I.rq.plan.placeOf k))
        ((I.seedD I.sid).attempt k) ((I.seedD I.sid).eta k) c) rfl rfl
  rw [Inputs.loc, Inputs.loc, e]

theorem gFresh_congr (I : Inputs F M) (st st' : RunState F M) (k : Fin cap)
    (h : ∀ o, I.nonceOpenings - 3 ≤ o → o < I.nonceOpenings → Inputs.opened st o = Inputs.opened st' o)
    (hN : I.nonceOpenings = 16) : I.gFresh st k = I.gFresh st' k := by
  funext c
  unfold Inputs.gFresh
  rw [outputOf_congr _ _ _ fun p hp hpn => ?_]
  simp only [Side.shape, Side.b, Side.n] at hp hpn
  simp only [Inputs.openedOn, Inputs.openingOf]
  rw [h _ (by omega) (by omega)]

theorem myHalf_congr (I : Inputs F M) (P : Part F M) (st st' : RunState F M) (o : ℕ)
    (h : ∀ o' < o, Inputs.opened st o' = Inputs.opened st' o') : I.myHalf P st o = I.myHalf P st' o := by
  funext k c
  unfold Inputs.myHalf
  rw [loc_st I P st st']
  by_cases h1 : k.val ≥ I.rq.plan.items (if o < I.nonceOpenings then .nonce else .commit)
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : o < I.nonceOpenings
    · rw [if_pos h2, if_pos h2]
      by_cases h3 : c.val < Side.coords .nonce
      · rw [dif_pos h3, dif_pos h3]
        refine halfAt_congr_re _ _ _ _ _ _ _ rfl fun q hq hqp => ?_
        simp only [Side.shape] at hq
        simp only [Inputs.openedOn, Inputs.openingOf]
        rw [h _ (by omega)]
      · rw [dif_neg h3, dif_neg h3]
    · rw [if_neg h2, if_neg h2]
      have hg : I.gAt st (I.rq.plan.placeOf k) = I.gAt st' (I.rq.plan.placeOf k) := by
        unfold Inputs.gAt
        by_cases hj : I.rq.plan.placeOf k < I.rq.plan.fresh
        · rw [if_pos hj, if_pos hj]
          have hN : I.nonceOpenings = 16 := nonceOpenings_of I (by omega)
          exact gFresh_congr I st st' _ (fun o' _ ho' => h o' (by omega)) hN
        · rw [if_neg hj, if_neg hj]
      have hr : (I.indices st .commit k c).2 = (I.indices st' .commit k c).2 := by
        show bit (commitIndex I.A 2 (I.gAt st (I.rq.plan.placeOf k)) _ _ 0 c + 1) =
          bit (commitIndex I.A 2 (I.gAt st' (I.rq.plan.placeOf k)) _ _ 0 c + 1)
        rw [hg]
      refine halfAt_congr_re _ _ _ _ _ _ _ hr fun q hq hqp => ?_
      simp only [Side.shape] at hq
      simp only [Inputs.openedOn, Inputs.openingOf]
      rw [h _ (by omega)]

theorem secondTables_congr (I I' : Inputs F M) (st st' : RunState F M) (j : Signer)
    (hA : I.A = I'.A) (hrq : I.rq = I'.rq) (hsid : I.sid = I'.sid) (hC : I.seedC = I'.seedC)
    (hg : ∀ n, I.rq.plan.fresh ≤ n → I.gOld n = I'.gOld n)
    (hm : ∀ o < I.total, (Inputs.halvesOf st (decide (j = I.me))).getD o 0 =
      (Inputs.halvesOf st' (decide (j = I'.me))).getD o 0)
    (ho : ∀ o, o + 1 < I.total → Inputs.opened st o = Inputs.opened st' o) :
    I.secondTables st j = I'.secondTables st' j := by
  have hN : I.nonceOpenings = I'.nonceOpenings := by simp only [Inputs.nonceOpenings, hrq]
  have hOp : ∀ side i, I.openingOf side i = I'.openingOf side i := by
    intro side i; cases side <;> simp only [Inputs.openingOf, hN]
  have hgAt : ∀ n, I.gAt st n = I'.gAt st' n := by
    intro n
    unfold Inputs.gAt
    rw [← hrq]
    by_cases hn : n < I.rq.plan.fresh
    · rw [if_pos hn, if_pos hn]
      have h16 : I.nonceOpenings = 16 := nonceOpenings_of I (by omega)
      funext c'
      unfold Inputs.gFresh
      rw [outputOf_congr _ _ _ fun p hp hpn => ?_]
      simp only [Side.shape, Side.b, Side.n] at hp hpn
      simp only [Inputs.openedOn]
      rw [← hOp, ho _ (by simp only [Inputs.openingOf, Inputs.total, h16]; omega)]
    · rw [if_neg hn, if_neg hn]
      exact hg n (by omega)
  unfold Inputs.secondTables
  rw [hrq]
  apply lanes.2.2.2
  intro side k hk
  have hk' : k.val < I.rq.plan.items side := by rw [hrq]; exact hk
  funext c
  refine signerRel₂_congr side.shape (shape_ok side) (w_lt_b side) j _ _ _ _ _ _ (fun i _ => ?_) (fun i hi => ?_)
    (fun i hw hn => ?_)
  · cases side with
    | nonce =>
      show bit (nonceIndex ((I.seedC I.sid).nonce k) c + 1) i = bit (nonceIndex ((I'.seedC I'.sid).nonce k) c + 1) i
      rw [hC, hsid]
    | commit =>
      show bit (commitIndex I.A 2 (I.gAt st (I.rq.plan.placeOf k)) (noncePiece I.seedC I.sid I.rq.plan (I.rq.plan.placeOf k))
          ((I.seedC I.sid).attempt k) 0 c + 1) i =
        bit (commitIndex I'.A 2 (I'.gAt st' (I'.rq.plan.placeOf k)) (noncePiece I'.seedC I'.sid I'.rq.plan
          (I'.rq.plan.placeOf k)) ((I'.seedC I'.sid).attempt k) 0 c + 1) i
      rw [hgAt, hA, hrq, hsid, hC]
  · simp only [Inputs.openedOn]
    rw [← hOp]
    have hlt : I.openingOf side i + 1 < I.total := by
      cases side with
      | nonce =>
        simp only [Plan.items] at hk'
        have h16 : I.nonceOpenings = 16 := nonceOpenings_of I (by omega)
        simp only [Side.shape, Side.n] at hi
        simp only [Inputs.openingOf, Inputs.total, h16]; omega
      | commit =>
        simp only [Side.shape, Side.n] at hi
        simp only [Inputs.openingOf, Inputs.total]; omega
    rw [ho _ hlt]
  · simp only [Inputs.sentOn]
    rw [← hOp, hm _ (opening_lt_total I side k hk' i hn)]

theorem causal : Causal := by
  refine ⟨fun F M I P st st' o h => myHalf_congr I P st st' o h,
    fun F M I I' st st' j hA hrq hsid hC hg hm ho => secondTables_congr I I' st st' j hA hrq hsid hC hg hm ho,
    fun F M I P st st' => ⟨loc_st I P st st', ?_, ?_⟩⟩
  · unfold Inputs.firstTables; rw [loc_st I P st st']
  · unfold Inputs.dealerTables; rw [loc_st I P st st']
end Run
end Nunatak.Engine.Facts
