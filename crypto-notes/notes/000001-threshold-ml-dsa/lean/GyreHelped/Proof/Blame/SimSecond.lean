import GyreHelped.Proof.Blame.SimSend
import GyreHelped.Proof.Blame.SimFree
import GyreHelped.Proof.Blame.SimInv
/-! # Public blame, simulation: round 2 is a shared step

In round 2 an honest signer takes the sum of the digits and sends its messages for the nonce and the rounding rows. The
true messages that `kappa1`'s draw makes have the law of the reduction's, one row after the other, and what `kappa1` draws
after the step is the rest of the attempt. The other branches read and write only what `kappa1` keeps. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law)
open Layer (weight)
open Common.Subgaussian (pi)
open scoped BigOperators ENNReal

variable {N r : ℕ}

namespace Second
section Row
variable (Γ : Setting N)

/-- The law of the reduction's message: the last of its row is made from the opened sum `Xo`, and any other is uniform. -/
def hLaw (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ) (Xo : Vec 6 Fq) : PMF (Msg N r) :=
  if IsLast Γ B t j row then PMF.pure (finishMsg B t j row c (lastMsg Γ B t j row c Xo))
  else (unif (Vec 6 Fq × (Fin N → Tag r))).map (finishMsg B t j row c)

theorem isLast_iff {B : Batch N r} {t : Attempt N r} {j : Fin N} {row : Row} :
    IsLast Γ B t j row ↔ (unsent Γ B t row).erase j = ∅ := by
  simp only [IsLast, unsent, eq_empty_iff_forall_notMem, mem_erase, mem_filter, mem_sdiff, Option.isSome_iff_ne_none]
  exact ⟨fun h i g => h i ⟨⟨g.1, g.2.1.1⟩, g.2.1.2⟩ g.2.2, fun h i g e => h i ⟨g.1.1, ⟨g.1.2, g.2⟩, e⟩⟩

/-- The key tags for each signer of the batch have the sums that the key corrections fix. -/
def KeySums (B : Batch N r) : Prop := ∀ v ∈ B.S, ∀ k, ∑ i ∈ B.S, ((B.sg i).keyTags k).1 v =
  mac (B.sg v).key (toRow (scale (Pi.single k 1) (∑ i ∈ B.S, weight B.S i • (B.sg i).rho))) + (B.sg v).keyPads k -
    B.pub.keyCorr v k

/-- Signer `j`'s key tags for the coordinator are those that the coordinator's key correction fixes. -/
def KeyCo (B : Batch N r) (j : Fin N) : Prop := ∀ k, ((B.sg j).keyTags k).2 =
  mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • (B.sg j).rho))) +
    macTags B.co.tagKey B.S ((B.sg j).keyTags k).1 + B.co.keyPads j k - B.pub.keyCorr0 j k

/-- **A sent message, at its row.** -/
theorem rowDraw_send (hN : N < q) {B : Batch N r} {t : Attempt N r} {X Xo : Vec 6 Fq} {row : Row} {j : Fin N}
    {c : Fin 256 → ℤ} (hj : j ∈ unsent Γ B t row) (hc : rowChal row (t.chalOf Γ j) = rowChal row c)
    (hK1 : KeySums B) (hK2 : KeyCo B j)
    (hl : IsLast Γ B t j row → (∀ i ∈ B.S \ Γ.C, rowChal row (t.chalOf Γ i) = rowChal row c) ∧
      Xo = X + toRow (8 • scale (rowChal row c) (∑ i ∈ B.S, weight B.S i • (B.pub.delta i + (B.sg i).rho))))
    (F : Msg N r → (Fin N → Msg N r) → ℝ≥0∞) :
    mean (rowDraw Γ B t X row) (fun D => F (msgOf B j row c (D j)) (normD Γ B t row D)) =
      mean (hLaw Γ B t j row c Xo) fun m => mean (rowDraw Γ B (t.send j row m) X row) fun D => F m (normD Γ B t row D) := by
  unfold hLaw
  by_cases h : IsLast Γ B t j row
  · rw [if_pos h, mean_pure]
    exact rowDraw_send_last Γ hN hj ((isLast_iff Γ).1 h) hc (hl h).1 hK1 hK2 (hl h).2 F
  · rw [if_neg h, mean_map]
    exact rowDraw_send_mid Γ hN hj (nonempty_iff_ne_empty.2 fun e => h ((isLast_iff Γ).2 e)) hc hK2 F

theorem rowDraw_send_other (B : Batch N r) (t : Attempt N r) (j : Fin N) {row row' : Row} (m : Msg N r) (h : row' ≠ row)
    (Y : Vec 6 Fq) : rowDraw Γ B (t.send j row m) Y row' = rowDraw Γ B t Y row' := by
  have hk : ∀ i, knownDealt Γ B (t.send j row m) i row' = knownDealt Γ B t i row' := fun i =>
    knownDealt_send_other Γ m (Or.inr h)
  simp only [rowDraw, hk, unsent_send_other Γ m h]
  rfl

theorem withDealt_norm (B : Batch N r) (t : Attempt N r) (y : Row → Fin N → Msg N r) (row : Row) (v : Fin N → Msg N r) :
    withDealt Γ.C B t (update y row (normD Γ B t row v)) = withDealt Γ.C B t (update y row v) := by
  unfold withDealt
  refine congrArg (fun s => ({ t with sg := s } : Attempt N r)) (funext fun j => ?_)
  by_cases hj : j ∈ B.S \ Γ.C
  · rw [if_pos hj, if_pos hj]
    refine congrArg (SignerAtt.mk · _) (funext fun row' => ?_)
    by_cases e : row' = row
    · subst e
      simp only [update_self, normD, if_pos hj]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      dsimp only
      split <;> rfl
    · simp only [update_of_ne e]
  · rw [if_neg hj, if_neg hj]

theorem message_withDealt {B : Batch N r} (t : Attempt N r) (D : Row → Fin N → Msg N r) {j : Fin N} (hj : j ∈ B.S \ Γ.C)
    (row : Row) (c : Fin 256 → ℤ) : message B (withDealt Γ.C B t D) j row c = msgOf B j row c (D row j) := by
  rw [message_eq_msgOf]
  simp only [withDealt, if_pos hj, msgOf]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  dsimp only
  split <;> rfl

/-- **A sent message, at its attempt.** -/
theorem kAtt_send (hN : N < q) {B : Batch N r} {t : Attempt N r} {X : Row → Vec 6 Fq} {Xo : Vec 6 Fq} {row : Row}
    {j : Fin N} {c : Fin 256 → ℤ} (hj : j ∈ unsent Γ B t row) (hc : rowChal row (t.chalOf Γ j) = rowChal row c)
    (hK1 : KeySums B) (hK2 : KeyCo B j)
    (hl : IsLast Γ B t j row → (∀ i ∈ B.S \ Γ.C, rowChal row (t.chalOf Γ i) = rowChal row c) ∧
      Xo = X row + toRow (8 • scale (rowChal row c) (∑ i ∈ B.S, weight B.S i • (B.pub.delta i + (B.sg i).rho))))
    (G : Msg N r → Attempt N r → ℝ≥0∞) :
    mean (kAtt Γ B t X) (fun t' => G (message B t' j row c) (t'.send j row (message B t' j row c))) =
      mean (hLaw Γ B t j row c Xo) fun m => mean (kAtt Γ B (t.send j row m) X) (G m) := by
  have hjS : j ∈ B.S \ Γ.C := (mem_filter.1 hj).1
  have hP : ∀ m, (fun row' => rowDraw Γ B (t.send j row m) (X row') row') =
      update (fun row' => rowDraw Γ B t (X row') row') row (rowDraw Γ B (t.send j row m) (X row) row) := fun m => by
    funext row'
    by_cases e : row' = row
    · subst e; rw [update_self]
    · rw [update_of_ne e, rowDraw_send_other Γ B t j m e]
  unfold kAtt
  simp only [hP, Layer.pi_update, mean_map, mean_bind]
  rw [← Layer.pi_redraw (fun row' => rowDraw Γ B t (X row') row') row, mean_bind, mean_comm (hLaw Γ B t j row c Xo),
    Layer.pi_redraw]
  refine mean_congr _ fun y _ => ?_
  rw [mean_map]
  have key := rowDraw_send Γ hN (X := X row) (Xo := Xo) hj hc hK1 hK2 hl
    fun m D => G m ((withDealt Γ.C B t (update y row D)).send j row m)
  simp only [withDealt_norm] at key
  simp only [message_withDealt Γ t _ hjS, update_self]
  exact key
end Row

section Bat
variable (Γ : Setting N) (sh : Fin N → Vec 5 Fq)

theorem sameB_withKt (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) :
    SameB Γ.C B (withKt Γ sh B kt) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j => ?_, fun j hj => ?_,
    List.forall₂_same.2 fun t _ => sameA_refl Γ.C t⟩
  · simp only [withKt]; split <;> exact ⟨rfl, rfl⟩
  · simp only [withKt]; rw [if_neg fun h => (mem_sdiff.1 h).2 hj]

/-- The reduction's message reads only what two agreeing batches share. -/
theorem hLaw_same {B B' : Batch N r} (h : SameB Γ.C B B') (t : Attempt N r) (j : Fin N) (row : Row) (c : Fin 256 → ℤ)
    (Xo : Vec 6 Fq) : hLaw Γ B' t j row c Xo = hLaw Γ B t j row c Xo := by
  have hf : finishMsg B' t j row c = finishMsg B t j row c := by
    funext p; simp only [finishMsg, h.1, shareTag_same h (sameA_refl Γ.C t)]
  have hm : ∀ i, (if i ∈ Γ.C then message B' t i row c else (t.sent i row).getD 0) =
      if i ∈ Γ.C then message B t i row c else (t.sent i row).getD 0 := fun i => by
    split
    · rename_i hi
      simp only [message, h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1 i hi]
    · rfl
  have hl : lastMsg Γ B' t j row c Xo = lastMsg Γ B t j row c Xo := by
    simp only [lastMsg, hm, h.1, sumTag_same h (sameA_refl Γ.C t)]
  have hi : IsLast Γ B' t j row = IsLast Γ B t j row := by simp only [IsLast, h.1]
  unfold hLaw
  rw [hf, hl, hi]

theorem withKt_rho (B : Batch N r) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) (j : Fin N) :
    ((withKt Γ sh B kt).sg j).rho = rhoOf Γ sh B j := by
  simp only [withKt, rhoOf]; split <;> rfl

/-- **The key tags that `kappa1` draws fit the key corrections.** -/
theorem ktDraw_fits (hN : N < q) {B : Batch N r} (hne : (B.S \ Γ.C).Nonempty) :
    ∀ kt ∈ (ktDraw Γ sh B).support, KeySums (withKt Γ sh B kt) ∧ ∀ j ∈ B.S \ Γ.C, KeyCo (withKt Γ sh B kt) j := by
  intro kt hkt
  simp only [ktDraw, PMF.support_map] at hkt
  obtain ⟨y, hy, rfl⟩ := hkt
  have hU : (B.S \ Γ.C).card < q := (card_le_univ _).trans_lt (by simpa using hN)
  have hs := (affU_support hU hy).2 hne
  have hS := sameB_withKt Γ sh B fun j => if j ∈ B.S \ Γ.C then fun k =>
      (y j k, mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • rhoOf Γ sh B j))) +
        macTags B.co.tagKey B.S (y j k) + B.co.keyPads j k - B.pub.keyCorr0 j k)
    else (B.sg j).keyTags
  refine ⟨fun v hv k => ?_, fun j hj k => ?_⟩
  · have hv' : v ∈ B.S := hv
    simp only [withKt_rho]
    rw [(hS.2.2.2.2.2.2.2.2.1 v).1, (hS.2.2.2.2.2.2.2.2.1 v).2]
    have hk := congrFun (congrFun hs k) v
    simp only [Finset.sum_apply] at hk
    show ∑ i ∈ B.S, _ = mac (B.sg v).key (toRow (scale (Pi.single k 1) (∑ i ∈ B.S, weight B.S i • rhoOf Γ sh B i))) +
      (B.sg v).keyPads k - B.pub.keyCorr v k
    rw [← sum_sdiff (inter_subset_left (s₂ := Γ.C)), sdiff_inter_self_left,
      sum_congr rfl (g := fun i => y i k v) fun i hi => by simp only [withKt, if_pos hi, if_pos hv'],
      sum_congr rfl (s₁ := B.S ∩ Γ.C) (g := fun i => ((B.sg i).keyTags k).1 v) fun i hi => by
        simp only [withKt]; rw [if_neg fun g => (mem_sdiff.1 g).2 (mem_inter.1 hi).2], hk]
    abel
  · rw [withKt_rho]
    show _ = mac B.co.key (toRow (scale (Pi.single k 1) (weight B.S j • rhoOf Γ sh B j))) +
      macTags B.co.tagKey B.S _ + B.co.keyPads j k - B.pub.keyCorr0 j k
    simp only [withKt, if_pos hj]
    rw [macTags_congr B.co.tagKey (t := fun i => if i ∈ B.S then y j k i else ((B.sg j).keyTags k).1 i) (u := y j k)
      fun i hi => if_pos hi]

/-- The shares that `kappa1`'s key masks give are the true ones. -/
theorem withKt_shares {B : Batch N r} (hδ : ∀ i ∈ B.S ∩ Γ.C, B.pub.delta i = sh i - (B.sg i).rho)
    (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) :
    ∑ i ∈ B.S, weight B.S i • (B.pub.delta i + ((withKt Γ sh B kt).sg i).rho) = ∑ i ∈ B.S, weight B.S i • sh i := by
  refine sum_congr rfl fun i hi => ?_
  rw [withKt_rho, rhoOf]
  by_cases hC : i ∈ Γ.C
  · rw [if_neg fun g => (mem_sdiff.1 g).2 hC, hδ i (mem_inter.2 ⟨hi, hC⟩), sub_add_cancel]
  · rw [if_pos (mem_sdiff.2 ⟨hi, hC⟩), add_sub_cancel]

/-- The draws of the attempts before and after attempt `a`. -/
def restA (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) (a : ℕ) (kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r) :
    PMF (List (Attempt N r) × List (Attempt N r)) :=
  ((B.attempts.zipIdx.take a).mapM fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)).bind fun xs =>
    ((B.attempts.zipIdx.drop (a + 1)).mapM fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2)).map (xs, ·)

theorem restA_length {B : Batch N r} {Xb : ℕ → Row → Vec 6 Fq} {a : ℕ} (ha : a < B.attempts.length)
    {kt : Fin N → Fin 256 → (Fin N → Tag r) × Tag r} : ∀ p ∈ (restA Γ sh B Xb a kt).support, p.1.length = a := by
  intro p hp
  simp only [restA, PMF.mem_support_bind_iff, PMF.support_map] at hp
  obtain ⟨xs, hxs, ys, -, rfl⟩ := hp
  rw [mapM_length xs hxs, List.length_take, List.length_zipIdx]
  exact min_eq_left ha.le

/-- **One attempt of a batch drawn first**, with that attempt replaced by `u`. -/
theorem mean_kBat_put (B : Batch N r) (Xb : ℕ → Row → Vec 6 Fq) {a : ℕ} (ha : a < B.attempts.length) (u : Attempt N r)
    (Φ : Batch N r → ℝ≥0∞) :
    mean (kBat Γ sh (B.put a u) Xb) Φ = mean (ktDraw Γ sh B) fun kt => mean (kAtt Γ (withKt Γ sh B kt) u (Xb a)) fun t' =>
      mean (restA Γ sh B Xb a kt) fun p => Φ { withKt Γ sh B kt with attempts := p.1 ++ t' :: p.2 } := by
  unfold kBat restA
  rw [ktDraw_congr Γ sh (B := B) (B' := B.put a u) rfl rfl rfl rfl]
  simp only [mean_bind, mean_map]
  refine mean_congr _ fun kt _ => ?_
  have e : (fun p : Attempt N r × ℕ => kAtt Γ (withKt Γ sh (B.put a u) kt) p.1 (Xb p.2)) =
      fun p => kAtt Γ (withKt Γ sh B kt) p.1 (Xb p.2) :=
    funext fun p => kAtt_congr Γ (B := withKt Γ sh B kt) (B' := withKt Γ sh (B.put a u) kt) rfl rfl rfl rfl _ _
  have ez : (withKt Γ sh (B.put a u) kt).attempts.zipIdx = B.attempts.zipIdx.set a (u, a) := by
    show (B.attempts.set a u).zipIdx = _
    refine List.ext_getElem? fun k => ?_
    simp only [List.getElem?_zipIdx, List.getElem?_set, List.length_zipIdx, zero_add]
    by_cases h : a = k
    · subst h; simp [ha]
    · simp [h]
  rw [e, ez, Layer.mapM_set _ _ a (by simpa using ha)]
  simp only [mean_bind, mean_map]
  rfl

theorem put_self {B : Batch N r} {a : ℕ} {t : Attempt N r} (ha : B.attempts[a]? = some t) : B.put a t = B := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 ha
  unfold Batch.put
  rw [← he, List.set_getElem_self]

/-- The law of the reduction's send. -/
theorem law_hSend (A : Mat) (s₁ : Vec 5 Fq) (id : ℕ × ℕ) (B : Batch N r) (t : Attempt N r) (j : Fin N) (row : Row)
    (msg : Bytes) (c : Fin 256 → ℤ) (e : Hidden × Opened) :
    law ((hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).send id B t j row msg c e) =
      (hLaw Γ B t j row c ((openRow Γ s₁ id t.d c (e.1 id) e.2 row id row).getD 0)).map
        (·, e.1, if IsLast Γ B t j row then openRow Γ s₁ id t.d c (e.1 id) e.2 row else e.2) := by
  rw [hEngine_send]
  unfold sendWith hLaw
  by_cases h : IsLast Γ B t j row
  · simp only [if_pos h, LowerBounds.Exact.law_map, LowerBounds.Exact.law_pure, PMF.pure_map]
  · simp only [if_neg h, LowerBounds.Exact.law_map, LowerBounds.Exact.law_sample, PMF.map_comp]
    rfl
end Bat

section Att
variable (Γ : Setting N)

theorem rowChal_of_ne {row : Row} (h : row ≠ .nonce) (c : Fin 256 → ℤ) : rowChal row c = 0 := if_neg h

/-- Taking the digits changes the signer's challenge, which no message that it has sent reads. -/
theorem kAtt_take (B : Batch N r) {t : Attempt N r} {i : Fin N} (hn : t.sent i .nonce = none) (E : Vec 6 Fq)
    (X : Row → Vec 6 Fq) : kAtt Γ B (t.take i .digits E) X = (kAtt Γ B t X).map (·.take i .digits E) := by
  refine kAtt_map Γ (·.take i .digits E) B t X (fun Y row => ?_) fun _ => rfl
  have hk : ∀ k, knownDealt Γ B (t.take i .digits E) k row = knownDealt Γ B t k row := fun k => by
    unfold knownDealt
    split
    · rfl
    · rw [take_sent]
      cases hm : t.sent k row with
      | none => rfl
      | some m =>
        have e : rowChal row ((t.take i .digits E).chalOf Γ k) = rowChal row (t.chalOf Γ k) := by
          by_cases hr : row = .nonce
          · subst hr
            have hki : k ≠ i := fun e => by rw [e, hn] at hm; cases hm
            simp only [Attempt.chalOf, take_took, hki, false_and, if_false]
            rfl
          · rw [rowChal_of_ne hr, rowChal_of_ne hr]
        simp only [dealtOf, e]
  simp only [rowDraw, hk]
  rfl

/-- **Round 2 at its attempt**: the two true messages have the law of the reduction's, one after the other. -/
theorem kAtt_second (hN : N < q) {B : Batch N r} {t : Attempt N r} {X : Row → Vec 6 Fq} {i : Fin N} (hi : i ∈ B.S \ Γ.C)
    (h₂ : t.sent i .nonce = none) (h₃ : t.sent i .rounding = none) (E : Vec 6 Fq) {c : Fin 256 → ℤ}
    (hc : (t.take i .digits E).chalOf Γ i = c) (hK1 : KeySums B) (hK2 : KeyCo B i) {X₂ X₃ : Vec 6 Fq}
    (hl₂ : IsLast Γ B (t.take i .digits E) i .nonce → (∀ k ∈ B.S \ Γ.C, (t.take i .digits E).chalOf Γ k = c) ∧
      X₂ = X .nonce + toRow (8 • scale c (∑ k ∈ B.S, weight B.S k • (B.pub.delta k + (B.sg k).rho))))
    (hl₃ : ∀ m₂, IsLast Γ B ((t.take i .digits E).send i .nonce m₂) i .rounding → X₃ = X .rounding)
    (G : Msg N r → Msg N r → Attempt N r → ℝ≥0∞) :
    mean (kAtt Γ B t X) (fun t' => G (message B (t'.take i .digits E) i .nonce c)
        (message B ((t'.take i .digits E).send i .nonce (message B (t'.take i .digits E) i .nonce c)) i .rounding c)
        (((t'.take i .digits E).send i .nonce (message B (t'.take i .digits E) i .nonce c)).send i .rounding
          (message B ((t'.take i .digits E).send i .nonce (message B (t'.take i .digits E) i .nonce c)) i .rounding c))) =
      mean (hLaw Γ B (t.take i .digits E) i .nonce c X₂) fun m₂ =>
        mean (hLaw Γ B ((t.take i .digits E).send i .nonce m₂) i .rounding c X₃) fun m₃ =>
          mean (kAtt Γ B (((t.take i .digits E).send i .nonce m₂).send i .rounding m₃) X) (G m₂ m₃) := by
  have e₁ := kAtt_send Γ hN (B := B) (t := t.take i .digits E) (X := X) (Xo := X₂) (row := .nonce) (j := i) (c := c)
    (mem_filter.2 ⟨hi, h₂⟩) (by rw [hc]) hK1 hK2
    (fun h => ⟨fun k hk => by rw [(hl₂ h).1 k hk], (hl₂ h).2⟩)
    fun m₂ t'' => G m₂ (message B t'' i .rounding c) (t''.send i .rounding (message B t'' i .rounding c))
  rw [kAtt_take Γ B h₂, mean_map] at e₁
  rw [e₁]
  refine mean_congr _ fun m₂ _ => ?_
  refine kAtt_send Γ hN (B := B) (t := (t.take i .digits E).send i .nonce m₂) (X := X) (Xo := X₃) (row := .rounding)
    (j := i) (c := c) (mem_filter.2 ⟨hi, ?_⟩) ?_ hK1 hK2 (fun h => ⟨fun k _ => ?_, ?_⟩) (G m₂)
  · rw [send_sent_other _ _ (Or.inr (by decide))]; exact h₃
  · rw [rowChal_of_ne (by decide), rowChal_of_ne (by decide)]
  · rw [rowChal_of_ne (by decide), rowChal_of_ne (by decide)]
  · rw [hl₃ m₂ h, rowChal_of_ne (by decide), zero_scale, smul_zero, toRow_zero, add_zero]
end Att

section Hosts
variable (Γ : Setting N) (A : Mat) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq) {Q₀ : Type} {R₀ : Q₀ → Type}

/-- The opened rows after signer `i`'s round 2. -/
def opened₂ (B : Batch N r) (u : Attempt N r) (b a : ℕ) (i : Fin N) (e : Hidden × Opened) : Opened :=
  if IsLast Γ B u i .nonce then openRow Γ s₁ (b, a) u.d (u.chalOf Γ i) (e.1 (b, a)) e.2 .nonce else e.2

/-- Round 2 of the true run with opened rows, when the test passes. -/
theorem second_o {Q : Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) {st : State N r} {e : Hidden × Opened}
    {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hb : st[b]? = some B) (ha : B.attempts[a]? = some t) {i : Fin N}
    {β : Binding} {s s' : Vec 6 Fq × Tag r} (hu : t.under i = some β) (hr : received B t .digits i s = some s')
    (hc : B.cert (some i) = none ∧ t.took i .digits = none)
    (hp : s'.2 = sumTag B t i .digits 0 s'.1 ∧ e.2 (b, a) .digits = some s'.1) :
    parties up Γ (oEngine Γ A sh s₁) (.inr (.second b a i s)) (st, e) =
      let u := t.take i .digits s'.1
      let m₂ := message B u i .nonce (u.chalOf Γ i)
      let m₃ := message B (u.send i .nonce m₂) i .rounding (u.chalOf Γ i)
      pure (Step.sends [m₂, m₃], st.set b (B.put a ((u.send i .nonce m₂).send i .rounding m₃)), e.1,
        opened₂ Γ s₁ B u b a i e) := by
  simp only [parties, find_at hb, ha, Option.map_some, hu, hr]
  rw [if_pos hc, if_pos (show _ ∧ (oEngine (Q := Q) (R := R) Γ A sh s₁).accepts (b, a) .digits s'.1 e from hp)]
  simp only [oEngine, pure_bind', openRow, ite_self]
  rfl

/-- Round 2 of the reduction's run, when the test passes. -/
theorem second_h (up : (y : Q₀) → LowerBounds.Exact.Plain (R₀ y)) {st : State N r} {e : Hidden × Opened}
    {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hb : st[b]? = some B) (ha : B.attempts[a]? = some t) {i : Fin N}
    {β : Binding} {s s' : Vec 6 Fq × Tag r} (hu : t.under i = some β) (hr : received B t .digits i s = some s')
    (hc : B.cert (some i) = none ∧ t.took i .digits = none)
    (hp : s'.2 = sumTag B t i .digits 0 s'.1 ∧ e.2 (b, a) .digits = some s'.1) :
    law (parties up Γ (hEngine Γ A sh s₁) (.inr (.second b a i s)) (st, e)) =
      let u := t.take i .digits s'.1
      (hLaw Γ B u i .nonce (u.chalOf Γ i) (truthOf s₁ (e.1 (b, a) .nonce) .nonce (u.chalOf Γ i))).bind fun m₂ =>
        (hLaw Γ B (u.send i .nonce m₂) i .rounding (u.chalOf Γ i)
          ((opened₂ Γ s₁ B u b a i e (b, a) .rounding).getD 0)).map fun m₃ =>
          (Step.sends [m₂, m₃], st.set b (B.put a ((u.send i .nonce m₂).send i .rounding m₃)), e.1,
            opened₂ Γ s₁ B u b a i e) := by
  simp only [parties, find_at hb, ha, Option.map_some, hu, hr]
  rw [if_pos hc, if_pos (show _ ∧ (hEngine (Q := Empty) (R := fun _ => Unit) Γ A sh s₁).accepts (b, a) .digits s'.1 e
    from hp)]
  rw [LowerBounds.Exact.law_bind, law_hSend, PMF.bind_map]
  have e₂ : (openRow Γ s₁ (b, a) (t.take i .digits s'.1).d ((t.take i .digits s'.1).chalOf Γ i) (e.1 (b, a)) e.2 .nonce
      (b, a) .nonce).getD 0 = truthOf s₁ (e.1 (b, a) .nonce) .nonce ((t.take i .digits s'.1).chalOf Γ i) := by
    simp only [openRow, update_self, Option.getD_some]
  rw [e₂]
  refine congrArg _ (funext fun m₂ => ?_)
  simp only [Function.comp]
  rw [LowerBounds.Exact.law_bind, law_hSend, PMF.bind_map]
  simp only [openRow, ite_self, Function.comp_def, LowerBounds.Exact.law_pure]
  rfl
end Hosts
end Second

section Main
open Second
variable (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Setting N) (sh : Fin N → Vec 5 Fq) (s₁ : Vec 5 Fq)

/-- Round 2 is shared at its batch when the signer's test passes. -/
theorem batchOK_second_pass (hN : N < q) (hT : Γ.C.card < Γ.T)
    (hsh : ∀ S : Finset (Fin N), S.card = Γ.T → ∑ j ∈ S, weight S j • sh j = s₁) (z : State N r × (Hidden × Opened))
    (hz : InvH Γ sh s₁ z) {b a : ℕ} {B : Batch N r} {t : Attempt N r} (hb : z.1[b]? = some B)
    (ha : B.attempts[a]? = some t) {i : Fin N} {β : Binding} {s s' : Vec 6 Fq × Tag r} (hu : t.under i = some β)
    (hr : received B t .digits i s = some s') (hc : B.cert (some i) = none ∧ t.took i .digits = none)
    (hp : s'.2 = sumTag B t i .digits 0 s'.1 ∧ z.2.2 (b, a) .digits = some s'.1) :
    BatchOK1 H expandA Γ sh s₁ (.inr (.second b a i s)) z b B := by
  obtain ⟨st, e⟩ := z
  change st[b]? = some B at hb
  change _ ∧ e.2 (b, a) .digits = _ at hp
  have hB : BatchH Γ sh s₁ b B e.1 e.2 := hz.1 b B hb
  have hA := hB.att a t ha
  have hal : a < B.attempts.length := (List.getElem?_eq_some_iff.1 ha).1
  have hi : i ∈ B.S \ Γ.C := hA.under i (by simp [hu])
  have h₂ : t.sent i .nonce = none := by
    have := (hA.sentNonce i).not; simp only [hc.2, Option.isSome_none, Bool.false_eq_true, not_false_eq_true,
      iff_true, Option.not_isSome_iff_eq_none] at this; exact this
  have h₃ : t.sent i .rounding = none := by
    have := (hA.sentPair i).not; simp only [h₂, Option.isSome_none, Bool.false_eq_true, not_false_eq_true,
      true_iff, Option.not_isSome_iff_eq_none] at this; exact this
  -- the honest signers share the challenge once the others have sent the nonce row
  have hch : IsLast Γ B (t.take i .digits s'.1) i .nonce →
      ∀ k ∈ B.S \ Γ.C, (t.take i .digits s'.1).chalOf Γ k = (t.take i .digits s'.1).chalOf Γ i := fun hl k hk => by
    by_cases ek : k = i
    · rw [ek]
    · have hs : (t.sent k .nonce).isSome := hl k (mem_sdiff.2 ⟨mem_erase.2 ⟨ek, (mem_sdiff.1 hk).1⟩, (mem_sdiff.1 hk).2⟩)
      obtain ⟨E, hE⟩ := Option.isSome_iff_exists.1 ((hA.sentNonce k).1 hs)
      have hEs : E = s'.1 := (hA.took_digits hE).trans (hA.open_digits hp.2).symm
      refine chal_eq (t := t.take i .digits s'.1) hB.order (a := a) (hB.bound a t ha) hA.under
        (hA.tookUnder k (by simp [hE])) (by show (t.under i).isSome; simp [hu]) ?_
      simp only [take_took, ek, false_and, if_false, and_self, if_true, hE, hEs]
  -- the last rounding message comes with the last nonce message, which opens the rounding row
  have hl₃ : ∀ m₂, IsLast Γ B ((t.take i .digits s'.1).send i .nonce m₂) i .rounding →
      (opened₂ Γ s₁ B (t.take i .digits s'.1) b a i e (b, a) .rounding).getD 0 = e.1 (b, a) .rounding := fun m₂ hl => by
    have hl' : IsLast Γ B (t.take i .digits s'.1) i .nonce := fun k hk => by
      have := hl k hk
      rw [send_sent_other _ _ (Or.inr (by decide))] at this
      exact (hA.sentPair k).2 this
    simp only [opened₂, if_pos hl', openRow, update_self, Option.getD_some]
  have eH : hostH H expandA Γ sh s₁ (.inr (.second b a i s)) (st, e) = _ :=
    second_h Γ Γ.a.2 sh s₁ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y) hb ha hu hr hc hp
  unfold BatchOK1
  refine ext_mean fun F => ?_
  rw [eH]
  simp only [mean_bind, mean_map, set_get hb, Option.getD_some]
  have hput := mean_kBat_put Γ sh B (rowsOfB (st, e) b) hal t
  rw [put_self ha] at hput
  rw [hput]
  have hX : ∀ (st' : State N r) o, rowsOfB (st', e.1, o) b = rowsOfB (st, e) b := fun _ _ => rfl
  simp only [hX, mean_kBat_put Γ sh B (rowsOfB (st, e) b) hal]
  simp only [← mean_comm (ktDraw Γ sh B)]
  refine mean_congr _ fun kt hkt => ?_
  obtain ⟨hK1, hK2⟩ := ktDraw_fits Γ sh hN (hB.hon_nonempty hT) kt hkt
  have hS := sameB_withKt Γ sh B kt
  have key := kAtt_second Γ hN (B := withKt Γ sh B kt) (t := t) (X := rowsOfB (st, e) b a) (i := i) hi h₂ h₃ s'.1 rfl
    hK1 (hK2 i hi) (X₂ := truthOf s₁ (e.1 (b, a) .nonce) .nonce ((t.take i .digits s'.1).chalOf Γ i))
    (X₃ := (opened₂ Γ s₁ B (t.take i .digits s'.1) b a i e (b, a) .rounding).getD 0)
    (fun hl => ⟨hch hl, by
      show _ = _ + toRow (8 • scale _ (∑ k ∈ B.S, weight B.S k • (B.pub.delta k + ((withKt Γ sh B kt).sg k).rho)))
      rw [withKt_shares Γ sh hB.delta, hsh B.S hB.card]; rfl⟩)
    (fun m₂ hl => hl₃ m₂ hl)
    fun m₂ m₃ t'' => mean (restA Γ sh B (rowsOfB (st, e) b) a kt) fun p =>
      F (Step.sends [m₂, m₃], { withKt Γ sh B kt with attempts := p.1 ++ t'' :: p.2 }, e.1,
        opened₂ Γ s₁ B (t.take i .digits s'.1) b a i e)
  simp only [hLaw_same Γ hS] at key
  rw [← key]
  refine mean_congr _ fun t' ht' => mean_congr _ fun p hp' => ?_
  have hl := restA_length Γ sh hal p hp'
  have ht := kAtt_same Γ t' ht'
  obtain ⟨sg', rfl⟩ : ∃ sg', t' = { t with sg := sg' } := ⟨_, ht.eq⟩
  generalize hB' : ({ withKt Γ sh B kt with attempts := p.1 ++ ({ t with sg := sg' } : Attempt N r) :: p.2 } : Batch N r) = B'
  have ha' : B'.attempts[a]? = some { t with sg := sg' } := by
    rw [← hB', ← hl]; simp
  have hst : sumTag B' { t with sg := sg' } i .digits 0 s'.1 = sumTag B t i .digits 0 s'.1 := by
    rw [← sumTag_same hS ht, ← hB']; rfl
  have eO : hostO H expandA Γ sh s₁ (.inr (.second b a i s)) (st.set b B', e) = _ :=
    (congrArg LowerBounds.Exact.law (second_o Γ Γ.a.2 sh s₁ (Q₀ := (W H expandA).Q) (R₀ := (W H expandA).R) (fun y => call y)
      (set_get hb B') ha' (β := β) (s := s) (s' := s') hu (by rw [← hr, ← hB']; rfl) (by rw [← hB']; exact hc)
      ⟨hp.1.trans hst.symm, hp.2⟩)).trans (LowerBounds.Exact.law_pure _)
  rw [eO, mean_pure]
  simp only [set_get (set_get hb B'), Option.getD_some]
  subst hB'
  refine congrArg F (Prod.ext rfl (Prod.ext ?_ rfl))
  simp only [Batch.put]
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero]
  rfl

/-- **Round 2 is shared at its batch.** -/
theorem batchOK_second (hN : N < q) (hT : Γ.C.card < Γ.T)
    (hsh : ∀ S : Finset (Fin N), S.card = Γ.T → ∑ j ∈ S, weight S j • sh j = s₁) (z : State N r × (Hidden × Opened))
    (hz : InvH Γ sh s₁ z) {b : ℕ} {B : Batch N r} (hb : z.1[b]? = some B) (a : ℕ) (i : Fin N) (s : Vec 6 Fq × Tag r) :
    BatchOK1 H expandA Γ sh s₁ (.inr (.second b a i s)) z b B := by
  cases ha : B.attempts[a]? with
  | none =>
    refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
      (kBat_id Γ sh B _)
    simp only [parties, find_at hst, h.get_none ha, Option.map_none]
  | some t =>
    by_cases hact : ∃ β s', t.under i = some β ∧ received B t .digits i s = some s' ∧ B.cert (some i) = none ∧
        t.took i .digits = none
    · obtain ⟨β, s', hu, hr, hc⟩ := hact
      by_cases hp : s'.2 = sumTag B t i .digits 0 s'.1 ∧ z.2.2 (b, a) .digits = some s'.1
      · exact batchOK_second_pass H expandA Γ sh s₁ hN hT hsh z hz hb ha hu hr hc hp
      · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb
          (Step.opens (B.sg i).key (B.sg i).keyPads (B.attempts.map fun t => (t.sg i).pads))
          (fun B' => { B' with cert := update B'.cert (some i) (some (.sum b a .digits 0 i s'.1 s'.2)) })
          (fun up E hE st B' hst h => ?_)
          (kBat_field Γ sh (fun B' => { B' with cert := update B'.cert (some i) (some (.sum b a .digits 0 i s'.1 s'.2)) })
            B _ rfl rfl rfl rfl rfl fun _ _ => rfl)
        obtain ⟨t', ha', h'⟩ := h.get ha
        have hu' : t'.under i = some β := by rw [h'.2.2.2.2.1]; exact hu
        have hr' : received B' t' .digits i s = some s' := by rw [received_same h h']; exact hr
        have hc' : B'.cert (some i) = none ∧ t'.took i .digits = none := by
          rw [h.2.2.2.2.2.2.2.1, h'.2.2.2.2.2.2.1]; exact hc
        refine ⟨_, ?_, set_get hst _⟩
        simp only [parties, find_at hst, ha', Option.map_some, hu', hr']
        rw [if_pos hc', if_neg fun g => hp ⟨by rw [← sumTag_same h h']; exact g.1, by rw [← hE]; exact g.2⟩]
        simp only [drop]
        rw [(h.2.2.2.2.2.2.2.2.1 i).1, (h.2.2.2.2.2.2.2.2.1 i).2,
          forall₂_map_eq h.2.2.2.2.2.2.2.2.2.2 (f := fun t => (t.sg i).pads) (g := fun t => (t.sg i).pads)
            fun x y hxy => hxy.2.2.2.2.2.2.2.2.1 i]
    · refine batchOK_of_pure Γ H expandA sh s₁ _ z hb Step.nothing id (fun up E _ st B' hst h => ⟨st, ?_, hst⟩)
        (kBat_id Γ sh B _)
      obtain ⟨t', ha', h'⟩ := h.get ha
      simp only [parties, find_at hst, ha', Option.map_some]
      split
      · rename_i β s' hu hr
        rw [if_neg fun g => hact ⟨β, s', by rw [← h'.2.2.2.2.1]; exact hu, by rw [← received_same h h']; exact hr,
          by rw [← h.2.2.2.2.2.2.2.1, ← h'.2.2.2.2.2.2.1]; exact g⟩]
      · rfl
end Main

end GyreHelped.Blame
