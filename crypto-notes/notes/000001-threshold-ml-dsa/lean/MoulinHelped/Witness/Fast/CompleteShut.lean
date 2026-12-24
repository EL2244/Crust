import MoulinHelped.Witness.Fast.CompleteFlights
open Common Moulin Moulin.Engine MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof
open Shared.Gauss (Chal)
variable {G : Setup} {t : Task G} {p : ReadyBatch} {c : ℕ → OutputShares} {o : Party G → OutputShares}

theorem gvOf_mem {live : List ℕ} {τ : ℕ} (x : Vals) (hτ : τ ∈ live) : gvOf live x τ = some (x (live.idxOf τ)).1 := by
  rw [gvOf, show live.idxOf? τ = some (live.idxOf τ) from ?_]; rfl
  induction live with
  | nil => cases hτ
  | cons a l ih =>
    by_cases e : a = τ
    · simp [List.idxOf?_cons, e]
    · simp [List.idxOf?_cons, e, List.idxOf_cons_ne _ e, ih ((List.mem_cons.1 hτ).resolve_left (Ne.symm e))]

theorem guarded_fst (τ : ℕ) (o : OutputShares) {X : MacField.K × MacField.Kq} (hX : X.1 = 0) (k : ℕ) : (macTimes t τ o X k).1 = 0 := by
  simp [macTimes, MacField.byCoef, MoulinMajority.cut, hX, nth]

variable (H : Honest t p c o)
include H

theorem Honest.acc_fst (ch : ℕ → Option Chal) (live : List ℕ) (hl : ∀ τ ∈ live, τ < t.attempts) (x : Vals) (i : Party G) {τ : ℕ}
    (hτ : τ ∈ live) (hgv : (x (live.idxOf τ)).1 = testShare t p.maskedKey ((ch τ).getD 0) τ (c 0))
    (hacc : accOf t ((gvOf live x τ).getD 0) τ (c 0) = 1) :
    (MacField.element ((sentAcc t i ch live x).body (total t p o)).sum (live.idxOf τ)).1 = -(MacField.wide (macOf t τ fun _ => c 0 .macKeys)).1 := by
  have hgv' : (gvOf live x τ).getD 0 = testShare t p.maskedKey ((ch τ).getD 0) τ (c 0) := by rw [gvOf_mem x hτ]; exact hgv
  have hlack : lack (testShare t p.maskedKey ((ch τ).getD 0) τ (c 0)) ((gvOf live x τ).getD 0) (accOf t ((gvOf live x τ).getD 0) τ (c 0)) = 0 :=
    lack_eq_zero.2 ⟨hgv', hacc⟩
  have e (a : Fin 4) : (((sentAcc t i ch live x).body (total t p o)).sum (4 * live.idxOf τ + a)).1 =
      (MacField.narrow (-(MacField.wide (macOf t τ fun _ => c 0 .macKeys)).1, 0) a).1 := by
    rw [sentAcc, briefSent_sum, rows_one (4, 8 * #t.signers) _ (idx_one hτ) a.2, fieldAcc_congr t ch live x τ H.veiled]
    have e' := congrArg (fun v : Vals => (v a).1) (fieldAcc_veil t p (c 0) (c 0 .macKeys) (hl τ hτ) ch live x)
    simp only [MoulinMajority.cut, if_pos a.2] at e'
    rw [e', Pi.add_apply, Prod.fst_add, ofQ, add_zero, hlack, mul_zero, zero_sub]
  show ofCoords (fun a => (((sentAcc t i ch live x).body (total t p o)).sum (4 * live.idxOf τ + a)).1) = _
  simp only [e]
  exact congrArg Prod.fst (MacField.wide_narrow _)

omit H in
def msq (cc : Chal) (τ : ℕ) (o : OutputShares) (j : Fin (5 * 256)) : Fq := (o (.nonce τ) j).2 + scale cc (fun k => (o .key k).2) j
omit H in
theorem half_msq (cc : Chal) (τ : ℕ) (j : Fin (5 * 256)) : Half Prod.snd fun o : OutputShares => msq cc τ o j :=
  (Half.snd _ _).add (.ringMul _ (fun _ => .snd _ _) _ _)
omit H in
theorem lifted_at (cc : Chal) (τ : ℕ) (o : OutputShares) (k : Fin (5 * 256)) : (lifted cc τ o k).1 = ((msq cc τ o k).val : Fp) := by
  unfold lifted; simp only [ofP, nth, dif_pos k.2, msq, Fin.eta]
omit H in
theorem half_finsum {S : Type} [CommRing S] {π : Twin → S} {φ : OutputShares → S} (h : Half π φ) {ι : Type} (s : Finset ι) (w : ι → Twin)
    (v : ι → OutputShares) : φ (∑ i ∈ s, w i • v i) = ∑ i ∈ s, π (w i) * φ (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.at_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, h.1, h.2, ih]

theorem Honest.shut_val (ch : ℕ → Option Chal) (live : List ℕ) (hl : ∀ τ ∈ live, τ < t.attempts) (x y : Vals) (h : Party G) {τ : ℕ}
    (hτ : τ ∈ live) (hy : (MacField.element y (live.idxOf τ)).1 = -(MacField.wide (macOf t τ fun _ => c 0 .macKeys)).1) (k : Fin (5 * 256)) :
    ((((replied t p o h fun i K => ((sentShut t i ch live x y).body K).sum) (1280 * live.idxOf τ + k)).1.val : ℕ) : Fq) =
      msq ((ch τ).getD 0) τ (c 0) k := by
  set cc := (ch τ).getD 0
  have hk : (k : ℕ) < 1280 := k.2
  have one (i : Party G) (K : OutputShares) : (((sentShut t i ch live x y).body K).sum (1280 * live.idxOf τ + k)).1 =
      (lifted cc τ K k).1 + (shutter t live y K τ k).1 := by
    rw [sentShut_sum, Pi.add_apply, Prod.fst_add, rows_one (1280, 0) _ (idx_one hτ) hk, rows_one (1280, 0) _ (idx_one hτ) hk]
  have hsh : shutter t live y (total t p o) τ = ∑ i ∈ t.signers, shutter t live y (additiveShares t i (keeperKeep t p o i)) τ +
      shutter t live y (hubKeep t p o) τ := by
    let M : OutputShares →ₗ[Twin] Vals := IsLinearMap.mk' _ (lin_shutter t live y τ)
    show M (∑ i ∈ t.signers, _ + _) = ∑ i ∈ t.signers, M _ + M _
    rw [map_add, map_sum]
  have hz : (shutter t live y (total t p o) τ k).1 = 0 := by
    rw [shutter_congr t live y τ H.veiled]
    have e := congrArg (fun v : Vals => (v k).1) (fieldShut_veil t p (c 0) (c 0 .macKeys) (hl τ hτ) ch live y)
    simp only [MoulinMajority.cut, if_pos hk] at e
    rw [fieldShut_eq, lifted_zero _ τ ⟨rfl, rfl⟩, zero_add] at e
    rw [e]
    refine guarded_fst τ _ ?_ k
    rw [Prod.fst_add, hy, add_neg_cancel]
  have hhub : (lifted cc τ (hubKeep t p o) k).1 = 0 := by
    rw [lifted_zero _ τ ⟨if_neg nofun, if_neg nofun⟩]; rfl
  have hkeep (i : Party G) : msq cc τ (additiveShares t i (keeperKeep t p o i)) k = (weightIn t.signers i).2 * msq cc τ (o i) k := by
    rw [← (half_msq cc τ k).2]
    simp only [msq, additiveShares, keeperKeep, if_neg (show Output.nonce τ ≠ .part from nofun), if_neg (show Output.key ≠ .part from nofun),
      update_of_ne (show Output.nonce τ ≠ .part from nofun), update_of_ne (show Output.key ≠ .part from nofun), Pi.smul_apply]
  have hsum : (((replied t p o h fun i K => ((sentShut t i ch live x y).body K).sum) (1280 * live.idxOf τ + k)).1) =
      ∑ i ∈ t.signers, (((weightIn t.signers i).2 * msq cc τ (o i) k).val : Fp) := by
    have hsh' : ∑ i ∈ t.signers, (shutter t live y (additiveShares t i (keeperKeep t p o i)) τ k).1 +
        (shutter t live y (hubKeep t p o) τ k).1 = 0 := by
      rw [← hz, hsh, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum]
    simp only [replied, Pi.add_apply, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, one, sum_add_distrib, hhub, zero_add]
    rw [add_assoc, hsh', add_zero]
    exact sum_congr rfl fun i _ => by rw [lifted_at, hkeep]
  have hbound : ∑ i ∈ t.signers, ((weightIn t.signers i).2 * msq cc τ (o i) k).val < Moulin.P := by
    have h1 := sum_le_card_nsmul t.signers (fun i => ((weightIn t.signers i).2 * msq cc τ (o i) k).val) q
      fun i _ => (ZMod.val_lt _).le
    have h2 := Task.keepers_le H.ok H.task
    simp only [smul_eq_mul] at h1
    calc _ ≤ #t.signers * q := h1
      _ ≤ 128 * q := Nat.mul_le_mul_right _ h2
      _ < _ := by norm_num [q, Moulin.P]
  rw [hsum, ← Nat.cast_sum, ZMod.val_natCast, Nat.mod_eq_of_lt hbound, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]
  rw [← half_finsum (half_msq cc τ k)]
  have e : msq cc τ (∑ i ∈ t.signers, weightIn t.signers i • o i) k = msq cc τ (total t p o) k := by
    simp only [msq, total_off (show Output.nonce τ ≠ .part from nofun), total_off (show Output.key ≠ .part from nofun), Finset.sum_apply,
      Pi.smul_apply]
  rw [e]
  simp only [msq, H.read (.inr (.inr ⟨τ, .inl rfl⟩)), H.read (.inr (.inl rfl))]
end MoulinHelped.Fast.Witness
