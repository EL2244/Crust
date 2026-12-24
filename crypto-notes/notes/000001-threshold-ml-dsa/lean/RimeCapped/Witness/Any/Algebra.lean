import RimeCapped.Witness.Any.Crew
import RimeCapped.Witness.Any.Shares
import RimeCapped.Witness.Algebra
/-! # The whole key, sums modulo 2^20, and the verifier's point -/
noncomputable section
namespace RimeCapped.Any.Wit
open Classical Finset Function Common Row
open RimeCapped.Wit (reached)
variable {G : Sharing} {η : ℕ}

/-! ## The whole key -/
/-- The sum of the roundings of all pieces. -/
def total (k : Key G) : Pair := ∑ U, nearest (k.piece U)
theorem total_fst (k : Key G) : (total k).1 = ∑ U, (nearest (k.piece U)).1 := Prod.fst_sum
theorem total_snd (k : Key G) : (total k).2 = ∑ U, (nearest (k.piece U)).2 := Prod.snd_sum
theorem image_zero (A : Mat) : image A 0 = 0 := by simp [Common.image, modq_zero, app_zero]
theorem image_total (a : Rho × Mat) (k : Key G) (s : Checks G) :
    image a.2 (nearest (k.piece G.C)) + others (a, k.shown, s) = image a.2 (total k) := by
  rw [total, image_sum, sum_shown k (fun _ x => image a.2 (nearest x)) (by rw [nearest_zero, image_zero]), if_pos (mem_univ _)]; rfl
/-- The answering shares of the signers, in the order of their places, sum to the first part of the key. -/
theorem answering_total (h : 1 ≤ G.ρ.T) (k : Key G) (S : Signers G) : ∑ n, k.answering (S.at n) S = (total k).1 := by
  rw [sum_at S fun i => k.answering i S, answering_sum k S h, total_fst]
theorem responses_total (h : 1 ≤ G.ρ.T) (k : Key G) (S : Signers G) (c : Challenge) (y : Fin G.ρ.T → Vec 5 ℤ) :
    ∑ n, (y n + scale c (k.answering (S.at n) S)) = ∑ n, y n + scale c (total k).1 := by
  rw [sum_add_distrib, ← scale_sum, answering_total h]
theorem size_pieces {n : ℕ} {f : PieceSet G → Fin n → ℤ} (h : ∀ U, size (f U) ≤ η) (s : Finset (PieceSet G)) :
    size (∑ U ∈ s, f U) ≤ G.N.choose (G.ρ.T - 1) * η :=
  (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun U _ => h U).trans (Nat.mul_le_mul_right _
    ((card_le_univ s).trans_eq ((Fintype.card_finset_len _).trans (by rw [Fintype.card_fin])))))
variable {k : Key G} (h : ∀ U, size (nearest (k.piece U)).1 ≤ η ∧ size (nearest (k.piece U)).2 ≤ η)
include h in
theorem size_answering (i : Party G) (S : Signers G) : size (k.answering i S) ≤ G.N.choose (G.ρ.T - 1) * η :=
  size_pieces (fun U => (h U).1) _
include h in
theorem size_total : size (total k).1 ≤ G.N.choose (G.ρ.T - 1) * η ∧ size (total k).2 ≤ G.N.choose (G.ρ.T - 1) * η :=
  ⟨total_fst k ▸ size_pieces (fun U => (h U).1) _, total_snd k ▸ size_pieces (fun U => (h U).2) _⟩

/-! ## Sums modulo 2^20 -/
theorem centre_cast {z : Vec 5 ℤ} (h : size z < 2 ^ 19) : (fun p => ((fun p => Int.cast (z p) : Masked) p).valMinAbs) = z := funext fun p => by
  have := (natAbs_le_size z p).trans_lt h
  exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by push_cast; omega, by push_cast; omega⟩
theorem size_centre_cast (z : Vec 5 ℤ) : size (fun p => ((fun p => Int.cast (z p) : Masked) p).valMinAbs) ≤ size z :=
  size_le_iff.2 fun p => (ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)).trans (natAbs_le_size z p)
theorem cast_sum {ι : Type} (s : Finset ι) (y : ι → Vec 5 ℤ) :
    ∑ n ∈ s, (fun p => Int.cast (y n p) : Masked) = fun p => Int.cast ((∑ n ∈ s, y n) p) := funext fun p => by
  simp only [Finset.sum_apply, Int.cast_sum]

/-! ## The verifier's point -/
theorem size_sum_const {n T g : ℕ} {y : Fin T → Fin n → ℤ} (hy : ∀ l, size (y l) ≤ g) : size (∑ l, y l) ≤ T * g :=
  (size_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun l _ => hy l).trans_eq (by simp))
/-- The sum of nonces plus c times a key part is short. -/
theorem size_response {n T g η' : ℕ} (o : Out) {y : Fin T → Vec n ℤ} {s : Vec n ℤ} (hy : ∀ l, size (y l) ≤ g) (hs : size s ≤ η') :
    size (∑ l, y l + scale (sampleInBall o) s) ≤ T * g + 49 * η' :=
  (size_add_le _ _).trans (add_le_add (size_sum_const hy) (size_scale_challenge_int o hs))
theorem reached_total {T : ℕ} (b : Rho × Mat) (c : Challenge) (u : Vec 5 ℤ) (y : Fin T → Pair) (s : Pair) :
    reached (.of b (image b.2 s)) c (u + (∑ n, (y n).1 + scale c s.1)) = b.2.app (modq u) + ∑ n, image b.2 (y n) -
      modq (∑ n, (y n).2 + scale c s.2) + scale c (modq (Common.low (image b.2 s))) := by
  simp only [reached, PK.of]
  rw [verifier_point, add_left_inj]
  simp only [Common.image, modq_add, modq_sum, modq_scale, app_add, app_sum, app_scale, scale_add, sum_add_distrib]
  abel
/-- If a lies within δ of the offset's image plus all refined points, it lies near the verifier's point. -/
theorem gap_total {T g η' δ : ℕ} (b : Rho × Mat) (o : Out) (u : Vec 5 ℤ) {y : Fin T → Pair} {s : Pair} {a : Vec 6 Fq}
    (ha : size (centred (a - (b.2.app (modq u) + ∑ n, image b.2 (y n)))) ≤ δ) (hy : ∀ n, size (y n).2 ≤ g) (hs : size s.2 ≤ η') :
    size (centred (a - reached (.of b (image b.2 s)) (sampleInBall o) (u + (∑ n, (y n).1 + scale (sampleInBall o) s.1)))) ≤
      δ + T * g + 49 * η' + 200704 := by
  rw [reached_total, ← sub_sub, ← sub_add, add_assoc δ]
  exact (size_sub _ _).trans (add_le_add ((size_add _ _).trans (add_le_add ha
    ((size_centred_modq _).trans (size_response o hy hs)))) (size_challenge_low o _))
end RimeCapped.Any.Wit
