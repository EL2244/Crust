import Nunatak.Proof.Protocol.Hosts
import Common.Tools.Ring
/-! # Linearity of the responses and the tags

The responses of the three pieces add up to the response of the attempt, and the tag that an honest prover sends, built
from true tags and key tags, is the tag that the verifier expects on the true value. -/
noncomputable section
namespace Nunatak.Protocol
open Classical Finset Function Common

section Scale
variable {n : ℕ} {S : Type} [CommRing S]
theorem zsmul_scale (m : ℤ) (c : Fin 256 → ℤ) (v : Vec n S) : scale (m • c) v = m • scale c v := by
  induction m using Int.induction_on with
  | zero => simp [zero_scale]
  | succ k ih => rw [add_smul, one_smul, add_scale, ih, add_smul, one_smul]
  | pred k ih => rw [sub_smul, one_smul, sub_scale, ih, sub_smul, one_smul]
theorem sum_scale {ι : Type} (I : Finset ι) (f : ι → Fin 256 → ℤ) (v : Vec n S) :
    scale (∑ i ∈ I, f i) v = ∑ i ∈ I, scale (f i) v := by
  induction I using Finset.induction_on with
  | empty => simp [zero_scale]
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_scale, ih]
theorem scale_eq_sum (c : Fin 256 → ℤ) (v : Vec n S) : scale c v = ∑ k, c k • scale (Pi.single k 1) v := by
  conv_lhs => rw [← Finset.univ_sum_single c]
  rw [sum_scale]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← zsmul_scale]
  congr 1
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [h]
end Scale

/-- `χ` as an additive map. -/
def chiHom (χ : Chi) : ModPair →+ Tag where
  toFun := applyChi χ
  map_zero' := by funext r; simp [applyChi]
  map_add' v w := by funext r; simp [applyChi, mul_add, Finset.sum_add_distrib]; ring
theorem applyChi_eq (χ : Chi) (v : ModPair) : applyChi χ v = chiHom χ v := rfl

theorem keyPart_add (c : Fin 256 → ℤ) (s s' : ModPair) : keyPart c (s + s') = keyPart c s + keyPart c s' := by
  simp only [keyPart, Prod.fst_add, Prod.snd_add, scale_add, smul_add, neg_add, Prod.mk_add_mk]
theorem keyPart_sum {ι : Type} (I : Finset ι) (c : Fin 256 → ℤ) (f : ι → ModPair) :
    keyPart c (∑ i ∈ I, f i) = ∑ i ∈ I, keyPart c (f i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, keyPart, Prod.fst_zero, Prod.snd_zero, scale_zero, smul_zero, neg_zero]; rfl
  | insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, keyPart_add, ih]
theorem keyPart_eq_sum (c : Fin 256 → ℤ) (s : ModPair) :
    keyPart c s = ∑ k, c k • keyPart (Pi.single k 1) s := by
  simp only [keyPart]
  rw [Prod.ext_iff]
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk]
  constructor
  · rw [scale_eq_sum c s.1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  · rw [scale_eq_sum c s.2, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_neg, smul_comm]

variable {M : EtaMac}

/-- **The honest prover's tag.** With true tags on the value `v` and true key tags on the piece `s'`, the tag that the
prover sends is the one that the verifier expects on `v + (8 c s₁, -16 c s₂)`. -/
theorem proverTag_eq (t : AttemptRec M) (c : Fin 256 → ℤ) (i : Signer) (v : ModPair) (η : Eta) (s' : ModPair)
    (ht : t.tag i = attemptTags (t.batch.key i).1 (t.key i) v η)
    (hk : t.batch.keyTag i = keyTags (t.batch.key i) s') :
    proverTag t c i = expectedTag t c i (v + keyPart c s') := by
  simp only [proverTag, expectedTag, ht, hk, attemptTags, keyTags, combine, applyChi_eq, map_add]
  rw [keyPart_eq_sum c s', map_sum]
  simp only [map_zsmul, smul_add, Finset.sum_add_distrib]
  have e : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  conv_rhs => rw [e, map_add]
  abel

/-- The value with the top bits and the low bits of `v` is `v`. -/
theorem joinBits_topBits (v : Vec 6 Fq) : joinBits (topBits v) (lowBits7 v) = v := by
  funext k
  have hv : (v k).val < 2 ^ 23 := lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)
  have h16 : (v k).val / 128 < 2 ^ 16 := by omega
  simp only [joinBits, topBits, lowBits7, Fin.val_ofNat, Nat.mod_eq_of_lt h16]
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- The pieces of the key, listed by letter, are the pieces listed by the party that lacks them. -/
theorem sum_keyPieceAt (piece : Party → ModPair) (roles : Roles) : ∑ K, keyPieceAt piece roles K = ∑ p, piece p :=
  Fintype.sum_equiv (Fin.revPerm.trans roles) _ _ fun _ => rfl

/-- The pieces that the game makes add up to the key. -/
theorem sum_update_piece (named : Party → ModPair) (p0 : Party) (key : ModPair) :
    ∑ p, update named p0 (key - ∑ p ∈ univ.erase p0, named p) p = key := by
  rw [← Finset.add_sum_erase _ _ (mem_univ p0), update_self]
  rw [Finset.sum_congr rfl fun p hp => update_of_ne (Finset.ne_of_mem_erase hp) _ _]
  abel

/-- The responses of the three pieces add up to `(ψ, ψ')` of the attempt. -/
theorem sum_responses (A : Mat) (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (c : Fin 256 → ℤ)
    (kp : Piece → ModPair) (s : Pair) (hk : ∑ K, kp K = (modq s.1, modq s.2)) :
    ∑ K, responsePiece A (gOf X) K (X K) (P K) c (kp K) =
      (psiOf X c s, psi'Of (x's A X (fun K => maskImage A (P K)) (fun K => dither'Of (P K))) c s) := by
  simp only [responsePiece, Finset.sum_add_distrib]
  rw [← keyPart_sum, hk]
  ext i
  · simp [psiOf, xi, keyPart, Prod.fst_sum, Finset.sum_apply, nsmul_eq_mul]
  · simp [psi'Of, xi', x's, keyPart, Prod.snd_sum, Finset.sum_apply, nsmul_eq_mul, sub_eq_add_neg]

/-- The three values, with the one of piece `J` found from the sum. -/
theorem complete_eq (J : Piece) (known f : Piece → ModPair) (sum : ModPair) (hs : sum = ∑ K, f K)
    (hk : ∀ K, K ≠ J → known K = f K) : complete J known sum = f := by
  funext K
  by_cases h : K = J
  · subst h
    simp only [complete, update_self, hs]
    rw [← Finset.add_sum_erase _ _ (mem_univ K), Finset.sum_congr rfl fun K' hK' => hk K' (Finset.ne_of_mem_erase hK')]
    abel
  · simp only [complete, update_of_ne h, hk K h]
end Nunatak.Protocol
