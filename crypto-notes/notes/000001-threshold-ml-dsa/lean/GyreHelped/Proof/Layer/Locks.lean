import GyreHelped.Proof.Layer.Lin
import GyreHelped.Proof.Layer.Shamir
/-! # Packed digits, and the sums of the rounds

Packed digits give the high bits back. The parts that the honest signers send in a round, before their pads, sum to the
true value less what the corrupt signers and the coordinator hold. In round 3 the lock of an honest holder sums to its seed
plus `⟨Kᵢ, V(c) - V*⟩`, and the lock of a corrupt holder to `⟨Kᵢ, V(c) - P(c)⟩`, less those parts. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Finset Function Common

/-! ## Packed digits -/

theorem digit_of_sum (m : Fin 5 → ℕ) (hm : ∀ i, m i < 16) (r : Fin 5) :
    (∑ i : Fin 5, 16 ^ (i : ℕ) * m i) / 16 ^ (r : ℕ) % 16 = m r := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  rw [Fin.sum_univ_five]
  fin_cases r <;> simp <;> omega
theorem sum_digits_lt (m : Fin 5 → ℕ) (hm : ∀ i, m i < 16) : ∑ i : Fin 5, 16 ^ (i : ℕ) * m i < q := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
  rw [Fin.sum_univ_five]
  simp [q]; omega
/-- Packed digits of residues modulo 16 give each residue back. -/
theorem unpack_packE (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) (h : k.val / 5 < 308) :
    (((packE (fun k => ((a k).val : Fq)) ⟨k.val / 5, h⟩).val / 16 ^ (k.val % 5) : ℕ) : ZMod 16) = a k := by
  let m : Fin 5 → ℕ := fun i => if h : 5 * (k.val / 5) + i.val < 6 * 256 then (a ⟨5 * (k.val / 5) + i.val, h⟩).val else 0
  have hm (i : Fin 5) : m i < 16 := by
    simp only [m]; split_ifs
    exacts [ZMod.val_lt _, by norm_num]
  have e : packE (fun k => ((a k).val : Fq)) ⟨k.val / 5, h⟩ = ((∑ i : Fin 5, 16 ^ (i : ℕ) * m i : ℕ) : Fq) := by
    simp only [packE, m, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hr : k.val % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hk : 5 * (k.val / 5) + k.val % 5 = k.val := Nat.div_add_mod _ _
  have em : m ⟨k.val % 5, hr⟩ = (a k).val := by
    simp only [m, hk, k.2, dite_true]
  rw [e, ZMod.val_cast_of_lt (sum_digits_lt m hm), ← ZMod.natCast_mod, digit_of_sum m hm ⟨k.val % 5, hr⟩, em,
    ZMod.natCast_zmod_val]
/-- The packed digits of `w₁` give `w₁` back. -/
theorem highOfPacked_packE (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : highOfPacked d (packE (digits d w1)) = w1 := by
  funext k
  have := unpack_packE (fun k => -(((d k).val : ZMod 16)) - w1 k) k (by have := k.2; omega)
  simp only [highOfPacked]
  erw [this]
  abel

/-! ## The sums of the rounds -/

variable (L : LockField) {N : ℕ}
/-- **Round 2.** The honest parts sum to `(ψ(c), ψ'(c) + 16 c t)` less the corrupt signers' key parts and the named shares
`(a, b)`. -/
theorem round2_sum {S C : Finset (Fin N)} (A : Mat) (s : Pair) (c : Fin 256 → ℤ) {share : Fin N → Share L N}
    {key : Fin N → KeyShare L N} {xi a : Vec 5 Fq} {x b : Vec 6 Fq}
    (hkey : ∑ j ∈ S, weight S j • (key j).1 = modq s.1) (h1 : ∑ j ∈ S \ C, (share j).1 = xi - a)
    (h2 : ∑ j ∈ S \ C, (share j).2.1 = x - b) :
    ∑ j ∈ S \ C, (((share j).1 + 8 • scale c (weight S j • (key j).1),
        (share j).2.1 + 16 • A.app (scale c (weight S j • (key j).1))) : Vec 5 Fq × Vec 6 Fq) =
      (xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2) + 16 • scale c (image A s)) -
        ∑ i ∈ S ∩ C, ((8 • scale c (weight S i • (key i).1), 16 • A.app (scale c (weight S i • (key i).1))) :
          Vec 5 Fq × Vec 6 Fq) - (a, b) := by
  have hk : ∑ j ∈ S \ C, keyAt A c (weight S j • (key j).1) =
      keyAt A c (modq s.1) - ∑ j ∈ S ∩ C, keyAt A c (weight S j • (key j).1) := by
    rw [eq_sub_iff_add_eq', sum_inter_add_sum_sdiff, ← map_sum, hkey]
  have hs : ∑ j ∈ S \ C, (((share j).1, (share j).2.1) : Vec 5 Fq × Vec 6 Fq) = (xi, x) - (a, b) := by
    rw [Prod.mk_sub_mk, ← h1, ← h2]; exact Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)
  calc _ = ∑ j ∈ S \ C, ((((share j).1, (share j).2.1) : Vec 5 Fq × Vec 6 Fq) + keyAt A c (weight S j • (key j).1)) := rfl
    _ = (xi, x) + keyAt A c (modq s.1) - ∑ j ∈ S ∩ C, keyAt A c (weight S j • (key j).1) - (a, b) := by
        rw [sum_add_distrib, hs, hk]; abel
    _ = _ := by rw [round2_eq]; rfl

/-- The parts of lock `i` that a set `P` of signers sends: their tag shares, their weighted shares of `σᵢ`, and the seed
term of `i` if `i` is among them. -/
theorem sum_lockOf {S P : Finset (Fin N)} (share : Fin N → Share L N) (key : Fin N → KeyShare L N)
    (K : Fin N → Fin L.ℓ → L.F) (g : Fin N → L.F) (c : Fin 256 → ℤ) (t : Vec 6 Fq) (v : Fin L.ℓ → L.F) {i : Fin N}
    (hi : i ∈ S) : ∑ j ∈ P, lockOf L S j (share j) (key j) (K j) (g j) c t v i =
      ∑ j ∈ P, (share j).2.2.2.2 i + ∑ j ∈ P, ∑ k, c k • (weight S j • (key j).2 i k) +
        if i ∈ P then g i + dot L (K i) (pubPart L c t - v) else 0 := by
  simp only [lockOf, if_pos hi, sum_add_distrib, sum_ite_eq]
/-- Weighted shares of `σᵢ` over all signers give `∑ₖ cₖ σᵢₖ`. -/
theorem sum_weight_sigma {S : Finset (Fin N)} {key : Fin N → KeyShare L N} {σ : Fin 256 → L.F} {i : Fin N}
    (hkey : ∀ k, ∑ j ∈ S, weight S j • (key j).2 i k = σ k) (c : Fin 256 → ℤ) :
    ∑ j ∈ S, ∑ k, c k • (weight S j • (key j).2 i k) = ∑ k, c k • σ k := by
  rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← Finset.smul_sum, hkey]
/-- **Round 3.** The honest parts of lock `i` sum to `gᵢ + ⟨Kᵢ, V(c) - v⟩` for an honest `i`, and to `⟨Kᵢ, V(c) - P(c)⟩`
for a corrupt one, less the corrupt signers' weighted shares of `σᵢ` and the named tag shares `b`. -/
theorem lock_sum_honest {S C : Finset (Fin N)} (A : Mat) (s : Pair) {share : Fin N → Share L N}
    {key : Fin N → KeyShare L N} (K : Fin N → Fin L.ℓ → L.F) (g : Fin N → L.F) (c : Fin 256 → ℤ) (v : Fin L.ℓ → L.F)
    {E : Fin 308 → Fq} {xi : Vec 5 Fq} {x : Vec 6 Fq} {b : Fin N → L.F}
    (hkey : ∀ i ∈ S, ∀ k, ∑ j ∈ S, weight S j • (key j).2 i k = sigma L A s (K i) k)
    (htag : ∀ i ∈ S, ∑ j ∈ S \ C, (share j).2.2.2.2 i = dot L (K i) (L.pack (E, xi, x)) - b i) :
    ∑ j ∈ S \ C, lockOf L S j (share j) (key j) (K j) (g j) c (image A s) v = fun i =>
      let Vc := L.pack (E, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2))
      let known := (∑ j ∈ S ∩ C, ∑ k, c k • (weight S j • (key j).2 i k)) + b i
      if i ∈ S then (if i ∈ C then dot L (K i) (Vc - pubPart L c (image A s)) - known
        else g i + dot L (K i) (Vc - v) - known) else 0 := by
  funext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ S
  swap
  · simp [lockOf, hi]
  have hσ : ∑ j ∈ S \ C, ∑ k, c k • (weight S j • (key j).2 i k) =
      ∑ k, c k • sigma L A s (K i) k - ∑ j ∈ S ∩ C, ∑ k, c k • (weight S j • (key j).2 i k) := by
    rw [eq_sub_iff_add_eq', sum_inter_add_sum_sdiff, sum_weight_sigma L (hkey i hi)]
  have ht := tag_add_sigma L A s (K i) c E xi x
  rw [sum_lockOf L share key K g c _ v hi, htag i hi, hσ]
  simp only [mem_sdiff, hi, true_and, if_true]
  by_cases hC : i ∈ C
  · simp only [hC, not_true, if_false, if_true, ← ht]; abel
  · simp only [hC, not_false_iff, if_true, if_false, dot_sub] at ht ⊢
    linear_combination ht

/-- The game's key shares meet the Lagrange condition on `s₁`. -/
theorem game_key_fst {k : ℕ} (hN : N < q) {S : Finset (Fin N)} (hS : #S = k + 1) (s₁ : Vec 5 Fq)
    (σ : Fin N → Fin 256 → L.F) (c1 : Fin k → Vec 5 Fq) (cσ : Fin N → Fin k → Fin 256 → L.F) :
    ∑ j ∈ S, weight S j • (keyShares L s₁ σ c1 cσ j).1 = s₁ := lagrange hN hS s₁ c1
/-- The game's key shares meet the Lagrange condition on each `σᵢ`. -/
theorem game_key_snd {k : ℕ} (hN : N < q) {S : Finset (Fin N)} (hS : #S = k + 1) (s₁ : Vec 5 Fq)
    (σ : Fin N → Fin 256 → L.F) (c1 : Fin k → Vec 5 Fq) (cσ : Fin N → Fin k → Fin 256 → L.F) (i : Fin N) (a : Fin 256) :
    ∑ j ∈ S, weight S j • (keyShares L s₁ σ c1 cσ j).2 i a = σ i a := by
  have := congrFun (lagrange hN hS (σ i) (cσ i)) a
  rwa [Finset.sum_apply] at this

/-- **The locks sum as they should.** -/
theorem lockSum : LockSum := by
  intro L N T A s K S xi x E share coord c1 cσ c v g hN hS htag key i hi
  have hS' : #S = T - 1 + 1 := by have := card_pos.2 ⟨i, hi⟩; omega
  have h := congrFun (lock_sum_honest L (S := S) (C := ∅) A s (share := share) (key := key) K g c v (E := E) (xi := xi)
    (x := x) (b := coord.2.2.2.2) (fun i _ a => game_key_snd L hN hS' (modq s.1) (fun i => sigma L A s (K i)) c1 cσ i a)
    fun i hi => by rw [sdiff_empty, ← htag i hi, add_sub_cancel_right]) i
  rw [Finset.sum_apply, sdiff_empty] at h
  rw [h]
  simp [hi]

end GyreHelped.Layer
