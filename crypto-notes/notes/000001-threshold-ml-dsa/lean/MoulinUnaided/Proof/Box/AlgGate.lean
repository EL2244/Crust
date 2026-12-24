import MoulinUnaided.Proof.Box.AlgRead
import MoulinUnaided.Proof.Box.AlgRingMul
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Alg
open Classical Finset Shared.Games
open Shared.Gauss (Chal times conj)

theorem sum_along (c : Chal) (f : Fin 256 → Fp) : ∑ k, along c k * ntt f k = ∑ i, (c i : Fp) * f i := by
  have e (k : Fin 256) : along c k = ∑ i, (c i : Fp) * ((256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * k.val + 1) * i.val)) := by
    simp only [along, ntt, smul_eq_mul, pow_mul _ (2 * _ + 1), slot_rev, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← congrFun (intt_ntt f) i]
  simp only [intt, smul_eq_mul, mul_sum, mul_assoc]
theorem slots_add (a b : Fp) (x y y' : Both Fp) : slots a b x (y + y') = slots a b x y + slots a b x y' := by
  funext k
  have e {n : ℕ} (v w : Vec n Fp) (j : Fin n) : poly (v + w) j = poly v j + poly w j := rfl
  simp only [slots_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, e, ntt_add, mul_add, sum_add_distrib]
  ring
theorem sum_part {n : ℕ} (w : Fin 256 → Fp) (a : Fp) (x y : Vec n Fp) :
    ∑ p, w p.modNat * a * turned (ntts y) p * ntts x p =
      ∑ k, w k * (a * ∑ j, ntt (poly x j) k * ntt (poly y j) k.rev) := by
  rw [sum_places, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [modNat_pair, turned_pair, poly_ntts, ntts, divNat_pair, mul_sum]
  exact sum_congr rfl fun j _ => by ring
theorem sum_low (f : Fin 256 → ℤ) :
    ∑ i : Fin 128, (if i.val = 0 then 1 else 2) * f (i.castLE (by decide)) = f 0 + 2 * sides f := by
  have e : sides f = ∑ i : Fin 127, f (i.succ.castLE (by decide)) := by
    refine (sum_bij (fun i _ => i.succ.castLE (by decide)) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun k hk => ?_)
      fun _ _ => rfl).symm
    · have := i.2
      simp only [mem_filter, mem_univ, true_and, Fin.val_castLE, Fin.val_succ]
      omega
    · exact Fin.succ_injective _ (Fin.castLE_injective _ h)
    · have := (mem_filter.1 hk).2
      exact ⟨⟨k.val - 1, by omega⟩, mem_univ _, Fin.ext (by simp only [Fin.val_castLE, Fin.val_succ]; omega)⟩
  rw [e, Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, if_false]
  rfl
theorem sum_onGram (r : Proof.Row) (c : Chal) (s : Pair) :
    ∑ i, onGram c i * (gram r s (i.castLE (by decide)) : ℤ) =
      -12 * ((times c (conj c) 0 * gram r s 0 + 2 * sides fun i => times c (conj c) i * gram r s i : ℤ) : Fp) := by
  rw [← sum_low fun i => times c (conj c) i * gram r s i, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [onGram]
  push_cast
  ring
theorem sum_cross (r : Proof.Row) (c : Chal) (x s : Pair) {m d : Both Fp} (h : m + d = modP s) :
    ∑ k, along c k * slots r.sc1 r.sc2 (modP x) m k + ∑ k, along c k * slots r.sc1 r.sc2 (modP x) d k =
      ((∑ i, c i * cross r x s i : ℤ) : Fp) := by
  have := pairs r.sc1 r.sc2 x s
  rw [Int.cast_natCast, Int.cast_natCast, ← h, slots_add] at this
  simp only [Int.cast_sum, Int.cast_mul, cross]
  rw [← sum_along, ← this]
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
theorem sum_masks {F : Type} [CommRing F] (a1 a2 a3 a4 a5 x1 x2 x3 x4 x5) :
    ∑ p : TestMask, Sum.elim (Sum.elim a1 a2) (Sum.elim a3 (Sum.elim a4 a5)) p *
      Sum.elim (Sum.elim x1 x2) (Sum.elim x3 (Sum.elim x4 x5)) p =
    ∑ p, a1 p * x1 p + ∑ p, a2 p * x2 p + (∑ p, a3 p * x3 p + (∑ p, a4 p * x4 p + (a5 () * x5 () : F))) := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
theorem sum_gate (r : Proof.Row) (c : Chal) (d : KeyVec Fp) (x : Both Fp) (u : Fin 256 → Fp) (gm : Fin 128 → Fp) (z : Fp) :
    ∑ p, testCo r c d p * tested x u gm z p = -12 * (∑ k, along c k * u k + ∑ k, along c k * slots r.sc1 r.sc2 x d.s k) +
      ∑ i, onGram c i * (r.sc1 : Fp) ^ 2 * gm i + z := by
  rw [testCo, tested, sum_masks, sum_part fun k => -12 * along c k, sum_part fun k => -12 * along c k]
  simp only [slots_apply, mul_add, sum_add_distrib, mul_assoc (-12 : Fp), ← mul_sum]
  ring
theorem gram_split (r : Proof.Row) (n : ℕ) (h : r.sc2 = n * r.sc1) (s : Pair) (k : Fin 256) :
    gram r s k = (r.sc1 : ℤ) ^ 2 * gram' r s k := by
  have e : gram r s k = (r.sc1 : ℤ) ^ 2 * paired 1 (n ^ 2) s s k := by simp only [gram, paired, h]; push_cast; ring
  by_cases h0 : r.sc1 = 0
  · simp [e, h0]
  · rw [gram', e, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (Int.natCast_ne_zero.2 h0))]
theorem _root_.MoulinUnaided.Box.gates : Gates := fun r c x s gn gr m d ⟨n, hn⟩ h => by
  have hs : m.s + d.s = modP s := by rw [← s_add, h, plain, s_of]
  have hg : m.gm + d.gm = fun i => ((gram' r s (i.castLE (by decide)) : ℤ) : Fp) := by rw [← gm_add, h, plain, gm_of]
  have h2 : ∑ i, onGram c i * (r.sc1 : Fp) ^ 2 * (m.gm i + d.gm i) = _ :=
    (sum_congr rfl fun i _ => by
      rw [show m.gm i + d.gm i = _ from congrFun hg i, mul_assoc, gram_split r n hn]; push_cast; rfl).trans
      (sum_onGram r c s)
  simp only [mul_add (onGram c _ * _), sum_add_distrib] at h2
  rw [gateOn, sum_gate, sum_cross r c x s hs, testAt, logRatio, add_assoc (∑ i, c i * cross r x s i), Int.cast_mul,
    Int.cast_add (∑ i, c i * cross r x s i), Int.cast_neg, Int.cast_ofNat]
  linear_combination h2
end MoulinUnaided.Box.Alg
