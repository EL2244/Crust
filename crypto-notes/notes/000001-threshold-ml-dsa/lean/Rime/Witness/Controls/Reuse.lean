import Rime.Witness.Controls.ReuseStatement
import Rime.Witness.Honest.Step
import Rime.Witness.Honest.Sum
import Rime.Witness.Live.SignFlip
/-! # Rime: two answers on one nonce give the key, the theorem -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Reuse
open Classical Finset Function Shared.Games Common Common.Slots Rime.Witness.Honest.Meet
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Shared.Games.Roster.Core.Wit (path_iff)
attribute [local irreducible] keyCheck gaussianSample cells choose admissible accept
theorem rt_ne (m) : rt m ≠ 0 := fun e => by have := rt_pow m; rw [e] at this; simp at this
theorem columns (k l : Fin 256) : ∑ m, rt m ^ k.val * (rt m)⁻¹ ^ l.val = if k = l then 256 else 0 := by
  have z : (1753 : Fq) ≠ 0 := by decide +kernel
  split
  · next e => subst e; simp only [← mul_pow, mul_inv_cancel₀ (rt_ne _), one_pow]; simp
  next ne =>
  let x : Fq := 1753 ^ k.val * 1753⁻¹ ^ l.val
  have e (m : Fin 256) : rt m ^ k.val * (rt m)⁻¹ ^ l.val = x * (x ^ 2) ^ m.val := by
    simp only [rt, x, ← inv_pow, mul_pow, ← pow_mul]; ring
  have one : (x ^ 2) ^ 256 = 1 := by
    have a : (1753 : Fq) ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, zeta_pow]; simp
    rw [← pow_mul, show 2 * 256 = 512 from rfl, mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val, mul_comm l.val, pow_mul, pow_mul, inv_pow, a]; simp
  have apart : x ^ 2 ≠ 1 := fun h => by
    have hp : IsPrimitiveRoot (1753 : Fq) 512 := zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq)
    refine ne (Fin.ext ?_)
    have := hp.pow_inj (i := k.val * 2) (j := l.val * 2) (by omega) (by omega) (by
      rw [mul_pow, ← pow_mul, ← pow_mul, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ z)] at h; exact h)
    omega
  simp only [e, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun m => (x ^ 2) ^ m), geom_sum_eq apart, one]; simp
theorem back (a : Fin 256 → Fq) (l : Fin 256) : (256 : Fq)⁻¹ * ∑ m, ev (rt m) a * (rt m)⁻¹ ^ l.val = a l := by
  have z : (256 : Fq) ≠ 0 := by decide +kernel
  simp only [ev, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, columns, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ z, mul_one]
theorem divides {c c' : Challenge} (h : Apart c c') (s : Vec 5 Fq) : divide c c' (scale c s - scale c' s) = s := by
  funext p
  have e (m) : ev (rt m) (elt (scale c s - scale c' s) p.divNat) = ev (rt m) (fun k => ((c k - c' k : ℤ) : Fq)) * ev (rt m) (elt s p.divNat) := by
    have one (d : Challenge) : ev (rt m) (elt (scale d s) p.divNat) = ev (rt m) (fun k => (d k : Fq)) * ev (rt m) (elt s p.divNat) := by
      rw [← ev_ringMul (rt_pow m)]
      generalize p.divNat = j
      exact congrArg (ev (rt m)) (funext fun k => by simp only [elt, scale, divNat_pair, modNat_pair])
    rw [show elt (scale c s - scale c' s) p.divNat = elt (scale c s) p.divNat - elt (scale c' s) p.divNat from rfl, ev_sub, one, one, ← sub_mul, ← ev_sub]
    congr 2; funext k; simp
  simp only [divide, e, mul_div_cancel_left₀ _ (h _), back]
  simp only [elt, pair_div_mod]
theorem key : Key := by
  intro ρ hρ W τ g E a S ag i hi v k X X' c c' z z' h h' ap
  have read {X c z} (h : Answers τ (a i) S v k X c z) := ev_share (τ := τ) (a := a i) (S := S) (v := v) (X := X) (k := k) (c := c) (z := z)
    ((sure (nd_share S v X k c)).1 ((path_hand τ (a i)).1 (path_iff.2 h))).symm
  have m (lab) : masksAt (a i) S lab = known a i S lab := by
    rw [masksAt, known, (ag.2 i).1, ← sum_subset (subset_univ (S.1.erase i)) fun j _ n => by simp only [if_neg n, neg_zero, ite_self]]
    exact sum_congr rfl fun j hj => by simp only [if_pos hj, (ag.2 i).2.2 j (mem_erase.1 hj).1]
  rw [read h, read h', m, m, add_sub_cancel_right, add_sub_cancel_right, add_sub_add_left_eq_sub, divides ap, (ag.2 i).1,
    add_sum_erase _ (fun j => (ρ.L : Fq)⁻¹ • modq (shareOf (a j).E j S).1) hi]
  exact (shares hρ S E (fun i => (a i).E) fun i => (ag.2 i).2.1).symm
def horner (x : ℕ) : ℕ := (List.finRange 256).foldr (fun k s => ((Live.fineBall k % q).toNat + x * s) % q) 0
theorem horner_eq (x : Fq) (f : Fin 256 → ℤ) : ∀ l : List (Fin 256), ((l.foldr (fun k s => ((f k % q).toNat + x.val * s) % q) 0 : ℕ) : Fq) =
    l.foldr (fun k s => (f k : Fq) + x * s) 0
  | [] => Nat.cast_zero
  | k :: l => by
    have : (((f k % q).toNat : ℕ) : Fq) = f k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), ZMod.intCast_mod]
    rw [List.foldr_cons, List.foldr_cons, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, horner_eq x f l, ZMod.natCast_zmod_val, this]
theorem fold_sum (x : Fq) : ∀ (n : ℕ) (a : Fin n → Fq), (List.finRange n).foldr (fun k s => a k + x * s) 0 = ∑ k, a k * x ^ k.val
  | 0, _ => rfl
  | n + 1, a => by
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map, fold_sum x n fun k => a k.succ, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    exact congrArg _ (sum_congr rfl fun k _ => by ring)
theorem fine_unit (m) : ev (rt m) (fun k => (Live.fineBall k : Fq)) ≠ 0 := by
  have all : ∀ m : Fin 256, horner (1753 ^ (2 * m.val + 1) % q) % q ≠ 0 := by decide +kernel
  have v : (rt m).val = 1753 ^ (2 * m.val + 1) % q := by
    rw [rt, show (1753 : Fq) = ((1753 : ℕ) : Fq) from rfl, ← Nat.cast_pow, ZMod.val_natCast]
  rw [ev, ← fold_sum, ← horner_eq, v]
  exact fun e => all m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e))
theorem met : Met := by
  refine ⟨Live.Sign.ballOf 1, Live.Sign.ballOf 2, Live.Sign.chal_admissible 1, Live.Sign.chal_admissible 2, fun m e => fine_unit m ?_⟩
  have two : (2 : Fq) ≠ 0 := by decide +kernel
  simp only [Live.Sign.ballOf, if_true, Live.Sign.ball_flip, show (1 : Fin 256) ≠ 2 by decide, if_false, Live.fine, Live.fine_ball] at e
  refine (mul_eq_zero.1 (Eq.trans ?_ e)).resolve_left two
  simp only [ev, mul_sum]
  exact sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; push_cast; ring
/-- Two answers on one nonce give the key, and the premise on the challenges can hold. -/
theorem twoAnswers : Key ∧ Met := ⟨key, met⟩
end Rime.Witness.Controls.Reuse
