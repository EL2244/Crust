import Refine.NilasRoot.Statement.StockRoot
import Refine.NilasRoot.Proof.Game.Top
import Common.Ladder.Proof.RulesTop
/-! # The root's term on the code, under one stock signer: the proof -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (within_iff ends_of_all leaves_true toRoot stockRoot)

theorem stockRoot_of (hr : SecureRules) (hj : JoinCosts) : StockRoot := by
  intro Y L F C W n N U w qI A v ok nd hA hv hI hV J D test v' x
  let Z₀ : _root_.NilasRoot.Oracles := ⟨Empty, fun _ => Unit, nofun⟩
  have : ∀ z, Countable (Z₀.V z) := fun _ => inferInstanceAs (Countable Unit)
  have wt := (_root_.NilasRoot.Main.underStock Z₀ L).2
  obtain ⟨b, s⟩ := hr Y Z₀ _ F C W n N U w _ qI A v ok nd hA hv hI hV wt
  obtain ⟨-, costs, sends⟩ := hj Y Z₀ _ F C W n nd
  have hN : Sends Sum.isLeft D N := sends A N qI hV fun i => (hA i).1
  obtain ⟨I, f₀, h₀⟩ := wt
  simp only [within_iff] at f₀ h₀
  have g := ((_root_.NilasRoot.Main.passes J _ Prod.fst (fun o _ => o.2) D _ _ _ N (costs false false _ qI hI
    ⟨I, within_iff.2 f₀.weak, fun x s j => within_iff.2 (h₀ x s j).weak⟩) hN).2 _ b).1
  have m : Sends Sum.isLeft ((toRoot J Prod.fst).run D) N := fun i => by
    have c := (_root_.NilasRoot.Main.counts J _ Prod.fst (fun o _ => o.2) D false).2.1 (fun _ => true) N (fun j =>
      within_iff.2 (ends_of_all ((moves_toJoin (C := C) (n := n) F W (hA j) hV).1.of_le
        (by rintro (_ | _ | _ | _) h <;> first | rfl | cases h)) (leaves_true _)).weak) i
    rw [show (fun x : (J.S.sum J.Z₀).Z ⊕ J.root.Q => !Sum.isLeft x) = Sum.elim (fun _ => false) fun _ => true from
      funext fun x => by cases x <;> rfl]
    exact (within_iff.1 c).calls
  have r : J.rootTerm D ≤ x := (_root_.NilasRoot.Main.stockBound Z₀ L N _ _ g).trans_eq (if_pos m)
  exact ⟨r, s.trans (add_le_add_left (ENNReal.ofReal_le_ofReal (add_le_add_left r _)) _)⟩
set_option exponentiation.threshold 1000 in
open Common.Ladder in
theorem counted_side (p : ℝ) (hp : 0 ≤ p) (k : ℕ) (hk : k ≤ 2 ^ 90) :
    stockBound (((Rules.counted (2 ^ 128)).under id ((1 + 128 * 36008) * (2 ^ 64 + 2))).under (max · 1) k).toGains
      1000 (2 ^ 64) p + 1 / 2 ^ 395 ≤ p + 1 / 2 ^ 256 := by
  have h : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  unfold stockBound
  generalize (1 : ℝ) / 2 ^ 6142 = ε at h h0
  simp only [Rules.under, Rules.counted, Gains.under, Gains.counted, id, max_self]
  push_cast
  have k1 : (k : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  generalize (k : ℝ) = x at k1 k0
  have xx : x * x ≤ 2 ^ 180 := (mul_le_mul k1 k1 k0 (by positivity)).trans (by norm_num)
  have xx0 : 0 ≤ x * x := by positivity
  have xe : x * ε ≤ 1 / 2 ^ 810 := (mul_le_mul k1 h h0 (by positivity)).trans (by norm_num)
  have xe0 : 0 ≤ x * ε := by positivity
  rw [grow_zero (p := p + _ + _) (by nlinarith), grow_zero (by nlinarith)]
  nlinarith
set_option exponentiation.threshold 1000 in
open Common.Ladder in
theorem stockRootSize : StockRootSize := by
  intro p hp
  refine ⟨fun n hn T hT => counted_side p hp _ (le_trans (b := ((128 + 1) * 36008 + 128 + 5 + (1 + 128 * 36008)) * (2 ^ 64 + 2))
    (Nat.mul_le_mul_right _ (by omega)) (by norm_num)), ?_⟩
  have h : (1 : ℝ) / 2 ^ 6142 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 6142 := by positivity
  dsimp only
  unfold stockBound
  generalize (1 : ℝ) / 2 ^ 6142 = ε at h h0
  simp only [Rules.under, Rules.quantum, Gains.under, Gains.quantum, id, max_self]
  push_cast
  refine le_trans (b := (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 208 + 1 / 2 ^ 395) (add_le_add_left ?_ _) (by norm_num [add_assoc])
  refine grow_twice hp (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · rw [max_eq_left (by norm_num)]
    generalize hs : √_ = s
    have s1 : s ≤ 14143 / 10000 * (2 ^ 100 + 2 ^ 64) := hs ▸ Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have s0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
    refine (add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left s1 zero_le_two) _) 2) (by positivity)) _).trans (by norm_num)
  · rw [Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
  · rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num at h ⊢; linarith
  · norm_num at h ⊢; linarith
end Refine.NilasRoot.Code
