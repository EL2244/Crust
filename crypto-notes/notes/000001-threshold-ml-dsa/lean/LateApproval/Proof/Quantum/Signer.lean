import LateApproval.Proof.Signer
import MoulinCores.Proof.Quantum.Gains

/-! # From the signer with rules to the bound, for any gains -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical MoulinTables
open MoulinCores (bits smoothFactor lifted)
open MoulinCores.Join MoulinCores.Gained

theorem signer_gains (S : Signer) (X : Sparing S) (excused : S.State → Bytes → High → Prop) (r : Row) {Q m : ℕ} (hQ : Q ≤ 2 ^ 65) (B : Forger S)
    {v : Gains} {y : ℝ} (key : S.key = ideal Stock.key) (fresh : Fresh S (caps m) (fun _ => True))
    (step : ∀ k x s, (S.step k x s).Calls (fun _ => true) 272) (step' : ∀ k x s, (X.step k x s).Calls (fun _ => true) 272)
    (fix : ∀ s o, (X.fix s o).Calls (fun _ => true) 272) (fit : ∀ (k : Key) x s, Spread k.1.2 → Only (caps m).Fit (X.step k.pub x s))
    (close : ∀ ball k, (GoodKey k → GoodBall k.2 ball) → Bounded (α := Prop × Bytes × High)
      ⟨_, detached S (caps m) ball k, (S.start, 0), fun r => r.1.1 ∧ S.valid r.2.1 ∧ ¬ excused r.2.1 r.1.2.1 r.1.2.2⟩
      ⟨_, spared (caps m) X ball k.pub, (X.start, 0, []), fun r => r.1.1 ∧ r.1.2 ∉ r.2.2.2⟩
      (chain (⟨smoothFactor ^ Q, 1, 0⟩ :: stages r ⟨Q, 32 * m + 1⟩)))
    (bounds : ((atLeast v (2 ^ 22 * (m + 1))).under (fun k => k) (544 * m + 0)).Bounds Sum.isLeft fun _ : Unit => B)
    (sends : Law.Calls (!Sum.isLeft ·) B (32 * m)) {x e : ℝ} (hx : x = v.freshX 1 (2 ^ 22 * (m + 1)) (512 * m + 16) (bits 500))
    (he : e = v.freshE 1 (2 ^ 22 * (m + 1)) (512 * m + 16) (bits 500)) (x0 : 0 ≤ x)
    (le : World.rom.nma65 true (toNmaStrict (caps m) X B) + bits 300 + v.collide 1 (2 ^ 22 * (m + 1)) (bits 512) + bits 512 ≤ y) :
    Pr (strictAll S (caps m) excused B) ≤ lifted (smoothFactor ^ (3 * Q) * Real.exp (Q * r.loss) *
      ((lifted y x e + 2 ^ 12 * (32 * m + 1) ^ 2 * bits 500) / (1 - most r)) ^ (1 - 1 / 256 : ℝ) + 2 * Q * bits r.farBits + (m + 1) * bits 333 + bits 300) x e := by
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt S (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts S _ _ B fresh).2 excused
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have b500 := bits_pos 500; have b340 := bits_pos 340; have b160 := bits_pos r.farBits; have b300 := bits_pos 300
  have r0 := rest_pos r; have r1 := most_pos r
  have l0 : 0 ≤ lifted y x e := sq_nonneg _
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 ^ 12 * (32 * m + 1) ^ 2 * bits 500 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have near := releasedBall S (caps m) X excused Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball) (fun k => Spread k.1.2)
    (⟨smoothFactor ^ Q, 1, 0⟩ :: stages r ⟨Q, 32 * m + 1⟩) (bits 300) (lifted y x e + most r * k) B _ (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) key close b300.le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using mostBalls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    b500.le step step' fix fit (fun _ => sends) bounds (by positivity) (by
      simp only [caps, Gains.under, atLeast]
      rw [max_eq_right (by omega), max_eq_right (by omega), ← hx, ← he, ← bits_ofNat 512]
      refine le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_left (Real.sqrt_le_sqrt ?_) _) 2) (le_add_of_nonneg_right (by positivity))
      have := unspread
      have : World.rom.nma65 true (toNmaStrict (caps m) X B) = World.rom.nma true Stock.key 55 (toNmaStrict ⟨512 * m + 16, 16, bits 500⟩ X B) := rfl
      linarith)
  rw [none, add_zero] at u
  refine u.trans ?_
  have z : 0 ≤ Pr (KeyOnly.strict S (caps m) excused B) := ENNReal.toReal_nonneg
  generalize Pr (KeyOnly.strict S (caps m) excused B) = G at near z
  simp only [Near, stages, chain, Real.rpow_one, add_zero, one_mul, caps, Gains.under, atLeast] at near
  rw [max_eq_right (by omega), ← hx, ← he] at near
  push_cast at near
  rw [← hk] at near ⊢
  rw [← Real.sq_sqrt z]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (add_le_add_left ?_ _) _)) _)) 2
  have E := Real.exp_pos (Q * r.loss)
  have w0 : 0 ≤ (lifted y x e + k) / (1 - most r) := by positivity
  have inner : 1 / (1 - most r) * (smoothFactor ^ Q * (lifted y x e + most r * k)) + k ≤ smoothFactor ^ Q * ((lifted y x e + k) / (1 - most r)) := by
    have : smoothFactor ^ Q * ((lifted y x e + k) / (1 - most r)) =
        1 / (1 - most r) * (smoothFactor ^ Q * (lifted y x e + most r * k)) + smoothFactor ^ Q * k := by field_simp; ring
    rw [this]
    exact add_le_add_right (le_mul_of_one_le_left k0.le s1) _
  have pw := (Real.rpow_le_rpow (by positivity) inner (show (0 : ℝ) ≤ 1 - 1 / 256 by norm_num)).trans (mul_rpow_le s1 w0 (by norm_num))
  have p0 := Real.rpow_nonneg w0 (1 - 1 / 256 : ℝ)
  have k4 : 2 * ((32 * (m : ℝ) + 1) * bits 340) ≤ (m + 1) * bits 333 := by
    have := bits_pos 333
    rw [show (340 : ℝ) = 333 + (7 : ℕ) by norm_num, bits_add]
    nlinarith [mul_nonneg hm this.le]
  generalize ((lifted y x e + k) / (1 - most r)) ^ (1 - 1 / 256 : ℝ) = w at pw p0 ⊢
  rw [mul_add, mul_add, show 3 * Q = Q + Q + Q by ring, pow_add, pow_add, mul_assoc 2]
  refine add_le_add (add_le_add ?_ (by gcongr)) (le_trans (by gcongr) k4)
  calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * r.loss) * (smoothFactor ^ Q * w)) := by gcongr
    _ ≤ smoothFactor ^ Q * (smoothFactor ^ Q * (Real.exp (Q * r.loss) * (smoothFactor ^ Q * w))) := le_mul_of_one_le_left (by positivity) s1
    _ = _ := by ring

end LateApproval
