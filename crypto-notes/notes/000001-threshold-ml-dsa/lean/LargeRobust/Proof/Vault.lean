import LargeFew.Proof.Ideal.Vault

/-! # The theorem for large groups for any program that keeps the rules, where a guess of a coin is paid for each call of H₊ -/
noncomputable section
namespace LargeRobust.Below
open Common Common.KeyOnly Function Classical LargeFew LargeFew.Ideal
open MoulinCores (bits Good GoodMatrices smoothFactor)
open MoulinTables (Name Counts GoodKey GoodBall Row KeyTest Spread MostSpread)
open scoped ENNReal

section
open LargeTables.Signer (Keeps ruled)
open LargeTables.Signer.Ruled
variable {p : LargeTables.Profile} {g : Bytes → Out} {key : Key} {N : Counts}
def isPlus : Bytes ⊕ LargeTables.Ask p → Bool | .inr (.plus ..) => true | _ => false
variable (c : LargeTables.Code p ((Bytes × Sig) × Prop))
theorem one_plus (x : Bytes ⊕ LargeTables.Ask p) : ∃ e : List (Guess p), e.length ≤ (isPlus x).toNat ∧
    Only (On e) ((·, ()) <$> call (R := Two (fun _ => Out) LargeTables.Ask.Reply) x) := by
  rcases x with x | x
  · exact ⟨[], Nat.zero_le _, only_map _ (only_call trivial)⟩
  cases x with
  | plus κ l i => exact ⟨[(κ, l)], le_rfl, only_map _ (only_call (List.mem_singleton_self _))⟩
  | _ => exact ⟨[], Nat.zero_le _, only_map _ (only_call trivial)⟩
theorem good_le {n n' : ℕ} (good : GoodKey key) (keep : Keeps N.tries g key.pub c {}) (tells : Tells c False [])
    (hc : Law.Calls (!Sum.isLeft ·) c n) (room : n < N.calls) (hp : Law.Calls isPlus c n') :
    mean (lawWith (withHash g (LargeTables.Vault.answer key)) c {}) (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2)) ≤
    mean (lawWith (withHash g (signer g key N)) c (some ({}, {}), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ r.1.1.1 ∉ r.2.2)) + n' * (1 / Fintype.card p.Toss) := by
  have hit := hit_le (g := g) (key := key) (N := N) (σ := Unit) (fun x s => (·, s) <$> call (R := Two (fun _ => Out) LargeTables.Ask.Reply) x) isPlus
    (fun x _ => one_plus x) hp ()
  rw [serve_alone, mean_lawWith_map] at hit
  refine (real_le (N := N) (fun r : (Bytes × Sig) × Prop => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2)) _ {} default n keep hc
    ((zero_add n).trans_lt room) id).trans ?_
  refine le_trans ?_ (add_le_add ((eager_le good (fun (r : (Bytes × Sig) × Prop) s l => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ s.keyed ∧ r.1.1 ∉ l)) _ {} default
    (fun e => e.elim id id) (Nat.zero_le _)).trans (mean_mono _ fun r _ => ?_)) hit)
  · rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    have a := told_run tells ({}, default) False.elim nofun r hr
    by_cases lost : r.2.1.lost
    · rw [if_pos lost]; exact zero_le
    by_cases hit : r.2.1.hit
    · rw [if_neg lost, ind_pos hit]; exact (ind_le_one _).trans le_add_self
    · rw [if_neg lost, if_neg (not_or.2 ⟨lost, hit⟩)]
      exact (ind_mono fun w => ⟨w.1, (a w.2).1.resolve_left lost, (a w.2).2⟩).trans le_self_add
  · cases e : r.2.1 with
    | none => exact zero_le
    | some t => exact ind_mono fun w => ⟨w.1, ⟨t, rfl, w.2.1⟩, w.2.2⟩

theorem ruled_le (spread : MostSpread) (hm : GoodMatrices) (Q m n : ℕ) (keep : ∀ H k, Keeps Q H k c {}) (tells : Tells c False [])
    (asks : Law.Calls (!Sum.isLeft ·) c (32 * m)) (hp : Law.Calls isPlus c n) : let N : Counts := ⟨Q, 32 * m + 1⟩
    Pr (flagged c) ≤ bits 217 + bits 300 + n * p.luck + Pr (gameAll (ruled p N) N.caps (Prod.fst <$> c)) := by
  intro N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices hm) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact spread
  have := Whole.lift (fun _ : Bytes => unif Out) (flagged c) (gameAll (ruled p N) N.caps (Prod.fst <$> c)) (pure False) (pure False) 1
    ((n : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_flagged, Ideal.fixed_gameAll, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · exact good_le (N := N) c ⟨good.1, good.2, short.1, short.2, t⟩ (keep g key.pub) tells asks (Nat.lt_succ_self _) hp
      · exact (mean_le _ fun r hr => (ind_neg fun w => never_flagged t tells id _ r hr w.2).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
  have b := MoulinCores.Join.bits_pos 300
  have c : (0 : ℝ) < Fintype.card p.Toss := Nat.cast_pos.2 Fintype.card_pos
  have e : (n : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300)) = .ofReal (bits 217 + bits 300 + n * p.luck) := by
    rw [MoulinCores.Join.bits_ofNat 217, LargeTables.Profile.luck, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) b.le, ENNReal.ofReal_mul (by positivity), add_comm]
    simp only [one_div, ENNReal.ofReal_inv_of_pos c, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 217 by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [e] at this
  rw [add_comm]
  have b' := MoulinCores.Join.bits_pos 217
  have l : 0 ≤ p.luck := by rw [LargeTables.Profile.luck]; positivity
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this

end
open Finset MoulinCores.Join LargeTables.Signer
open LargeTables (loss)
open LargeTables.Signer.Join (stages stages_ok)
theorem vault_le (p : LargeTables.Profile) (Q : ℕ) (c : LargeTables.Code p ((Bytes × Sig) × Prop)) (h m n : ℕ) (ok : p.Ok) (hQ : Q ≤ 2 ^ 65)
    (keep : ∀ H k, Keeps Q H k c {}) (tells : Tells c False []) (c1 : Law.Calls Sum.isLeft c (h + 544 * m)) (c2 : Law.Calls (!Sum.isLeft ·) c (32 * m))
    (c3 : Law.Calls isPlus c n) : Pr (flagged c) ≤ p.floor Q h m n + smoothFactor ^ (3 * Q) * Real.exp (Q * loss) *
      (World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) ^ (1 - 1 / 256 : ℝ) := by
  set N : Counts := ⟨Q, 32 * m + 1⟩ with hN
  set y := World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 with hy
  have c1' : Law.Calls Sum.isLeft (Prod.fst <$> c) (h + 544 * m) := Law.calls_map.2 c1
  have c2' : Sends Sum.isLeft (fun _ : Unit => Prod.fst <$> c) (32 * m) := fun _ => Law.calls_map.2 c2
  obtain ⟨fr, light⟩ := stepFresh p N ok
  have s1 : 1 ≤ smoothFactor ^ Q := one_le_pow₀ one_le_smoothFactor
  have s2 : smoothFactor ^ Q ≤ 2 := smoothFactor_pow_le_two (hQ.trans (by norm_num))
  have none : KeyOnly.spoilt (ruled p N) (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts (ruled p N) N.caps _ (Prod.fst <$> c) fr).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have adv : 0 ≤ World.rom.nma65 true (toNma (LargeTables.bare p) (Prod.fst <$> c)) := ENNReal.toReal_nonneg
  have b512 := bits_pos 512
  have k1 : (Gains.counted (h + 544 * m)).collide 1 (32 * m * (4 * 272) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 ≤
      ((h : ℝ) + 2 ^ 18 * (m + 1)) ^ 2 * bits 512 := by
    rw [bits_ofNat]
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) < 1 / 2 ^ 512 := by positivity
    generalize (1 : ℝ) / 2 ^ 512 = u at *
    rw [← add_one_mul]
    gcongr
    nlinarith [mul_nonneg hm hh]
  have ypos : 0 < y := by rw [hy]; positivity
  have near := MoulinTables.ordinaryBall (ruled p N) N.caps Stock.key (fun k ball => GoodKey k → GoodBall k.2 ball)
    (⟨smoothFactor ^ N.tries, 1, 0⟩ :: stages .three N) (bits 300) y (Prod.fst <$> c)
    (.counted (h + 544 * m)) (32 * m) 272
    (List.forall_mem_cons.2 ⟨⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩, stages_ok _ _⟩) rfl
    (fun ball k gb => close_large stepEarly stepSmall (stepTilt (oneTest MoulinTables.tableBounds) MoulinTables.shifts) stepSwap stepDetach stepFlat stepLate
      stepThrough stepSame (largeFine verdict farEnd) ok N ball k gb) (bits_pos _).le
    (fun k => by
      by_cases g : GoodKey k
      · simpa only [g, true_imp_iff] using MoulinTables.mostBalls k.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
      · simp [g])
    (bits_pos _).le light c2' ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1') ypos
    (by rw [toNma_ruled, hy, add_assoc]; exact add_le_add_right k1 _)
  rw [none, add_zero] at u
  replace u := (ruled_le c MoulinTables.mostSpread MoulinCores.goodMatrices Q m n keep tells c2 c3).trans (add_le_add_right u _)
  generalize Pr (KeyOnly.game (ruled p N) N.caps (Prod.fst <$> c)) = G at u near
  have b500 := bits_pos 500; have b160 := bits_pos 166; have b300 := bits_pos 300
  have E := Real.exp_pos (Q * loss)
  have b491 := bits_pos 491
  have up (x y : ℝ) (n : ℕ) (e : y = x + n) : bits y = bits x / 2 ^ n := e ▸ bits_add x n
  have k2 : (Gains.counted (h + 544 * m)).freshE 1 (((16 + 2) * 272 + 7) * (32 * m + 2)) (16 * (32 * m + 1)) (bits 500) ≤
      ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by
    simp only [Gains.counted]; push_cast
    calc _ ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (512 * (m + 1)) * bits 500 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) b500.le
      _ = _ := by rw [up 491 500 9 (by norm_num)]; ring
  have k0 : 0 ≤ (Gains.counted (h + 544 * m)).freshE 1 (((16 + 2) * 272 + 7) * (32 * m + 2)) (16 * (32 * m + 1)) (bits 500) := by
    simp only [Gains.counted]; positivity
  simp only [Near, stages, chain, Real.rpow_one, add_zero, Counts.caps, hN, show lossOf Row.three = loss from rfl] at near
  have pw : (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) ≤ smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ) :=
    mul_rpow_le (one_le_pow₀ one_le_smoothFactor) ypos.le (by norm_num)
  have p0 : 0 ≤ (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) := by have := one_le_smoothFactor; positivity
  have near := (Real.sqrt_le_sqrt_iff (by positivity)).1 (near.trans_eq (add_zero _))
  have k5 : bits 299 = 2 * bits 300 := by rw [up 299 300 1 (by norm_num)]; ring
  have k6 : bits 490 = 2 * bits 491 := by rw [up 490 491 1 (by norm_num)]; ring
  have main : smoothFactor ^ Q * (Real.exp (Q * loss) * (smoothFactor ^ (2 * Q) * y) ^ (1 - 1 / 256 : ℝ) + Q * bits 166) ≤ smoothFactor ^ (3 * Q) * Real.exp (Q * loss) * y ^ (1 - 1 / 256 : ℝ) +
      smoothFactor ^ Q * (Q * bits 166) := by
    rw [mul_add, show 3 * Q = Q + 2 * Q by ring, pow_add]
    refine add_le_add ?_ le_rfl
    calc _ ≤ smoothFactor ^ Q * (Real.exp (Q * loss) * (smoothFactor ^ (2 * Q) * y ^ (1 - 1 / 256 : ℝ))) := by gcongr
      _ = _ := by ring
  have b0 : 0 ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 491 := by positivity
  have k7 : smoothFactor ^ Q * (Q * bits 166) ≤ 2 * (Q * bits 166) := by gcongr
  simp only [LargeTables.Profile.floor, k5, k6]
  linarith

end LargeRobust.Below
