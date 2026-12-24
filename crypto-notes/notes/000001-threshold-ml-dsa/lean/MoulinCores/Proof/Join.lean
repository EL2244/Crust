import MoulinCores.Proof.Plan
import MoulinCores.Proof.Counts
import MoulinCores.Proof.Join.Figures
import Common.KeyOnly.Main
import Common.Hops.Main
import Common.Tools.Renyi

/-! # The steps joined -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal

theorem Join.odds_nonneg {Q α : Type} {R : Q → Type} (H : Run R α) (D : Prog Q R α) : 0 ≤ H.odds D := ENNReal.toReal_nonneg

open Join

theorem shows (h₁ : StepFlat) (h₂ : StepLate) (h₃ : StepTests) (h₄ : StepCoset) : Shows := by
  intro p N key α ok hQ h2 h1024 g1 g2 g3 g4 D
  have good : GoodKey key := ⟨g1, g2, g3, g4⟩
  have e1 := h₁ p N key ok good D
  have e2 := h₂ p N key ok good D
  have e3 := h₃ p N key α ok good h2 h1024 D
  have e4 := h₄ p N key.pub ok g1 D
  have n3 := odds_nonneg (runOf (blindWith (p := p) N key.pub (midTest key.pub)) ({}, 0)) D
  have n4 := odds_nonneg (runOf (blind (p := p) N key.pub) ({}, 0)) D
  change (runOf (ruled (p := p) N key) ({}, {})).odds D ≤ 2 * N.tests * bits 167 + smoothFactor ^ (2 * N.tries) *
    Real.exp (N.tests * loss p.k α) * (runOf (blind (p := p) N key.pub) ({}, 0)).odds D ^ (1 - 1 / α)
  beta_reduce at e1 e2 e3 e4
  generalize (runOf (ruled (p := p) N key) ({}, {})).odds D = x0 at *
  generalize (runOf (flat (p := p) N key) ({}, {})).odds D = x1 at *
  generalize (runOf (blindWith (p := p) N key.pub (lateTest key)) ({}, 0)).odds D = x2 at *
  generalize (runOf (blindWith (p := p) N key.pub (midTest key.pub)) ({}, 0)).odds D = x3 at *
  generalize (runOf (blind (p := p) N key.pub) ({}, 0)).odds D = x4 at *
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have s2 := smoothFactor_pow_le_two hQ
  have a0 : 0 < 1 / α := by positivity
  have a1 : 1 / α ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have e5 : x3 ^ (1 - 1 / α) ≤ smoothFactor ^ N.tries * x4 ^ (1 - 1 / α) :=
    (Real.rpow_le_rpow n3 e4 (by linarith)).trans (mul_rpow_le s1 n4 (by linarith))
  have b := bits_pos 167
  rw [two_mul N.tries, pow_add]
  generalize smoothFactor ^ N.tries = s at *
  have E := Real.exp_pos (N.tests * loss p.k α)
  calc x0 ≤ s * (N.tests * bits 167 + Real.exp (N.tests * loss p.k α) * (s * x4 ^ (1 - 1 / α))) :=
        e1.trans (mul_le_mul_of_nonneg_left (e2.trans (e3.trans (by gcongr))) (by linarith))
    _ = s * (N.tests * bits 167) + s * s * Real.exp (N.tests * loss p.k α) * x4 ^ (1 - 1 / α) := by ring
    _ ≤ _ := by rw [mul_assoc 2]; gcongr

/-- The late signer has the simulator of the statement. -/
theorem Join.toNma_late {p : Profile} (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) :
    toNma (late p N) (Prod.fst <$> around C N A) = forger N C A := by
  funext k
  have e : simHost (late p N) k = simHost (bare p N) k := by funext x s; cases x <;> rfl
  rw [forger, toNma, toNma, e]

/-- The late signer's game is bounded by the end term. -/
theorem Join.late_le (close : StepClose) {p : Profile} (C : Finset p.Party) (N : Counts)
    (A : Adversary p (Bytes × Sig)) {h m : ℕ} (ok : p.Ok) (calls : A.Calls h m) :
    Pr (gameAll (late p N) (lateCaps N) (Prod.fst <$> around C N A)) ≤ smoothFactor ^ N.tries * endTerm C N A h m := by
  have c1 := result_hashes C N calls
  have c2 := result_sends C N calls
  obtain ⟨cl, fresh, light⟩ := close p N ok
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have none : KeyOnly.spoilt (late p N) (fun _ => True) = 0 := by simp [KeyOnly.spoilt]
  have u := (no_test_on_attempts (late p N) (lateCaps N) _ (Prod.fst <$> around C N A) fresh).1
  have adv : 0 ≤ World.rom.nma65 true (forger N C A) := ENNReal.toReal_nonneg
  have col : 0 ≤ (Gains.counted (h + 4 * m)).collide 1 (3 * m * (4 * 2) + 3) (1 / 2 ^ 512) := by
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) ≤ 1 * (h + 4 * m) + (3 * m * 8 + 3) - 1 := by
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) this) two_pos.le) (by positivity)
  have ypos := add_pos_of_nonneg_of_pos (add_nonneg adv col) (show (0 : ℝ) < 1 / 2 ^ 512 by positivity)
  have near := forgery_to_key_only (late p N) (lateCaps N) Stock.key (fun _ => True) [⟨smoothFactor ^ N.tries, 1, 0⟩] 1
    (World.rom.nma65 true (forger N C A) + (Gains.counted (h + 4 * m)).collide 1 (3 * m * (4 * 2) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512)
    (Prod.fst <$> around C N A) (.counted (h + 4 * m)) (3 * m) 2
    (by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨zero_lt_one.trans_le s1, one_pos, le_rfl, le_rfl⟩) cl zero_le_one
    (fun x => by rw [ENNReal.ofReal_one, one_mul]) (bits_pos _).le light c2 ((Hop.meets _ _ _ _ _).1 _ _ fun _ => c1)
    ypos (by rw [one_mul, toNma_late])
  rw [none] at near u
  simp only [Near, chain, Real.rpow_one, add_zero, lateCaps] at near
  have b := bits_pos 3072
  have hE : 0 ≤ (Gains.counted (h + 4 * m)).freshE 1 (((1 + 2) * 2 + 7) * (3 * m + 2)) N.tries (bits 3072) := by
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) b.le
  have near := (Real.sqrt_le_sqrt_iff (add_nonneg (mul_nonneg (zero_le_one.trans s1) ypos.le) hE)).1 (near.trans_eq (add_zero _))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have k1 : (Gains.counted (h + 4 * m)).collide 1 (3 * m * (4 * 2) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 ≤
      ((h : ℝ) + 64 * (m + 1)) ^ 2 * bits 512 := by
    rw [bits_ofNat]
    simp only [Gains.counted]; push_cast
    have : (0 : ℝ) < 1 / 2 ^ 512 := by positivity
    generalize (1 : ℝ) / 2 ^ 512 = u at *
    rw [← add_one_mul]
    gcongr
    nlinarith [mul_nonneg hm hh]
  have k2 : (Gains.counted (h + 4 * m)).freshE 1 (((1 + 2) * 2 + 7) * (3 * m + 2)) N.tries (bits 3072) ≤
      ((h : ℝ) + 64 * (m + 1)) * N.tries * bits 3072 := by
    simp only [Gains.counted]; push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) b.le
  refine (u.trans_eq (add_zero _)).trans (near.trans ?_)
  simp only [endTerm]
  generalize smoothFactor ^ N.tries = s at *
  calc _ ≤ s * (World.rom.nma65 true (forger N C A) + ((h : ℝ) + 64 * (m + 1)) ^ 2 * bits 512) +
        s * (((h : ℝ) + 64 * (m + 1)) * N.tries * bits 3072) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (k2.trans (le_mul_of_one_le_left (by positivity) s1))
    _ = _ := by ring

theorem Join.endTerm_nonneg {p : Profile} (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) :
    0 ≤ endTerm C N A h m := by
  have adv : 0 ≤ World.rom.nma65 true (forger N C A) := ENNReal.toReal_nonneg
  have := bits_pos 512; have := bits_pos 3072
  simp only [endTerm]; positivity

/-- Jensen's inequality over the good keys. -/
theorem Join.mean_good_le {K : Type} (μ : PMF K) (good : K → Prop) {f g : K → ℝ} {a c θ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h0 : 0 < θ)
    (h1 : θ ≤ 1) (g0 : ∀ k, 0 ≤ g k) (g1 : ∀ k, g k ≤ 1) (h : ∀ k, good k → f k ≤ a + c * g k ^ θ) :
    (mean μ fun k => if good k then .ofReal (f k) else 0).toReal ≤
      a + c * (mean μ fun k => if good k then .ofReal (g k) else 0).toReal ^ θ := by
  have top : (mean μ fun k => if good k then ENNReal.ofReal (g k) else 0) ≠ ⊤ := mean_ne_top _ fun k => by
    split_ifs
    · exact ENNReal.ofReal_le_one.2 (g1 k)
    · exact zero_le_one
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc _ ≤ mean μ fun k => .ofReal a + .ofReal c * (if good k then ENNReal.ofReal (g k) else 0) ^ θ := mean_mono _ fun k _ => by
        split_ifs with hk
        · rw [ENNReal.ofReal_rpow_of_nonneg (g0 k) h0.le, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add ha (by have := g0 k; positivity)]
          exact ENNReal.ofReal_le_ofReal (h k hk)
        · exact zero_le
    _ ≤ .ofReal a + .ofReal c * (mean μ fun k => if good k then ENNReal.ofReal (g k) else 0) ^ θ := by
        rw [mean_add, mean_mul, mean_const]
        gcongr
        exact mean_rpow_le _ _ h0 h1
    _ = _ := by
        rw [ENNReal.ofReal_add ha (by positivity), ENNReal.ofReal_mul hc, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h0.le,
          ENNReal.ofReal_toReal top]

theorem unforgeable (h₁ : Shows) (h₂ : StepBeside) (h₃ : StepRuled) (h₄ : StepHash) (h₅ : StepClose) :
    Unforgeable := by
  intro p C N A h m α ok hC hQ h2 h1024 calls
  have a0 : 0 < 1 / α := by positivity
  have a1 : 1 / α < 1 := by rw [div_lt_one (by linarith)]; linarith
  have s1 : 1 ≤ smoothFactor ^ N.tries := one_le_pow₀ one_le_smoothFactor
  have b := bits_pos 167
  have E := Real.exp_pos (N.tests * loss p.k α)
  have e1 := h₃ p N C A ok hC
  have e2 := mean_good_le (ideal Stock.key) GoodKey (f := fun key => Pr (beside N C A key.pub.pk (ruled N key) ({}, {})))
    (g := fun key => Pr (beside N C A key.pub.pk (blind N key.pub) ({}, 0))) (a := 2 * N.tests * bits 167)
    (c := smoothFactor ^ (2 * N.tries) * Real.exp (N.tests * loss p.k α)) (θ := 1 - 1 / α) (by positivity)
    (by have := one_le_smoothFactor; positivity) (by linarith) (by linarith) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one ..))
    fun key hk => h₂ p N C A key.pub.pk _ _ _ _ _ _ _ (h₁ p N key α ok hQ h2 h1024 hk.1 hk.2.1 hk.2.2.1 hk.2.2.2)
  have e3 := (h₄ p N C A ok hC).trans (late_le h₅ C N A ok calls)
  have e4 := (Real.rpow_le_rpow ENNReal.toReal_nonneg e3 (show 0 ≤ 1 - 1 / α by linarith)).trans
    (mul_rpow_le s1 (endTerm_nonneg C N A h m) (by linarith))
  refine e1.trans ?_
  rw [add_assoc]
  refine add_le_add_right (e2.trans (add_le_add_right ((mul_le_mul_of_nonneg_left e4 (by have := one_le_smoothFactor; positivity)).trans_eq
    ?_) _)) _
  rw [show 3 * N.tries = 2 * N.tries + N.tries by ring, pow_add]; ring

theorem inNumbers (h₀ : Unforgeable) : InNumbers := by
  intro p C N A h m a ok hC hQ hT calls
  have e := h₀ p C N A h m 1024 ok hC hQ (by norm_num) le_rfl calls
  have f := factor_le ok.scale hQ hT
  have y := endTerm_nonneg C N A h m
  have t : bits 217 + 2 * N.tests * bits 167 = bits 217 + N.tests * bits 166 := by
    rw [bits_ofNat 167, bits_ofNat 166]; ring
  refine e.trans (add_le_add t.le ?_)
  calc _ ≤ 2 ^ (0.185 : ℝ) * (2 ^ (a / 1024) * max (endTerm C N A h m) (bits a)) :=
        mul_le_mul f (power_le y) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add two_pos]

end MoulinCores
