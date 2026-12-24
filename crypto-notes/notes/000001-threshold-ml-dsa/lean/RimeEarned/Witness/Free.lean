import RimeEarned.Witness.Seven
import RimeCapped.Proof.Any.Rows.All
/-! # A row with no check at which the leading terms are small -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Real Common RimeCapped Row RimeCapped.Num
open RimeCapped.Any.Rows (collect total psiUp Covers collect_sound total_sound psi_le)
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 600
attribute [local irreducible] Ball

/-- The squares of the levels, bounds on the rates, and the weights after summation by parts. -/
def sq (z : ℕ) : ℚ := 117 / 10000 + z ^ 2 / 200000
def cap (z : ℕ) : ℚ := if z < 40 then min 1 (up (2 ^ 136 * expUp (897 / 10 - 15700 * sq z))) else 0
def weight : ℕ → ℚ | 0 => 1 - cap 0 | z + 1 => cap z - cap (z + 1)
def setting : Rows.Setting := ⟨78 / 100, 218 / 100, 219 / 100, 16384, 32, 4 / 10 ^ 10⟩
theorem program : collect setting sq (fun g => (List.range 3).all fun h =>
    total (fun z => weight z * psiUp setting.lo (h + 1) (g z)) (fun S => decide (S ≤ 1 / 10 ^ 11 * ((h + 1 : ℕ) * 32))) 41 0) 41 (fun _ => (0, 0)) = true := by
  decide +kernel
theorem weight_nonneg : ∀ z < 41, 0 ≤ weight z := by decide +kernel
theorem ends : (218 / 100 : ℚ) ≤ expDown (78 / 100) ∧ expUp (78 / 100) ≤ 219 / 100 := by decide +kernel
theorem fourteen_mem : fourteen ∈ Any.rows := List.getElem_mem _
theorem fits (p : ℕ → ℝ) : setting.Fits (freeChoice p) := by
  have a := (Rat.cast_le (K := ℝ)).2 ends.1; have b := (Rat.cast_le (K := ℝ)).2 ends.2
  refine ⟨rfl, by norm_num [freeChoice, setting], by norm_num [freeChoice, setting], by norm_num [freeChoice, setting], rfl,
    Rows.eps_small fourteen.toInts (1 / 2 ^ 60) 0, Rows.en_le (Rows.eps_small fourteen.toInts (1 / 2 ^ 60) 0) (Rows.narrow fourteen.toInts (1 / 2 ^ 60) 0),
    ⟨by norm_num [setting], a.trans (expDown_le (by norm_num))⟩, (exp_le_expUp (by norm_num [setting])).trans b, by norm_num [setting]⟩
theorem eM : exp ((setting.l : ℚ) : ℝ) = exp 0.78 := by norm_num [setting]
theorem eL (z : ℕ) : √(0.0117 + (z : ℝ) ^ 2 / 200000) = √(sq z) := by unfold sq; push_cast; norm_num
theorem rising {z z' : ℕ} (h : z ≤ z') : √(0.0117 + (z : ℝ) ^ 2 / 200000) ≤ √(0.0117 + (z' : ℝ) ^ 2 / 200000) := by gcongr
variable (C : {U : Finset (Fin fourteen.shape.N) // #U = fourteen.T - 1})
theorem mean_free (z : ℕ) : meanRate (free C).ρ ((free C).ρ.level z) = 2 * exp (89.7 - 15700 * sq z) := by
  show 2 * exp (89.7 - ((15700 : ℕ) : ℝ) * √(0.0117 + (z : ℝ) ^ 2 / 200000) ^ 2) = _
  rw [sq_sqrt (by positivity)]; unfold sq; push_cast; norm_num
theorem rate_le {b : ℕ} (hb : b ≤ 135) (z : ℕ) (hz : z < 40) : rate (free C).ρ b z ≤ cap z := by
  rw [rate, mean_free, cap, if_pos hz, Rat.cast_min, Rat.cast_one]
  refine min_le_min le_rfl (Rows.real_le_up ?_)
  have e := exp_le_expUp (x := 897 / 10 - 15700 * sq z) (by have : 0 ≤ sq z := by unfold sq; positivity
                                                            linarith [show (897 / 10 : ℚ) < 2 ^ 64 by norm_num])
  push_cast at e ⊢
  rw [← mul_assoc, ← pow_succ, show (89.7 : ℝ) = 897 / 10 by norm_num]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two (by omega)) e (exp_pos _).le (by positivity)
theorem free_row (p : ℕ → ℝ) : Fit (above (free C).ρ 40) (freeChoice p) := by
  have R := (Any.Rows.rowsFit fourteen fourteen_mem _ (Any.Wit.widest_sound fourteen) C (1 / 2 ^ 60) 0).row.1
  obtain ⟨g, -, cover, -⟩ := collect_sound Rows.tails (fits p) 41 _ program
  have top := (cover 40 (by norm_num)).2.2
  rw [eM, ← eL] at top
  exact ⟨R.sizes, R.variances, R.coarse, R.fine, R.shares, R.pieces, R.smoothing,
    ⟨one_lt_exp_iff.2 (by norm_num), by norm_num [freeChoice], by norm_num [freeChoice], by norm_num [freeChoice, Choice.a0], by norm_num [freeChoice],
      R.orders.2.2.2.2.2.1, top⟩, ⟨sqrt_nonneg _, fun z hz => absurd hz (Nat.not_lt_zero z)⟩, R.passes, fun _ _ h => h,
    fun x s _ => ⟨show ((0 : ℕ) : ℝ) / 2 ^ 16 / _ * _ + ((0 : ℕ) : ℝ) / 2 ^ 16 / _ * _ - ((0 : ℕ) : ℝ) / 2 ^ 16 ≤ (0 : ℝ) by simp,
      fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩
theorem bracket_le {p : ℕ → ℝ} (hp : ∀ z < 40, p z ≤ cap z) (h : ℕ) (hh : h < 3) : Any.bracket (free C) (freeChoice p) (h + 1) ≤ 1 / 10 ^ 11 := by
  have F := free_row C p
  obtain ⟨g, hg, cover, -⟩ := collect_sound Rows.tails (fits p) 41 _ program
  obtain ⟨S, hS, le⟩ := total_sound 41 0 (List.all_eq_true.1 hg h (List.mem_range.2 hh))
  have s := (Rat.cast_le (K := ℝ)).2 ((zero_add _).ge.trans (le.trans (of_decide_eq_true hS)))
  rw [Rat.cast_sum, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast] at s
  let f (z : ℕ) := Any.psi (free C) (freeChoice p) (h + 1) ((free C).ρ.level z)
  have lv (z : ℕ) (hz : z ≤ 40) : (free C).ρ.level z ≤ (above (free C).ρ 40).level (above (free C).ρ 40).Z := rising hz
  have mono (z : ℕ) (hz : z < 40) : f z ≤ f (z + 1) := by
    have a := F.flagCost_mono (sqrt_nonneg _) (rising z.le_succ)
    have b := F.releaseCost_mono (sqrt_nonneg _) (rising z.le_succ) (lv _ hz)
    have M : 0 ≤ 1 - 1 / (free C).ρ.M ^ (h + 1) := sub_nonneg.2 ((div_le_one (pow_pos (exp_pos _) _)).2 (one_le_pow₀ F.orders.1.le))
    have M' : 0 ≤ 1 / (free C).ρ.M ^ (h + 1) := (one_div_pos.2 (pow_pos (exp_pos _) _)).le
    have R : 0 ≤ ((h + 1 : ℕ) : ℝ) * (freeChoice p).R := mul_nonneg (Nat.cast_nonneg _) (by norm_num [freeChoice])
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left a R)) M)
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left a R)
        (mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right b _)) R))) M')) _
  have k := Rows.by_parts f (fun z => cap z) (fun z => weight z) (by simp [weight]) (fun z => by simp [weight]) 40
  rw [show ((cap 40 : ℚ) : ℝ) = 0 by simp [cap], zero_mul, add_zero] at k
  refine (div_le_iff₀ (mul_pos (Nat.cast_pos.2 h.succ_pos) (by norm_num [freeChoice]))).2 (le_trans (le_trans ?_ k.le) (le_trans (sum_le_sum fun z hz => ?_)
    (s.trans_eq (by norm_num [freeChoice]))))
  · exact add_le_add le_rfl (sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hp z (mem_range.1 hz)) (sub_nonneg.2 (mono z (mem_range.1 hz))))
  · have hz := mem_range.1 hz
    have c := cover z hz
    rw [eM] at c
    rw [Rat.cast_mul]
    refine mul_le_mul_of_nonneg_left (psi_le F rfl (sqrt_nonneg _) (eL z).le ((eL z).ge.trans (lv z (by omega))) (by norm_num [setting])
      ((fits p).lo.2.trans_eq eM) c _) (by exact_mod_cast weight_nonneg z hz)
theorem free_offers : offers (free C).ρ ≤ 4 := Any.Rows.offers fourteen fourteen_mem (Any.Wit.widest fourteen)
theorem free_over : Any.overTerm 5 (free C) ≤ 1 / 2 ^ 126 ∧ overTerm (free C).ρ ≤ 1 / 2 ^ 126 := by
  have t : topRate (free C).ρ ≤ 1 / 2 ^ 180 := by
    rw [topRate, show (free C).ρ.Z = 40 from rfl, mean_free, ← mul_assoc, ← pow_succ, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add,
      ← exp_log (x := 2 ^ _) (by positivity), ← exp_add, exp_le_one_iff, log_pow]
    have := log_two_lt_d9
    norm_num [sq]; linarith
  have t0 : 0 ≤ topRate (free C).ρ := by unfold topRate meanRate; positivity
  have o : overTerm (free C).ρ ≤ 2 * 2 ^ 44 * 4 * (1 / 2 ^ 180) :=
    mul_le_mul (mul_le_mul (show (2 * ((2 ^ 44 : ℕ) : ℝ)) ≤ _ by norm_num) (free_offers C) (Rows.offers_nonneg _) (by norm_num)) t t0 (by norm_num)
  refine ⟨?_, o.trans (by norm_num)⟩
  show ((3 : ℕ) : ℝ) * (2 ^ 5 * overTerm (free C).ρ) ≤ _
  push_cast; linarith [show (3 : ℝ) * (2 ^ 5 * (2 * 2 ^ 44 * 4 * (1 / 2 ^ 180))) ≤ 1 / 2 ^ 126 by norm_num]
theorem exp_le_two {x : ℝ} (h : x ≤ 0.69) : exp x ≤ 2 := by
  rw [← exp_log two_pos, exp_le_exp]; linarith [log_two_gt_d9]

theorem freeFits : FreeFits := fun C => by
  intro G ρ
  have F := Any.Rows.rowsFit fourteen fourteen_mem _ (Any.Wit.widest_sound fourteen) C (1 / 2 ^ 60) 0
  have R := F.row.1
  have p1 := R.pieces.1; have p2 := R.pieces.2.1
  have e1 (p) := Rows.e1_le (κ := freeChoice p) (Rows.eps_small fourteen.toInts (1 / 2 ^ 60) 0)
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨⟨rfl, show ((0 : ℕ) : ℝ) / 2 ^ 16 / _ = 0 by simp, show ((0 : ℕ) : ℝ) / 2 ^ 16 / _ = 0 by simp,
      show ((0 : ℕ) : ℝ) / 2 ^ 16 = 0 by simp⟩, ⟨R.variances.1, R.variances.2.1.trans R.variances.2.2, R.variances.2.1, p1, p2, R.pieces.2.2.1⟩,
      ⟨sqrt_nonneg _, fun z _ => rising z.le_succ⟩, fun _ _ h => h.2⟩,
    ⟨show (1 - ((1024 : ℕ) : ℝ) / 2 ^ 10 : ℝ) = 0 by norm_num, show (1 - ((1024 : ℕ) : ℝ) / 2 ^ 10 : ℝ) = 0 by norm_num, rfl, by decide,
      .inl ⟨by decide, show (2 ^ 44 + 0 * _) / 8 ≤ 2 ^ 44 / 8 by decide⟩⟩, ⟨⟨RimeCapped.Wit.flat_ball, RimeCapped.Wit.flat_peak⟩, ?_⟩, ?_, ?_⟩
  · exact RimeCapped.Wit.admissible_of RimeCapped.Wit.quadratic (ρ := freeRow fun _ _ => False) (by decide) _
      (v1 := fourteen.shape.m0 * fourteen.variance fourteen.X1) (v2 := fourteen.shape.m0 * fourteen.variance fourteen.X2)
      (δ := fourteen.chi * (1 - (1 - fourteen.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / fourteen.bB) - fourteen.chi * (1 - (1 - fourteen.f2 / 2 ^ 10)) ^ 2 / (2 ^ 40 / fourteen.bA))
      rfl rfl rfl rfl (add_sub_cancel _ _) (by norm_num [freeRow, fourteen, Any.rows, Any.Ints.variance, Any.threeOfFiveStock])
      (by norm_num [freeRow, fourteen, Any.rows, Any.Ints.variance, Any.threeOfFiveStock])
      (by norm_num [freeRow, fourteen, Any.rows, Any.Ints.variance, Any.threeOfFiveStock])
      (by norm_num [freeRow, fourteen, Any.rows, Any.Ints.variance, Any.threeOfFiveStock, RimeCapped.Wit.expo])
  · intro κ
    obtain ⟨D, near, -, -, key, checks, -⟩ := Any.Wit.samplers_strong (AnySet.above G (cut ρ (130 + 5))) κ
      (show (0 : ℝ) ≤ 2816 / 2 ^ 80 by positivity) (show (0 : ℝ) < 1 / 2 ^ 60 by positivity) le_rfl (show (0 : ℝ) < 1 / 2 ^ 57 by positivity) ∅
    refine ⟨⟨⟨free_row C _, F.row.2⟩, F.sizes, F.widths, F.pieces, F.joint, ⟨F.levels.1, fun z hz => absurd hz (Nat.not_lt_zero z)⟩,
      fun x s _ => ⟨?_, fun z hz => absurd hz (Nat.not_lt_zero z)⟩⟩, fun _ _ => Iff.rfl,
      ⟨D, near, fails_lt (key 0 0 (fun _ => ?_) fun X => nomatch X.2) ⟨_, checks (fun _ => Fin.elim0) fun _ n => n.elim0⟩ fun _ =>
        ⟨fun _ => abs_zero.trans_le (mul_nonneg (by norm_num) p1.le), fun _ => abs_zero.trans_le (mul_nonneg (by norm_num) p2.le)⟩⟩, exp_le_two ?_, (free_over C).1⟩
    · show ((0 : ℕ) : ℝ) / 2 ^ 16 / _ * _ + ((0 : ℕ) : ℝ) / 2 ^ 16 / _ * _ - ((0 : ℕ) : ℝ) / 2 ^ 16 ≤ (0 : ℝ)
      simp
    · rw [Any.exactPiece, if_pos (show (AnySet.above G (cut ρ (130 + 5))).stock = true from rfl)]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨0, Any.Wit.zero_key, smul_zero _⟩
    · refine (Any.Rows.loss_le (B := 1 / 10 ^ 11) (by norm_num [κ, freeChoice]) (show ((3 : ℕ) : ℝ) * ((2 ^ 44 : ℕ) : ℝ) ≤ _ by norm_num) (free_offers C)
        (by norm_num) (e1 _) fun h hh => ?_).trans ?_
      · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hh).1)
        exact bracket_le C (rate_le C le_rfl) h (mem_Icc.1 hh).2
      · show ((3 : ℕ) : ℝ) * (((2 ^ 44 / 8 : ℕ) : ℝ) * 4e-10 + _ * ((2 ^ 44 : ℕ) : ℝ) * 4 * _) / 16384 + _ ≤ _
        norm_num
  · intro κ
    obtain ⟨D, near, pos⟩ := RimeCapped.Wit.samplers (above ρ (cut ρ 130)) κ (show (0 : ℝ) ≤ 2816 / 2 ^ 80 by positivity)
      (show (0 : ℝ) < 1 / 2 ^ 60 by positivity) le_rfl (show (0 : ℝ) < 1 / 2 ^ 57 by positivity)
    refine ⟨free_row C _, ⟨D, near, pos 0 ?_ Fin.elim0 (fun i => i.elim0) trivial⟩, exp_le_two ?_, (free_over C).2⟩
    · rw [Row.piece, if_neg (show ¬ (above ρ (cut ρ 130)).stock = true from Bool.false_ne_true)]
      exact Any.Wit.zero_gauss₂ (mul_pos (by norm_num) p1).ne' (mul_pos (by norm_num) p2).ne'
    · have b := (div_le_iff₀ (mul_pos (Nat.cast_pos.2 Nat.one_pos) (by norm_num [freeChoice]))).1 (bracket_le C (rate_le C (b := 130) (by norm_num)) 0 (by norm_num))
      refine (Rows.loss_le (S := 32 / 10 ^ 11) (by norm_num [κ, freeChoice]) (by norm_num [κ, freeChoice]) (show ((2 ^ 44 : ℕ) : ℝ) ≤ _ by norm_num)
        (free_offers C) (by norm_num) (e1 _) ?_).trans ?_
      · refine le_trans (le_of_eq ?_) (b.trans_eq (by norm_num [freeChoice]))
        simp only [Any.psi, Choice.psi, zero_add, pow_one, Nat.cast_one, one_mul]; rfl
      · show (((2 ^ 44 / 8 : ℕ) : ℝ) * 4e-10 + _ * (((2 ^ 44 : ℕ) : ℝ) * 4 / 32) * _) / 16384 + _ ≤ _
        norm_num
end RimeEarned.Wit
