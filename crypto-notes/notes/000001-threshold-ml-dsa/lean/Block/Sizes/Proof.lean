import Block.Sizes.Statement
import Block.Refused.Joined.Main
import Block.Refused.Late.Main
/-! # The sizes -/
noncomputable section
namespace Block.Sizes
open Common Common.Threshold Moulin Finset Classical
open MoulinBlock.Engine (After Face Rules Crs)
open MoulinTracked.Signer (toLattices toForgery)
open Block.Joined

theorem places (i : ℕ) : ((∃ j : Fin 50, j.val / 25 = 0 ∧ j.val % 25 + 9 * (j.val / 25) = i) ↔ i ∈ Icc 0 24) ∧
    ((∃ j : Fin 50, j.val / 25 = 1 ∧ j.val % 25 + 9 * (j.val / 25) = i) ↔ i ∈ Icc 9 33) := by
  constructor <;> rw [mem_Icc] <;> refine ⟨fun ⟨j, a, b⟩ => by omega, fun h => ?_⟩
  · exact ⟨⟨i, by omega⟩, by dsimp only; omega⟩
  · exact ⟨⟨i + 16, by omega⟩, by dsimp only; omega⟩
theorem parties [Params] : (twice.com 0).parties = (Icc 0 24 : Finset ℕ) ∧ (twice.com 1).parties = (Icc 9 33 : Finset ℕ) := by
  have mem (ρ i) : i ∈ (twice.com ρ).parties ↔ ∃ j : Fin 50, j.val / 25 = ρ ∧ j.val % 25 + 9 * (j.val / 25) = i :=
    mem_image.trans (exists_congr fun j => and_congr_left' (mem_filter.trans (and_iff_right (mem_univ _))))
  exact ⟨Finset.ext fun i => (mem 0 i).trans (places i).1, Finset.ext fun i => (mem 1 i).trans (places i).2⟩
theorem counts {P : ℕ → Prop} {i : DecidablePred P} {s t : Finset ℕ} (h : ∀ x, P x ↔ x ∈ t) : #(@filter _ P i s) = #(s ∩ t) :=
  congrArg card (by ext x; simp [h])
theorem cards : (#(Icc 0 24 : Finset ℕ) = 25 ∧ #(Icc 0 24 ∩ Icc 9 24 : Finset ℕ) = 16) ∧ (#(Icc 9 33 : Finset ℕ) = 25 ∧
    #(Icc 9 33 ∩ Icc 9 24 : Finset ℕ) = 16) ∧ #(Icc 0 24 ∩ Icc 8 24 : Finset ℕ) = 17 := by decide +kernel
theorem sizes [Params] (ρ) (hρ : ρ < 2) {i} : #(twice.com ρ).parties = 25 ∧ #(@filter ℕ (· ∈ Icc 9 24) i (twice.com ρ).parties) = 16 := by
  obtain rfl | rfl : ρ = 0 ∨ ρ = 1 := by omega
  · rw [parties.1, counts fun _ => .rfl]; exact cards.1
  · rw [parties.2, counts fun _ => .rfl]; exact cards.2.1
theorem fits : Fits := by
  intro _
  refine ⟨⟨by decide +kernel, fun ρ => ?_⟩, fun h => ?_, fun ρ hρ => sizes ρ hρ⟩
  · by_cases hρ : ρ < 2
    · refine .inl ⟨by show 2 ≤ 17; omega, ?_, ?_, ?_⟩
      exacts [(show 17 ≤ 25 by omega).trans_eq (sizes ρ hρ (i := inferInstance)).1.symm,
        (sizes ρ hρ (i := inferInstance)).1.trans_le (by omega), (sizes ρ hρ).2.trans_lt (show 16 < 17 by omega)]
    · refine .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun j _ => ?_), by show 2 ≤ 17; omega, by show 17 ≤ 128; omega⟩
      have : j.val < 50 := j.2
      show ¬ j.val / 25 = ρ
      omega
  · rcases h.2 0 with f | ⟨e, -⟩
    · have := f.2.2.2
      rw [parties.1, counts fun _ => .rfl] at this
      exact absurd (cards.2.2.symm.trans_lt this) (lt_irrefl 17)
    · have := (sizes 0 two_pos (i := inferInstance)).1
      rw [e] at this; cases this
theorem atCaps : AtCaps :=
  ⟨⟨@inNumbersBorn joined_to_schemeBorn .small _ _ _ _ _ _ _ Block.Joined.small.2 (by norm_num) (by norm_num) (by norm_num) in_numbersBorn.1.1,
    @inNumbersBorn joined_to_schemeBorn .large _ _ _ _ _ _ _ Block.Joined.small.2 (by norm_num) le_rfl (by norm_num) in_numbersBorn.2.1⟩,
  Late.Joined.Refused.inNumbers Refused.Late.joined_to_scheme Block.Joined.small.2 (by norm_num) (by norm_num) (by norm_num) Refused.Late.in_numbers.1.1,
  Late.Joined.Refused.inNumbers Refused.Late.joined_to_scheme Block.Joined.small.2 (by norm_num) le_rfl (by norm_num) Refused.Late.in_numbers.2.1⟩
theorem terms {G : Engine.Setup} {F : Face G} {α : Type} {K : After F α} {ρ : Rules G} {A} {r m : ℝ} (m0 : 0 ≤ m) (h : Hard K ρ A r m) :
    K.trapdoorTerms ρ A ≤ 32 * G.n * m + G.n / 2 ^ 294 ∧
    K.hidingTerms ρ A ≤ ρ.nb * (2 * (3 * r + G.n * m)) + ρ.nb * 2 ^ (-135 : ℝ) := by
  refine ⟨add_le_add ((sum_le_card_nsmul _ _ m fun n hn => h.1 n (mem_range.1 hn)).trans_eq (by simp)) le_rfl, add_le_add ?_ le_rfl⟩
  refine (sum_le_card_nsmul _ _ (2 * (3 * r + G.n * m)) fun i hi => ?_).trans_eq (by simp)
  refine (sum_le_card_nsmul _ _ (3 * r + G.n * m) fun back _ => ?_).trans_eq (by simp [mul_add])
  obtain ⟨a, b, c, d⟩ := h.2 i (mem_range.1 hi) back
  have s := sum_le_card_nsmul (univ \ G.C) _ m fun j hj => a j (mem_sdiff.1 hj).2
  have n : (#(univ \ G.C) : ℝ) ≤ G.n := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [nsmul_eq_mul] at s
  have := mul_le_mul_of_nonneg_right n m0
  linarith
theorem tail : (2 : ℝ) ^ (-135 : ℝ) = 1 / 2 ^ 135 := by
  rw [Real.rpow_neg zero_le_two, one_div]; exact congrArg _ (by exact_mod_cast Real.rpow_natCast 2 135)
theorem add_up {T H y f r m n g κ κ' : ℝ} (r0 : 0 ≤ r) (m0 : 0 ≤ m) (y0 : 0 ≤ y) (g0 : 0 ≤ g) (hn : n ≤ 2 ^ 64) (hg : g ≤ 2 ^ 29)
    (hκ : 1.0012 * κ ≤ κ') (t : T ≤ 32 * g * m + g / 2 ^ 294) (h : H ≤ n * (2 * (3 * r + g * m)) + n * (1 / 2 ^ 135))
    (b : f ≤ T + 1.0012 * (H + κ * y) + 1 / 2 ^ 66) : f ≤ κ' * y + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * m + 1.04 / 2 ^ 66 := by
  have a1 := mul_le_mul_of_nonneg_right hg m0
  have a2 := mul_le_mul_of_nonneg_right hn r0
  have a3 : n * (g * m) ≤ 2 ^ 64 * (2 ^ 29 * m) := mul_le_mul hn a1 (mul_nonneg g0 m0) (by positivity)
  have a4 := mul_le_mul_of_nonneg_right hκ y0
  have a5 : g / 2 ^ 294 ≤ g / 2 ^ 200 := div_le_div_of_nonneg_left g0 (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  generalize g / 2 ^ 294 = u at *
  nlinarith
theorem forgery_le_one [Params] (Q C A) : Block.Refused.forgery Q C A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
attribute [local irreducible] layout handed redrawn MoulinBlock.Engine.crs Block.Joined.reduce Law.Calls
set_option exponentiation.threshold 6000
theorem whole [Params] {a E : ℕ} {c κ κ' e : ℝ} (H : Block.Refused.Secure (2 ^ 60) ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131) (hE' : 128 ≤ E)
    (hc : 1.0175 * (1.0001 * c) ≤ κ) (p0 : 0 ≤ e) (hp : e ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) (hκ : 1.0012 * κ ≤ κ') : Whole κ' e := by
  intro Q Z C R n A k M r m ok hZ hn hr hb ha h1 h2 h3 hk r0 m0 hard B Y hY
  have cn := Joined.counted Q Z C R n A k M h2 h3
  obtain ⟨s, s'⟩ := H Q C (Joined.reduce Q n A) 4096 k M (show 238 * _ ≤ _ by omega) ha ⟨h1, by norm_num, by norm_num, cn.1, cn.2, by omega⟩
  have x : 1 ≤ hashed k M ∧ hashed k M ≤ 7 * 2 ^ 209 := by
    have : ((k + 462 * M + 64 * (48 * M + 2) : ℕ) : ℝ) ≤ (7 * 2 ^ 209 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this
    have := k.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ)
    exact ⟨by linarith, by linarith⟩
  have y : hashed k M * (hashed k M - 1) ≤ 7 * 2 ^ 209 * (7 * 2 ^ 209) := mul_le_mul x.2 (by linarith) (by linarith) (by positivity)
  have z : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 7 * 2 ^ 209 * (7 * 2 ^ 209) / 2 / 2 ^ 512 := by gcongr
  have ex : Q.extra k M ≤ 0.81 / 2 ^ 71 := (add_le_add z (checks_le Q h1 hr (by omega) ha)).trans (by norm_num)
  have e0 : 0 ≤ Q.extra k M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : Block.Refused.forgery Q C (Joined.reduce Q n A) ≤ 1 := forgery_le_one ..
  have f0 : 0 ≤ toForgery Q.signer B := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h0 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have h1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right x.2 (by positivity)) le_rfl).trans (by norm_num)
  obtain ⟨t, u⟩ := terms m0 hard
  rw [tail] at u
  have hid : 0 ≤ (Joined.Refused.drawn Q false Z C R).hidingTerms (rules n) (admitted A) :=
    add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
  have fin {X Y : ℝ} (x0 : 0 ≤ X + 1 / 2 ^ 4000) (le : X + 1 / 2 ^ 4000 ≤ Y) (w) :=
    add_up r0 m0 (Real.rpow_nonneg (x0.trans le) e) (Nat.cast_nonneg Z.n) (by exact_mod_cast hn) (by exact_mod_cast hZ) hκ t u
      (sum_le Block.Joined.small.2 hn hE' hid (mul_nonneg (le_trans (by positivity) hc) (Real.rpow_nonneg (x0.trans le) e)) ex
        ((joined_to_schemeBorn Q Z C R n A ok).trans (total_monoBorn (sub_le_iff_le_add.1 (MoulinTracked.Signer.bound_figure
          (w := Block.Refused.forgery Q C (Joined.reduce Q n A) - Q.extra k M) hr a1 c1 hE hc p0 hp (by linarith) x0 le (sub_le_iff_le_add.2 w))))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl
  exacts [fin (MoulinTracked.Signer.positive _ _) le_rfl s,
    fin (add_nonneg (add_nonneg f0 h0) (by positivity)) (by rw [add_assoc]; exact add_le_add le_rfl h1) s']
theorem priced : Priced :=
  ⟨@whole .small _ _ _ 1.06 _ _ Refused.Proof.lines.1.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num),
  @whole .large _ _ _ 1.09 _ _ Refused.Proof.lines.2.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
end Block.Sizes
