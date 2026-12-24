import Block.Active.Proof.Game.Top
/-! # The bound in numbers -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined Finset
open MoulinUnaided (Octets)
open MoulinBlock.EngineWire (Limits naming compileParts)
open MoulinTracked.Signer (toLattices toForgery)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 6000

theorem add_up {f t H y r μ n g u c c' x E a b K V : ℝ} (r0 : 0 ≤ r) (m0 : 0 ≤ μ) (y0 : 0 ≤ y) (n0 : 0 ≤ n) (u0 : 0 ≤ u) (c0 : 0 ≤ c)
    (hn : n ≤ 2 ^ 64) (hg : g ≤ 2 ^ 31) (hu : u ≤ 2 ^ 29 + 128) (hc : 1.0012 * c ≤ c') (F0 : 0 ≤ E) (F : E ≤ 1.0012)
    (T : t ≤ 32 * g * μ + 1 / 2 ^ 100) (hH : H ≤ n * (2 * (3 * r + u * μ)) + 1 / 2 ^ 71) (hx : x ≤ 0.82 / 2 ^ 71)
    (S : a ≤ 0.621 / 2 ^ 66) (G : b ≤ 1 / 2 ^ 100) (h : f ≤ t + a + E * (H + (c * y + x)) + b + V + K) :
    f ≤ c' * y + K + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + V + 0.7 / 2 ^ 66 := by
  have a1 := mul_le_mul_of_nonneg_right hg m0
  have a2 := mul_le_mul_of_nonneg_right hn r0
  have a3 : n * (u * μ) ≤ 2 ^ 64 * ((2 ^ 29 + 128) * μ) := mul_le_mul hn (mul_le_mul_of_nonneg_right hu m0) (mul_nonneg u0 m0) (by positivity)
  have a4 := mul_le_mul_of_nonneg_right hc y0
  have w : H + (c * y + x) ≤ 2 ^ 64 * 6 * r + 2 * (2 ^ 64 * ((2 ^ 29 + 128) * μ)) + 1 / 2 ^ 71 + (c * y + 0.82 / 2 ^ 71) := by nlinarith
  have w' := (mul_le_mul_of_nonneg_left w F0).trans (mul_le_mul_of_nonneg_right F (by positivity))
  linarith
variable [p : Params]
theorem guessed {G : Engine.Setup} {T : Tools G} {s h : ℕ} (hs : s ≤ 2 ^ 72) (hh : h ≤ 2 ^ 190) : guesses (τ := τ) T.suite s h 2 ≤ 1 / 2 ^ 128 := by
  have s' : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs
  have h' : (h : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hh
  unfold guesses
  rw [card_cast (k := 256) (card_octets 32), card_cast (k := 512) (card_octets 64), show ((rounds.N : ℕ) : ℝ) = 256 from rfl]
  calc _ ≤ (2 : ℝ) ^ 72 * 256 / 2 ^ 256 + 2 * (2 ^ 190 + 2 ^ 72 * (2 + 256)) ^ 2 / 2 ^ 512 + 2 * (2 ^ 190 + 2 ^ 72 * (2 + 256)) ^ 2 / 2 ^ 512 := by
        push_cast; gcongr
    _ ≤ _ := by norm_num
attribute [local irreducible] reduced forgery Law.Calls Sends reduction collisions MoulinUnaided.Crossed.terms MoulinUnaided.Crossed.Hard
  MoulinUnaided.Crossed.faults game plainly compileParts Moulin.Engine.learning in
theorem inNumbers (hS : ToScheme) (hN : Counted) (hP : MoulinUnaided.Crossed.Priced) (hF : MoulinUnaided.Crossed.Numbers) {a E : ℕ} {c κ κ' e : ℝ}
    (H : Block.Refused.Secure (2 ^ 60) ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131) (hE' : 128 ≤ E)
    (hc : 1.0175 * (1.0001 * c) ≤ κ) (p0 : 0 ≤ e) (hp : e ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) (hκ : 1.0012 * κ ≤ κ') : InNumbers κ' e := by
  intro Q Z C R T L n K₀ X ϰ σ _ _ _ party F₀ Ψ A k s h m w q d b ε ε' r μ ok inj ⟨h1, hr, hb, ha, ht, hn, hk, hs, hh, hm, hq⟩ hσ hf hγ e0 e1 hard lat D Y hY
  obtain ⟨cn, cn'⟩ := hN Q Z C R T L n K₀ X ϰ σ party F₀ Ψ A k s h m w q d b
  obtain ⟨s₁, s₂⟩ := H Q C (reduced party F₀ A) 4096 k _ (show 238 * _ ≤ _ by omega) ha ⟨h1, by norm_num, by norm_num, cn, cn', by omega⟩
  have v₀ := hS Q Z C R T L n K₀ X ϰ σ party F₀ Ψ A k s h m w q d b ok inj
  have kf := (hF _ ϰ σ _ hγ).2 hσ hf le_rfl
  have kt := (hP _ _ _ _ _ _ _ (plan T) ϰ σ party F₀ Ψ.prf (flat T) _ _ ε ε' hard).trans
    (mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hσ) (by positivity))
  have s' : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs
  have m' : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hm
  have h' : (h : ℝ) ≤ 2 ^ 190 := by exact_mod_cast hh
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 :=
    (div_le_div_of_nonneg_right (add_le_add s' (mul_le_mul_of_nonneg_left m' (by norm_num))) (by positivity)).trans (by norm_num)
  have g1 : EngineWire.guesses T.engine m (w + q) ≤ 1 / 2 ^ 117 := by
    have q' : ((w + q : ℕ) : ℝ) ≤ 2 ^ 196 := by exact_mod_cast hq
    unfold EngineWire.guesses
    rw [card_cast (k := 256) (card_octets 32)]
    calc _ ≤ (256 : ℝ) * 2 ^ 72 / 2 ^ 256 + 6 * (2 ^ 196 + 520 * 2 ^ 72) ^ 2 / 2 ^ 512 := by gcongr
      _ ≤ _ := by norm_num
  have g2 := guessed (T := T) hs hh
  generalize hM : 5 * s + 2 * m = M at s₁ s₂
  have x : 1 ≤ hashed k M ∧ hashed k M ≤ 2 ^ 191 := by
    have : ((k + 462 * M + 64 * (48 * M + 2) : ℕ) : ℝ) ≤ (2 ^ 191 : ℕ) := Nat.cast_le.2 (by omega)
    unfold hashed; push_cast at this
    have := k.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ)
    exact ⟨by linarith, by linarith⟩
  have y : hashed k M * (hashed k M - 1) ≤ 2 ^ 191 * 2 ^ 191 := mul_le_mul x.2 (by linarith) (by linarith) (by positivity)
  have z : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 191 * 2 ^ 191 / 2 / 2 ^ 512 := by gcongr
  have ex : Q.extra k M ≤ 0.81 / 2 ^ 71 := (add_le_add z (checks_le Q h1 hr (by omega) ha)).trans (by norm_num)
  have x0 : 0 ≤ Q.extra k M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : Block.Refused.forgery Q C (reduced party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fl : (1.05 : ℝ) / 2 ^ E ≤ 1.05 / 2 ^ 128 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ one_le_two hE')
  obtain ⟨l1, l2⟩ := lat
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (by have := l1 0; unfold Moulin.Engine.learning at this; exact this)
  have r0 : 0 ≤ r := (abs_nonneg _).trans (by have := (l2 0 true).2.1; unfold Moulin.Engine.learning at this; exact this)
  set ν := naming L (Z.setup C R) with hν
  have cov : (#ν.cover : ℝ) ≤ 2 ^ 60 := by
    exact_mod_cast (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])).trans
      (show (L.tries + 1) * 128 ≤ 2 ^ 60 by omega)
  have names : (ν.N.n : ℝ) ≤ 2 ^ 31 := by exact_mod_cast (show (L.tries + 1) * (128 * 2) ≤ 2 ^ 31 by omega)
  have half : (#(univ \ ν.N.C) : ℝ) ≤ 2 ^ 29 + 128 := by
    have : #(univ \ ν.N.C) ≤ (L.tries + 1) * 128 := by convert EngineWire.Join.half_names (L.tries + 1) <;> rfl
    exact_mod_cast this.trans (show (L.tries + 1) * 128 ≤ 2 ^ 29 + 128 by omega)
  have tr : Engine.Shared.trapdoorTerms ν (rules n) (drawn Q Z C R) (compileParts L (plainly party F₀ A)) ≤ 32 * ν.N.n * μ + 1 / 2 ^ 100 :=
    add_le_add ((sum_le_card_nsmul _ _ μ fun j _ => l1 j).trans_eq (by simp))
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cov (by norm_num)) (by positivity)).trans (by norm_num))
  obtain ⟨-, fac, tail⟩ := Engine.numbers n hn
  have hid : Engine.Shared.hidingTerms ν (rules n) (drawn Q Z C R) (compileParts L (plainly party F₀ A)) ≤
      n * (2 * (3 * r + #(univ \ ν.N.C) * μ)) + 1 / 2 ^ 71 := by
    refine add_le_add ((sum_le_card_nsmul _ _ (2 * (3 * r + #(univ \ ν.N.C) * μ)) fun i _ => ?_).trans_eq (by simp [rules])) tail
    refine (sum_le_card_nsmul _ _ (3 * r + #(univ \ ν.N.C) * μ) fun back _ => ?_).trans_eq (by simp [mul_add])
    obtain ⟨x₁, x₂, x₃, x₄⟩ := l2 i back
    have := sum_le_card_nsmul (univ \ ν.N.C) _ μ fun j _ => x₁ j
    rw [nsmul_eq_mul] at this
    linarith
  have snd : Engine.soundnessError n ≤ 0.621 / 2 ^ 66 := by
    have t : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-0.7 * (10 : ℕ) : ℝ) = (-7 : ℤ) by norm_num, Real.rpow_intCast]; norm_num)
    have u : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 0.62 / 2 ^ 130 := by
      rw [show (-130.7 : ℝ) = -0.7 - (130 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]; gcongr
    have v : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
    exact (show Engine.soundnessError n ≤ 1 / 2 ^ 200 + 2 ^ 64 * (0.62 / 2 ^ 130) from add_le_add v (by gcongr)).trans (by norm_num)
  have fin {X Y : ℝ} (x0 : 0 ≤ X + 1 / 2 ^ 4000) (le : X + 1 / 2 ^ 4000 ≤ Y) (w : Block.Refused.forgery Q C (reduced party F₀ A) ≤
      MoulinTracked.Signer.bound ⟨a, c, 1 / 2 ^ E⟩ Q.resharings 4096 X + Q.extra k M) : forgery party F₀ Ψ A ≤
      κ' * Y ^ e + 2 ^ 38 * (ε + 3 * ε') + 6.01 * 2 ^ 64 * r + 1.002 * 2 ^ 94 * μ + collisions party F₀ A + 0.7 / 2 ^ 66 := by
    have u := MoulinTracked.Signer.bound_figure hr a1 c1 hE hc p0 hp one x0 le (sub_le_iff_le_add.2 w)
    have v := v₀.trans (total_mono party F₀ Ψ A (y := κ * Y ^ e + (1.05 / 2 ^ E + Q.extra k M)) (by linarith))
    refine add_up (b := 1 / 2 ^ 100) r0 μ0 (Real.rpow_nonneg (x0.trans le) e) n.cast_nonneg (Nat.cast_nonneg _) (le_trans (by positivity) hc) n' names half hκ
      (Real.exp_pos _).le fac tr hid (x := 1.05 / 2 ^ E + Q.extra k M) ((add_le_add fl ex).trans (by norm_num)) snd le_rfl (v.trans ?_)
    have : (1 : ℝ) / 2 ^ 117 + 1 / 2 ^ 128 + 1 / 2 ^ 170 + 1 / 2 ^ 134 ≤ 1 / 2 ^ 100 := by norm_num
    simp only [total, keyTerms]
    unfold Engine.factor
    linarith
  have f0 : 0 ≤ toForgery Q.signer D := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have z0 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have z1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right x.2 (by positivity)) le_rfl).trans (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
  rcases hY with rfl | rfl
  exacts [fin (MoulinTracked.Signer.positive _ _) le_rfl s₁,
    fin (add_nonneg (add_nonneg f0 z0) (by positivity)) (by rw [add_assoc]; exact add_le_add le_rfl z1) s₂]
end MoulinBlock.Active
