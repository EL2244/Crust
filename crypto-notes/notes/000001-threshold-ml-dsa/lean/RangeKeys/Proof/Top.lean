import RangeKeys.Proof.Plan
import Common.Hops.Main
/-! # The claims from the hops -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function

theorem nonempty_of_prog {Q α : Type} {R : Q → Type} [∀ x, Nonempty (R x)] (p : Prog Q R α) : Nonempty α := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw p k ih => exact ih p.support_nonempty.some
  | ask x k ih => exact ih (Classical.arbitrary _)
instance (G : Setting) : Nonempty (Pairs G) := let ⟨k⟩ := nonempty_of_prog G.Γ.keygen; ⟨fun _ => k⟩
theorem frame_nonempty (G : Setting) {σ : Type} (u : σ) : Nonempty (((Rho × Mat) × Pairs G) × State G × σ) :=
  ⟨((0, 0), Classical.arbitrary _), .empty, u⟩
theorem card_op : (Fintype.card Op : ℝ) = q ^ 17 := by simp [Op, ZMod.card]
theorem card_dig : Fintype.card Dig = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
theorem lift_mono (G : Setting) (v : Rules) (c : ℕ) {x y z : ℝ} (hz : 0 ≤ z) (h : x ≤ y)
    (hx : √z ≤ √(x + v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512) + v.hideE 1 c (1 / q ^ 17)
      + (G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17)) + v.hideX 1 c (1 / q ^ 17)) : z ≤ G.lift v c y := by
  rw [← Real.sq_sqrt hz]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (hx.trans ?_) 2
  gcongr
section
variable (h1 : Outer) (h2 : Reshares) (h3 : Seals) (h4 : Reads) (h5 : Guards) (h6 : Guesses) (h7 : Counts)
include h2 h3 h4 h5 h6 h7
theorem core_near (G : Setting) (E w) (hG : G.Fit E w) (𝒜 : Adversary G) (n m) (v : Rules) (hA : Asks 𝒜 n m)
    (hv : v.Bounds Move.isHash 𝒜) : let c := G.extra w n m
    √((realGame G).chance 𝒜) ≤ √(∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) + v.collide 2 c (1 / 2 ^ 512)
      + v.factor 1 c (2 ^ 512) + v.hideE 1 c (1 / q ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17)) + v.hideX 1 c (1 / q ^ 17) := by
  intro c
  obtain ⟨⟨p1, o1⟩, ⟨p2, o2⟩, -⟩ := h7 G E w hG 𝒜 n m hA
  have b1 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p1).1 (frame_nonempty G ()) 𝒜 v.toGains c o1 hv.1
  have b2 := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ p2).1 (frame_nonempty G fun _ => none) 𝒜 v.toGains c o2 hv.1
  have k := Hop.keys Op (Label G) (Label G) (fun _ => Dig × Cover G) Eq (sealLaw G) 1 ((naming E).run 𝒜) (v.toGains.under (max · 1) c)
    (fun x => card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; exact ha.2.trans hb.2.symm)
    (by convert b1 using 2 with x; cases x <;> rfl)
  have f := Hop.factors (Label G × Op) (Label G) Dig (fun _ => Cover G) Prod.fst ((reading E).run 𝒜) _ (2 ^ 512) false
    (by positivity) card_dig.ge b2
  have a2 := h2 G E w hG 𝒜
  have a3 := h3 G E w hG 𝒜
  have a4 := h4 G E w hG 𝒜
  have a5 := h5 G E w hG 𝒜 n m v.toGains hA hv.1
  have a6 := h6 G E w hG 𝒜
  simp only [Near, Gains.under, card_op, Nat.cast_one, max_self, one_mul, zero_add, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Bool.not_false] at k f
  refine (Real.sqrt_le_sqrt a2).trans (k.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  rw [← mul_assoc]
  linarith
include h1
theorem reduces_of : Reduces := fun G E w hG 𝒜 n m v hA hv => by
  refine ⟨(h1 G E w hG 𝒜 m hA.2).trans (add_le_add le_rfl
    (lift_mono G v _ (chance_nonneg _ _) le_rfl (core_near h2 h3 h4 h5 h6 h7 G E w hG 𝒜 n m v hA hv))), fun τ => ?_⟩
  obtain ⟨p, o, e, l⟩ := (h7 G E w hG 𝒜 n m hA).2.2 τ
  exact ⟨e ▸ rulesPass _ _ _ _ _ _ _ _ _ _ _ _ p (frame_nonempty G fun _ => none) 𝒜 v _ o hv, l⟩
variable (one : BoundRules)
include one
theorem signer_le (G : Setting) (E w) (hG : G.Fit E w) (W eS μ) (fit : G.signer.Fit W eS μ) (𝒜 : Adversary G) (n m)
    (v : Rules) (hA : Asks 𝒜 n m) (hv : v.Bounds Move.isHash 𝒜) : ∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) ≤
      G.U * v.set 2 (4 * G.L + 8 * m + 4 + G.extra w n m) G.L (G.L * μ) + lattice E 𝒜 W eS := by
  have r := (reduces_of h1 h2 h3 h4 h5 h6 h7 G E w hG 𝒜 n m v hA hv).2
  refine (sum_le_sum fun τ _ => one G.signer W eS μ fit _ m _ (r τ).2 (r τ).1).trans (le_of_eq ?_)
  simp only [lattice, Rules.under, add_assoc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul]
  rfl
theorem unforgeable_of : Unforgeable := fun G E w hG W eS μ fit 𝒜 n m v hA hv =>
  (h1 G E w hG 𝒜 m hA.2).trans (add_le_add le_rfl (lift_mono G v _ (chance_nonneg _ _)
    (signer_le h1 h2 h3 h4 h5 h6 h7 one G E w hG W eS μ fit 𝒜 n m v hA hv)
    (core_near h2 h3 h4 h5 h6 h7 G E w hG 𝒜 n m v hA hv)))
theorem quantumly_of : Quantumly := fun G E w hG W eS μ fit 𝒜 k d h n m hc hA =>
  unforgeable_of h1 h2 h3 h4 h5 h6 h7 one G E w hG W eS μ fit _ n m _ hA ((rulesMeet _ _ _ _ _).2 𝒜 k d h hc)
theorem classically_of : Classically := fun G E w hG W eS μ fit 𝒜 k n m hA hk => by
  intro c
  have hv := (rulesMeet _ _ _ _ _).1 𝒜 k hk
  have a := h1 G E w hG 𝒜 m hA.2
  have b := core_near h2 h3 h4 h5 h6 h7 G E w hG 𝒜 n m _ hA hv
  have s := signer_le h1 h2 h3 h4 h5 h6 h7 one G E w hG W eS μ fit 𝒜 n m _ hA hv
  have s0 : 0 ≤ ∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simp only [Rules.counted, Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul] at b s
  have pair (j : ℕ) : (0 : ℝ) ≤ j * (j - 1) := by rcases j with _ | j <;> simp; positivity
  have n1 := pair (2 * k + G.extra w n m); have n2 := pair (k + G.extra w n m)
  push_cast at n1 n2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ G.extra w n m := Nat.cast_nonneg _
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at b
  have t1 : (2 * k + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) +
      (k + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 ≤ c ^ 2 / (2 : ℝ) ^ 512 := by
    rw [mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [c]; nlinarith
  have t2 : (k + G.extra w n m) * (1 / (q : ℝ) ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * (q : ℝ) ^ 17) ≤
      (c + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 := by
    rw [mul_one_div, ← div_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    simp only [c]; nlinarith [sq_nonneg ((G.U : ℝ) * G.N * G.Λ)]
  have t3 : (G.U : ℝ) * ((2 * k + (4 * G.L + 8 * m + 4 + G.extra w n m)) * (G.L * μ)) =
      G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by simp only [c]; ring
  linarith
end
end RangeKeys
