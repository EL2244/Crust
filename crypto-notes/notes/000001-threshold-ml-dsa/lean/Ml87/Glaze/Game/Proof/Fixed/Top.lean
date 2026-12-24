import Ml87.Glaze.Game.Proof.Fixed.Plan
import Ml87.Glaze.JointTest.Proof.NonceMatrix
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Smoothing.Proof.Image
import Common.OracleGames.Proof.CountLaw
-- A copy of `Glaze.Game.Proof.Fixed.Top` at the constants of ML-DSA-87.
/-! # Samplers in fixed point: the claims from their parts -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
open scoped Matrix ENNReal
variable {Γ : Setting}

theorem calls_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (hg : ∀ x, (g x).Calls o' (o x).toNat) {p : Prog Q R α} {m : ℕ} (h : Law.Calls o p m) : Law.Calls o' (p.via g) m := by
  induction p generalizing m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have key : ∀ (q : Prog Q' R' (R x)) (a b : ℕ), q.Calls o' a → a ≤ b → (∀ r, Law.Calls o' ((k r).via g) (b - a)) →
        Law.Calls o' (q.bind fun r => (k r).via g) b := fun q => by
      induction q with
      | ret r => exact fun a b _ _ h => Law.calls_mono (h r) (Nat.sub_le ..)
      | draw p f ih => exact fun a b c l h y _ => ih y a b (c y) l h
      | ask y f ih =>
        exact fun a b c l h => ⟨c.1.trans l, fun r => ih r _ _ (c.2 r) (Nat.sub_le_sub_right l _) fun r => by
          have := c.1; rw [show b - (o' y).toNat - (a - (o' y).toNat) = b - a by omega]; exact h r⟩
    exact key _ _ _ (hg x) h.1 fun r => ih r (h.2 r)

theorem recastCounts : RecastCounts := fun Γ D n A h x =>
  ⟨calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).1,
    calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).2⟩

theorem exists_recast (D D' : Draws Γ.Δ Γ.R) {α : Type} (A : Adversary D.scheme α) :
    ∃ A' : Adversary D'.scheme α, D'.recast A' = D.recast A := by
  let move (x : Move D'.scheme) : Prog (Move D'.scheme) Move.Reply x.Reply := call x
  refine ⟨fun (pub, st) => (A (pub, fun i => (st i).map fun s => (s.1, {}))).via fun
    | .oracle x => move (.oracle x) | .step i run x => move (.step i run x) | .ideal c x => move (.ideal c x)
    | .corrupt _ => pure none, funext fun ⟨pub, st⟩ => ?_⟩
  simp only [Draws.recast, via_via, Option.map_map]
  congr 1
  funext x; cases x <;> rfl

theorem odds_le_one {ι : Type} {R : Rotation} {ρ : Row} (Δ : Dealer ρ) (K : Kit R) (p : Over ι R Prop) : K.odds Δ p ≤ 1 := event_le_one ..

theorem redrawn_of (hF : Factors) (hC : Copies) (hU : Composes) : Redrawn := by
  intro Γ D C n Qr A ε a d sound e0 ha d0 near
  obtain ⟨env, count, eq⟩ := hF Γ C n Qr sound
  obtain ⟨A', hA⟩ := exists_recast D (.exact Γ.Δ Γ.R) A
  have a0 : 0 < a := by linarith
  have θ0 : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact ha
  have θ1 : 1 - 1 / a ≤ 1 := sub_le_self _ (by positivity)
  rw [eq, ← hA, ← hC, eq, hA, redrawn]
  set N := n.Qa * honest C
  set E := kit (Draws.exact Γ.Δ Γ.R)
  let Good (x : Rho × Mat) := Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 x.2
  have top {K : Kit Γ.R} {p : Over (Slot Γ) Γ.R Prop} : K.odds Γ.Δ p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (odds_le_one ..)
  have one (x : Rho × Mat) : (kit D x.2).odds Γ.Δ (env (D.recast A) x) ≤ ind (¬ Good x) + (.ofReal (N * ε) +
      .ofReal (exp (N * d)) * (E x.2).odds Γ.Δ (env (D.recast A) x) ^ (1 - 1 / a)) := by
    by_cases g : Good x
    swap; · exact le_add_right ((odds_le_one ..).trans_eq (ind_pos g).symm)
    have := Nonempty.intro (D.listed 0)
    have := Nonempty.intro (D.committed 0)
    choose! l c e₁ e₂ h using fun (y : Rest) κ (p : Γ.Δ.Uses y.1 ∧ (Γ.row y.1).Passes y.2 κ) => near y.1 p.1 x.2 y.2 κ g p.2
    have := hU _ Γ.ρ Γ.Δ Γ.R (kit D x.2) (E x.2) (fun y κ => l y κ κ) (fun y κ => c y κ x.2 y.2) ε a d N _ e0 ha d0 (count (D.recast A) x)
      fun y κ p => ⟨e₁ y κ, e₂ y κ, h y κ p⟩
    refine le_add_left ?_
    rw [← ENNReal.ofReal_toReal top, ← ENNReal.ofReal_toReal (a := (E x.2).odds ..) top,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have bad : mean (Common.unif (Rho × Mat)) (fun x => ind (¬ Good x)) ≤ .ofReal (2⁻¹ ^ 290) := by
    rw [mean_unif_prod, inv_pow, ← one_div, Common.Smoothing.ofReal_half_pow]
    exact mean_le _ fun _ _ => JointTest.Proof.goodMatrices
  set y := mean (Common.unif (Rho × Mat)) fun x => (E x.2).odds Γ.Δ (env (D.recast A) x)
  have ty : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => odds_le_one ..)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((mean_mono _ fun x _ => one x).trans ?_)
  rw [mean_add, mean_add, mean_const, mean_mul, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg θ0.le, ENNReal.ofReal_toReal ty]
  exact add_le_add bad (add_le_add_right (mul_le_mul_right (mean_rpow_le _ _ θ0 θ1) _) _)

theorem rpow_le_of {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (hy : 0 ≤ y) (e : x * n = -k) (h : (2 ^ k)⁻¹ ≤ y ^ n) : (2 : ℝ) ^ x ≤ y := by
  refine le_of_pow_le_pow_left₀ hn hy ?_
  rwa [← rpow_natCast ((2 : ℝ) ^ x), ← rpow_mul zero_le_two, e, rpow_neg zero_le_two, rpow_natCast]
theorem le_rpow_of {x y : ℝ} (n k : ℕ) (hn : n ≠ 0) (e : x * n = -k) (h : y ^ n ≤ (2 ^ k)⁻¹) : y ≤ (2 : ℝ) ^ x := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rwa [← rpow_natCast ((2 : ℝ) ^ x), ← rpow_mul zero_le_two, e, rpow_neg zero_le_two, rpow_natCast]
theorem split_rpow (x : ℝ) (k : ℕ) : (2 : ℝ) ^ (x - k) = 2 ^ x * 2⁻¹ ^ k := by
  rw [rpow_sub two_pos, rpow_natCast, inv_pow, div_eq_mul_inv]

theorem priceFigures : PriceFigures := by
  have a := rpow_le_of (x := -0.35) (y := 0.7846) 20 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := rpow_le_of (x := -0.36) (y := 0.7792) 25 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := rpow_le_of (x := -0.4) (y := 0.7579) 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := le_rpow_of (x := -0.5) (y := 0.7071) 2 1 (by norm_num) (by norm_num) (by norm_num)
  have e := le_rpow_of (x := -0.8) (y := 0.5743) 5 4 (by norm_num) (by norm_num) (by norm_num)
  have d' := rpow_le_of (x := -0.5) (y := 0.7072) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e' := rpow_le_of (x := -0.8) (y := 0.5744) 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p (x : ℝ) : (0 : ℝ) < 2 ^ x := by positivity
  unfold PriceFigures price
  rw [show (-47.35 : ℝ) = -0.35 - (47 : ℕ) by norm_num, show (-81.36 : ℝ) = -0.36 - (81 : ℕ) by norm_num,
    show (-44.4 : ℝ) = -0.4 - (44 : ℕ) by norm_num, show (-80.5 : ℝ) = -0.5 - (80 : ℕ) by norm_num,
    show (-80.8 : ℝ) = -0.8 - (80 : ℕ) by norm_num]
  simp only [split_rpow]
  refine ⟨le_trans (b := 1.004 * 64 * (2⁻¹ ^ 44 + 0.7846 * 2⁻¹ ^ 47) ^ 2 + 0.7792 * 2⁻¹ ^ 81) (by gcongr)
      (le_trans (b := 0.7071 * 2⁻¹ ^ 80) (by norm_num) (by gcongr)),
    le_trans (b := 1.004 * 64 * (0.7579 * 2⁻¹ ^ 44 + 0.7846 * 2⁻¹ ^ 47) ^ 2 + 0.7792 * 2⁻¹ ^ 81) (by gcongr)
      (le_trans (b := 0.5743 * 2⁻¹ ^ 80) (by norm_num) (by gcongr)),
    le_trans (b := 2 ^ 72 * 9 * (0.7072 * 2⁻¹ ^ 80)) (by gcongr) (by norm_num),
    le_trans (b := 2 ^ 72 * 9 * (0.5744 * 2⁻¹ ^ 80)) (by gcongr) (by norm_num)⟩

theorem price_nonneg (e : ℝ) : 0 ≤ price e := by unfold price; positivity

theorem sampled_of (hR : Redrawn) (hP : Priced) : Sampled := fun Γ P e C n Qr A _ sized sound e0 e1 meets cnt =>
  ⟨hR Γ _ C n Qr A _ _ _ sound (by positivity) (by norm_num) (price_nonneg e) fun t u => hP _ (sized t) _ (P.row t) e e0 e1 (meets t u),
    recastCounts Γ _ n A cnt⟩

theorem redrawn_mono (N : ℕ) (ε d : ℝ) {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) : redrawn N ε 16384 d x ≤ redrawn N ε 16384 d y := by
  unfold redrawn; gcongr

theorem sampledUnforgeable_of (hS : Sampled) (hU : Unforgeable) : SampledUnforgeable := by
  intro Γ P e C n Qr A row sized sound e0 e1 meets cnt U j sp sub
  obtain ⟨a, c⟩ := hS Γ P e C n Qr A row sized sound e0 e1 meets cnt
  obtain ⟨b, f⟩ := hU Γ C n Qr U j _ sp sub c
  exact ⟨a.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg b), f⟩

theorem inPrint_of (hS : Sampled) (hU : Printed) {P : Routine Γ.Δ Γ.R} {C : Finset (Party Γ.ρ)} {e H d f₀ f c b : ℝ} {k : ℕ}
    (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (meets : P.Meets e) (few : Γ.ρ ∈ rows → (honest C : ℝ) ≤ H) (cost : price e ≤ d)
    (small : H * 2⁻¹ ^ 209 ≤ 1 / 2 ^ k) (big : exp (2 ^ 72 * H * d) ≤ f₀) (f1 : f₀ ≤ f) (f2 : f₀ ≤ 2 ^ c) (sum : c + 192 / 16384 + 0.41 ≤ b) :
    P.InPrint C k f b := by
  intro n Qr U j A sp sub cnt cap B
  obtain ⟨a, cn⟩ := hS Γ P _ C n Qr A sp.row sp.sized sp.dealer e0 e1 meets cnt
  refine (a.trans (redrawn_mono _ _ _ ENNReal.toReal_nonneg (hU Γ C n Qr U j _ sp sub cn cap))).trans ?_
  have qa : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast sp.caps.counts.1
  have R1 : 1 ≤ n.R := sp.caps.counts.2.2.2.2.2
  have h7 := few sp.row
  have H0 : 0 ≤ H := (Nat.cast_nonneg _).trans h7
  have e16 : exp ((n.Qa * honest C : ℕ) * price e) ≤ f₀ := by
    refine (exp_le_exp.2 ?_).trans big
    push_cast
    exact mul_le_mul (mul_le_mul qa h7 (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)) cost (price_nonneg _)
      (mul_nonneg (pow_nonneg zero_le_two _) H0)
  have f0 : 0 ≤ f₀ := (exp_pos _).le.trans e16
  unfold redrawn
  set s : ℝ := n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165
  set y : ℝ := max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
  have s0 : 0 ≤ s := add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (rpow_nonneg zero_le_two _))
    (div_nonneg (Nat.cast_nonneg _) (rpow_nonneg zero_le_two _))) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))
  have y1 : (2⁻¹ : ℝ) ^ 192 ≤ y := le_max_left ..
  clear_value s y
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) y1
  have k1 : 1 ≤ 2 ^ (0.41 : ℝ) * n.R := one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) R1
  have sub := rpow_add_le_add_rpow (p := 1 - 1 / 16384) s0 (show 0 ≤ 2 ^ (0.41 : ℝ) * n.R * y by positivity) (by norm_num) (by norm_num)
  have low : (2 ^ (0.41 : ℝ) * n.R * y) ^ (1 - 1 / 16384 : ℝ) ≤ 2 ^ (0.41 : ℝ) * n.R * y * 2 ^ (192 / 16384 : ℝ) := by
    have z : (2⁻¹ : ℝ) ^ 192 ≤ 2 ^ (0.41 : ℝ) * n.R * y := y1.trans (le_mul_of_one_le_left y0.le k1)
    rw [rpow_sub (by positivity), rpow_one, div_eq_mul_inv, ← rpow_neg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_nonpos (by positivity) z (by norm_num)).trans_eq ?_) (by positivity)
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]; norm_num
  have fac : f₀ * 2 ^ (192 / 16384 : ℝ) * 2 ^ (0.41 : ℝ) ≤ (2 : ℝ) ^ b := by
    refine le_trans (b := 2 ^ c * 2 ^ (192 / 16384 : ℝ) * 2 ^ (0.41 : ℝ)) (by gcongr) ?_
    rw [← rpow_add two_pos, ← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two sum
  have t1 : ((n.Qa * honest C : ℕ) : ℝ) * 2⁻¹ ^ 209 ≤ n.Qa / 2 ^ k := by
    push_cast
    have q0 := Nat.cast_nonneg (α := ℝ) n.Qa
    calc _ ≤ (n.Qa : ℝ) * H * 2⁻¹ ^ 209 := by gcongr
      _ ≤ (n.Qa : ℝ) * (1 / 2 ^ k) := by rw [mul_assoc]; gcongr
      _ = _ := by ring
  have t2 := mul_le_mul e16 (sub.trans (add_le_add_right low _)) (by positivity) f0
  have t3 := mul_le_mul_of_nonneg_right fac (show 0 ≤ n.R * y by positivity)
  have t4 := mul_le_mul_of_nonneg_right f1 (show 0 ≤ s ^ (1 - 1 / 16384 : ℝ) by positivity)
  generalize (2⁻¹ : ℝ) ^ 290 = z
  nlinarith

theorem exp_le_of {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : 1 + x + x ^ 2 / 2 + x ^ 3 * (2 / 9) ≤ y) : exp x ≤ y := by
  have := (abs_le.1 (Real.exp_bound (x := x) (by rwa [abs_of_nonneg x0]) (n := 3) (by norm_num))).2
  simp only [sum_range_succ, range_zero, sum_empty, abs_of_nonneg x0] at this
  norm_num [Nat.factorial] at this
  linarith
theorem le_root_two {y : ℝ} (n : ℕ) (hn : n ≠ 0) (h : y ^ n ≤ 2) : y ≤ 2 ^ (1 / n : ℝ) :=
  le_of_pow_le_pow_left₀ hn (by positivity) (by
    rwa [← rpow_natCast ((2 : ℝ) ^ (1 / n : ℝ)), ← rpow_mul zero_le_two, one_div_mul_cancel (Nat.cast_ne_zero.2 hn), rpow_one])
theorem finer : (2 : ℝ) ^ (-44.4 : ℝ) ≤ 2⁻¹ ^ 44 := by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

theorem sampledPrinted_of (hS : Sampled) (hU : Printed) : SampledPrinted := by
  intro Γ P C
  have p := priceFigures
  have q (x : ℝ) : (0 : ℝ) < 2 ^ x := by positivity
  refine ⟨fun meets => inPrint_of hS hU (H := 25) (f₀ := 1.0716) (c := 1 / (10 : ℕ)) (by positivity) (by norm_num) meets (fun row => ?_) p.1
      (by norm_num) ?_ (by norm_num) (le_root_two 10 (by norm_num) (by norm_num)) (by norm_num),
    fun meets few => inPrint_of hS hU (H := 9) (f₀ := 1.0213) (c := 1 / (32 : ℕ)) (by positivity) (finer.trans (by norm_num)) meets
      (fun _ => by exact_mod_cast few) p.2.1 (by norm_num) ((exp_le_exp.2 p.2.2.2).trans (exp_le_of (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (le_root_two 32 (by norm_num) (by norm_num)) (by norm_num)⟩
  · exact_mod_cast (min_le_right ..).trans ((Nat.sub_le ..).trans ((by decide : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row))
  · have d' := rpow_le_of (x := -0.5) (y := 0.7072) 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (exp_le_exp.2 ?_).trans (exp_le_of (x := 0.06907) (by norm_num) (by norm_num) (by norm_num))
    rw [show (-80.5 : ℝ) = -0.5 - (80 : ℕ) by norm_num, split_rpow]
    exact le_trans (b := 2 ^ 72 * 25 * (0.7072 * 2⁻¹ ^ 80)) (by gcongr) (by norm_num)

theorem Meets.mono {ρ : Row} {R : Rotation} {P : RowRoutine ρ R} {e e' : ℝ} (h : P.Meets e) (e0 : 0 ≤ e) (l : e ≤ e') : P.Meets e' :=
  ⟨h.direction, h.radius, h.base, fun x κ p => (h.keyed x κ p).imp fun _ m => ⟨m.1, fun z ω s hs u g =>
    ⟨fun n hn r => ⟨((m.2 z ω s hs u g).1 n hn r).1, ((m.2 z ω s hs u g).1 n hn r).2.trans (pow_le_pow_left₀ e0 l 2)⟩, (m.2 z ω s hs u g).2⟩⟩⟩

theorem programsMeet_of (hN : NormalCells) (hL : LatentProgram) (hS : ScoreProgram) (hC : CentreProgram) (hB : BaseProgram) :
    ProgramsMeet := by
  intro ρ row σ sharp
  refine ⟨fun z l => (hL ρ σ sharp z l).1, fun f ω s hs u => sharp.radius s hs u, hB ρ row, fun x κ pass => ?_⟩
  obtain ⟨M, fills, centre⟩ := hC ρ row σ sharp x κ pass
  refine ⟨M, fills, fun z ω s hs u l => ?_⟩
  obtain ⟨g1, g2⟩ := (hL ρ σ sharp z l).2 ω s hs u
  refine ⟨fun n _ reg => ⟨fun i => sharp.keep _, centre _ _ n g1 g2 reg⟩, fun c fit => ?_⟩
  obtain ⟨s1, s2⟩ := hS ρ row x κ c _ _ pass fit g1 g2
  refine ⟨s1, fun v kept => ⟨σ.normal v / 2 ^ 80, sharp.normal v kept, s2 _ ?_⟩⟩
  obtain ⟨W, -, mass, cell⟩ := hN
  obtain ⟨t, rfl⟩ : ∃ t, W t = v := by
    by_contra no
    have := mass v
    rw [Set.eq_empty_of_forall_notMem (s := W ⁻¹' {v}) fun t ht => no ⟨t, ht⟩, MeasureTheory.measure_empty] at this
    exact absurd this.symm (by simp)
  obtain ⟨a, b⟩ := (cell t).1 kept
  have c := abs_le.1 (sharp.normal _ kept)
  have a := abs_le.1 a
  have b := abs_le.1 b
  have : |(σ.normal (W t) : ℝ)| ≤ 12 * 2 ^ 80 := by
    rw [← div_le_iff₀ (by positivity), ← abs_of_pos (a := (2 : ℝ) ^ 80) (by positivity), ← abs_div, abs_le]
    have p : (2⁻¹ : ℝ) ^ 78 ≤ 0.1 := by norm_num
    have q : (2⁻¹ : ℝ) ^ 98 ≤ 0.1 := by norm_num
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  exact_mod_cast this

end Glaze.Game.Fixed
