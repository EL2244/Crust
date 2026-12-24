import Glaze.Game.Quantum.Proof.Whole.Join
import Glaze.Game.Quantum.Proof.Whole.Solvers
import Glaze.Game.Quantum.Proof.Sessions.Circuits
/-! # The layers joined: where the bound is void, who is covered, and the named circuits -/
noncomputable section
namespace Glaze.Game.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest _root_.Quantum _root_.Quantum.Lifting Real
open JointTest.Quantum (firstKnown firstMoved lastPair lastCheck lastTarget)

set_option exponentiation.threshold 600 in
theorem round_low {q d h m cap : ℕ} (ε : ℝ) (H : 2 ^ 125 ≤ q + h) : 1 / 4 ≤ roundLoss q d h m cap ε := by
  have s : (2 : ℝ) ^ 125 ≤ (q : ℝ) + digestReads h m cap := by
    exact_mod_cast (show 2 ^ 125 ≤ q + digestReads h m cap by unfold digestReads argumentCalls; omega)
  have r : (1 : ℝ) / 2 ^ 129 ≤ √(shifting q h m cap) := le_sqrt_of_sq_le (by
    have : (0 : ℝ) ≤ extractions m := Nat.cast_nonneg _
    rw [shifting, le_div_iff₀ (by positivity)]; norm_num at s ⊢; linarith)
  have a : (3 / 8 : ℝ) ≤ 6 * ((q : ℝ) + digestReads h m cap) * √(shifting q h m cap) :=
    le_trans (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num)) r (by positivity) (by positivity))
  have b : (4 / 3 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have c : 0 ≤ π * √((d : ℝ) * q * ε) := by positivity
  have e := mul_le_mul b (le_add_of_nonneg_of_le c a) (by norm_num) (sqrt_nonneg _)
  refine le_trans (by norm_num) (pow_le_pow_left₀ (a := 1 / 2) (by norm_num) (le_add_of_le_of_nonneg ?_ (sqrt_nonneg _)) 2)
  exact le_trans (by norm_num) e
theorem plain_low {q d h m cap : ℕ} (H : 2 ^ 125 ≤ q + h) : 1 ≤ proofPlain q d h m cap := by
  have a := round_low (d := d) (m := m) (cap := cap) (2⁻¹ ^ 206) H
  have b := round_low (d := d) (m := m) (cap := cap) (2⁻¹ ^ 219) H
  have c := round_low (d := d) (m := m) (cap := cap) (2⁻¹ ^ 217) H
  have e := round_low (d := d) (m := m) (cap := cap) (2⁻¹ ^ 198) H
  have z : (0 : ℝ) ≤ digestReads h m cap / 2 ^ 192 + 17 * (((q : ℝ) + digestReads h m cap) * m / 2 ^ 384) +
    ((q : ℝ) + challengeReads h m) * m / 2 ^ 6000 + (18 * (m : ℝ)) ^ 2 / 2 ^ 512 := by positivity
  simp only [proofPlain]
  linarith only [a, b, c, e, z]
theorem root_low {q d h m cap : ℕ} (H : 2 ^ 190 ≤ d * q) : 1 ≤ proofRoot q d h m cap := by
  have dq : (2 : ℝ) ^ 190 ≤ (d : ℝ) * q := by exact_mod_cast H
  have a : (1 / 2 : ℝ) ≤ √((d : ℝ) * q / 2 ^ 192) := le_sqrt_of_sq_le (by rw [le_div_iff₀ (by positivity)]; linarith only [dq])
  have z : 0 ≤ 17 * √(((q : ℝ) + digestReads h m cap) * m / 2 ^ 384) + √(((q : ℝ) + challengeReads h m) * m / 2 ^ 6000) +
    8 * ((q : ℝ) + digestReads h m cap) * √(extractions m / 2 ^ 384) := by positivity
  simp only [proofRoot]
  linarith only [a, z]
theorem wholeVoid : WholeVoid := by
  intro Γ n Qr q d h M x fit hx big
  have fit' : Γ.Fits (lowered n M) := ⟨fit.row, fit.dealer, fit.chances, fit.covers, fit.order⟩
  have b := bound_nonneg fit' (lowGains q d h M) Γ.ρ.m hx
  have r₁ : 0 ≤ rootTerm (lowered n M) (lowGains q d h M) Γ.ρ.m :=
    add_nonneg (mul_nonneg zero_le_two (sqrt_nonneg _)) (mul_nonneg zero_le_two (sqrt_nonneg _))
  have p₁ : 0 ≤ plainTerm (lowered n M) (lowGains q d h M) Γ.ρ.m := by
    simp only [plainTerm, lowGains, overCheck, Gains.under, sharp, Gains.quantum, collisionBound, _root_.Quantum.Hybrid.factor]
    positivity
  have r₂ : 0 ≤ poolRoot q d (h + 2 ^ 21 * M) (2 ^ 5 * M) Γ.ρ.N Qr := by unfold poolRoot; positivity
  have p₂ : 0 ≤ poolPlain q (h + 2 ^ 21 * M) (2 ^ 5 * M) Γ.ρ.N Qr := by unfold poolPlain; positivity
  have loss : 0 ≤ poolLoss { n with q := 2 ^ 25 * (2 ^ 5 * M + 1), qM := 2 ^ 5 * M } Qr Γ.ρ.N := by unfold poolLoss; positivity
  have r₃ : 0 ≤ proofRoot q d h (2 ^ 5 * M) (Γ.ρ.N * n.Qa) := by unfold proofRoot; positivity
  refine one_le_pow₀ (big.elim (fun H => le_add_of_nonneg_of_le (sqrt_nonneg _) ?_) fun H => le_add_of_le_of_nonneg (one_le_sqrt.2 ?_) ?_)
  · have := root_low (h := h) (m := 2 ^ 5 * M) (cap := Γ.ρ.N * n.Qa) H
    unfold wholeRoot; linarith only [this, r₁, r₂]
  · have := plain_low (d := d) (m := 2 ^ 5 * M) (cap := Γ.ρ.N * n.Qa) H
    unfold wholePlain; linarith only [this, b, p₁, p₂, loss]
  · unfold wholeRoot; linarith only [r₁, r₂, r₃]

theorem wholeMet : WholeMet := by
  refine fun Γ => ⟨tabled_random _ _, fun _ _ _ => tabled_random _ _, fun O RO S => ⟨fun N => ?_, fun A h M c => ?_⟩⟩
  · rintro (x | _ | _ | _) s hx
    · exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    all_goals cases hx
  · have keep {α : Type} (f : Bool → Bool) {p : Prog (Move S) Move.Reply α} {n} (u : Law.Calls (fun y => f y.isOracle) p n) :
        Law.Calls (fun y => f (Sum.elim Move.isOracle (fun _ : Empty => true) y)) (KeyOnly.up p) n := by
      induction p generalizing n with
      | ret a => trivial
      | draw l k ih => exact fun b hb => ih b (u b hb)
      | ask x k ih => exact ⟨u.1, fun r => ih r (u.2 r)⟩
    let B : Quantal S Nothing := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => _root_.Quantum.after (KeyOnly.up (A i)) .ret⟩
    have e (i) : B.shadow i = KeyOnly.up (A i) := (shadow_after ..).trans (bind_ret _)
    refine ⟨B, funext fun i => (congrArg (aside _) (e i)).trans (KeyOnly.aside_up ..), ⟨by simp [B, mass], fun i =>
      caps_after.2 (Law.spends_of_calls (keep id (c i).1) le_rfl fun _ _ _ => trivial)⟩, fun i => ?_⟩
    exact (congrArg (Law.Calls _ · M) ((skel_after ..).trans (bind_ret _))).mpr (keep not (c i).2)

theorem wholeNamed : WholeNamed := by
  intro Γ n Qr C U j Z V _ ν 𝒜 q d h M fit tame sub c B run
  let A := player (lowered n M) C U j (realize C n.Qa n.Qs Qr ((stacked n Qr C 𝒜).plays (stackedLaw ν)))
  obtain ⟨-, calls, forms⟩ := JointTest.Quantum.solvers (Γ.test U n.Z) n.counts
  obtain ⟨f₀, -, f₂, f₃⟩ := forms A
  have kept {J β : Type} (pre : J → PMF (Deal Γ.ρ × Public)) (last : Bytes × Sig → Public → P β) (e : ℕ)
      (few : ∀ r k, Law.Calls (fun _ => true) (last r k) e) (i) : Prog.Same (JointTest.Quantum.solver n.counts pre last A i) (run _ _ pre last i) := by
    obtain ⟨eq, -, same⟩ := wholeSolvers Γ n Qr C U j Z V ν 𝒜 q d h M fit tame sub c J β pre last e few
    exact eq ▸ same i
  have k₀ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastPair 0 fun r k => (calls r k).1
  have k₁ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastCheck 4 fun r k => (calls r k).2.1
  have k₂ {J : Type} (pre : J → PMF (Deal Γ.ρ × Public)) := kept pre lastTarget 3 fun r k => (calls r k).2.2
  have target (known : PMF (Deal Γ.ρ)) : World.rom.stmsis65 (solving known B) =
      World.rom.stmsis65 (curry (run _ _ (firstKnown known) lastTarget)) :=
    Prog.Same.pr (.right _ fun a => .right _ fun t => .left (Prog.Same.trans (f₂ _ _ _) (k₂ _ _)) _) _
  refine ⟨JointTest.Proof.pr_same (.right _ fun a => .right _ fun y => .left (Prog.Same.trans (f₀ _ _) (k₀ _ _)) _), ?_, calls⟩
  unfold hardness hardnessBy
  split_ifs
  · refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (Prog.Same.pr ?_ _) (Prog.Same.pr ?_ _)) (target _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) (k₁ _ _)
    · exact .right _ fun a => .right _ fun y => Prog.Same.trans (f₃ _ Deal.secret _ _) (k₁ _ _)
  · have grid (r a b) : Prog.Same (do let o ← sample (toOpen U r); accepting B o.1 a (b + image a.2 o.2)) (run _ _
        (fun y : Pair × Public => (toOpen U y.1).map fun o => (o.1, y.2.1, y.2.2 + image y.2.1.2 o.2)) lastCheck (r, a, b)) :=
      (Sessions.moved_form (T := Γ.test U n.Z) n.counts A (toOpen U) r a b).trans (k₁ _ (r, a, b))
    refine congrArg (_ * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (JointTest.Proof.pr_same ?_) (JointTest.Proof.pr_same ?_)) (target _))
    · exact .right _ fun a => .right _ fun y => grid _ _ _
    · exact .right _ fun a => .right _ fun y => .right _ fun t => grid _ _ _

end Glaze.Game.Quantum.Whole
