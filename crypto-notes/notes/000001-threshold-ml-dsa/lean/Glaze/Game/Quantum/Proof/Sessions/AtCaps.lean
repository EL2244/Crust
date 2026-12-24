import Glaze.Game.Quantum.Statement.AtCaps
import Glaze.Game.Quantum.Proof.Sessions.Circuits
import Glaze.Game.Quantum.Proof.Sessions.Top
import Quantum.Proof.Side
/-! # Sessions against quantum calls: keyed circuits, and the bound in one line -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum Real

theorem keyed_shadow {I Q Z α : Type} {R : Q → Type} {W : Z → Type} (B : Attacker I (Q ⊕ Z) (Two R W) α) (F : Family W) (i : I) :
    (B.keyed F.key F.value).shadow i = (sample F.key >>= fun k => fixSide (F.value k) (B.shadow i)) := by
  simp only [Attacker.keyed, Attacker.shadow, Tree.shadow]
  exact congrArg (Prog.draw _) (funext fun k => shadow_fixSide _ _ _)
section
variable {Q Z α β : Type} {R : Q → Type} {W : Z → Type}
theorem fix_up (g : (z : Z) → W z) (p : Prog Q R α) : fixSide g (p.via fun x => call (R := Two R W) (.inl x)) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem low_up (ν : (z : Z) → PMF (W z)) (p : Prog Q R α) (T) : low ν (p.via fun x => call (R := Two R W) (.inl x)) T = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem low_then (ν : (z : Z) → PMF (W z)) (p : Prog (Q ⊕ Z) (Two R W) α) (f : α → Prog Q R β) (T) :
    low ν (p.bind fun a => (f a).via fun x => call (R := Two R W) (.inl x)) T = (low ν p T).bind f := by
  induction p generalizing T with
  | ret a => exact low_up ν _ T
  | draw p k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    rcases x with x | z
    · exact congrArg _ (funext fun r => ih r T)
    · show low ν (.ask (.inr z) fun r => (k r).bind fun a => (f a).via fun x => call (R := Two R W) (.inl x)) T = _
      cases h : T z with
      | some v => rw [low_some ν _ h, low_some ν _ h]; exact ih v T
      | none => rw [low_none ν _ h, low_none ν _ h]; exact congrArg _ (funext fun v => ih v _)
theorem key_first {A B K : Type} (E : Env Q R) (a : PMF A) (b : PMF B) (κ : PMF K) (X : A → B → K → Prog Q R Prop) :
    E.Pr (.draw a fun x => .draw b fun y => .draw κ fun k => X x y k) = E.Pr (.draw κ fun k => .draw a fun x => .draw b fun y => X x y k) := by
  unfold Env.Pr Env.law
  congr 3; funext s; congr 1
  show (a.bind fun x => b.bind fun y => κ.bind fun k => lawWith E.answer (X x y k) s) =
    κ.bind fun k => a.bind fun x => b.bind fun y => lawWith E.answer (X x y k) s
  simp only [PMF.bind_comm b κ]; exact PMF.bind_comm a κ _
end
theorem keyOnly_keyed {K Z : Type} {W : Z → Type} (deal : PMF (K × Pair)) (ν : (z : Z) → PMF (W z))
    (B : Attacker (K × Public) (Bytes ⊕ Z) (Two (fun _ => Out) W) (Bytes × Sig)) (F : Family W) :
    keyOnly deal (Function.curry fun i => aside ν (B.shadow i)) = keyOnly deal (Function.curry (B.keyed F.key F.value).shadow) +
      F.gap World.rom.env ν (keyGame deal B.shadow) := by
  unfold keyOnly Family.gap
  rw [← World.rom_pr, ← World.rom_pr]
  have l : World.rom.env.Pr (aside ν (keyGame deal B.shadow)) = World.rom.env.Pr (.draw (Common.unif (Rho × Mat)) fun a => .draw deal fun d =>
      (aside ν (B.shadow (d.1, a, image a.2 d.2))).bind fun r => accepts call 55 (.of a (image a.2 d.2)) r.1 r.2) := by
    congr 1
    refine (aside_eq_low (Q := Bytes) (R := fun _ => Out) ..).trans ?_
    refine congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun d => ?_))
    exact (low_then (Q := Bytes) (R := fun _ => Out) ν _ _ _).trans (by rw [aside_eq_low])
  have r : World.rom.env.Pr (sample F.key >>= fun k => fixSide (F.value k) (keyGame deal B.shadow)) =
      World.rom.env.Pr (.draw (Common.unif (Rho × Mat)) fun a => .draw deal fun d =>
        ((B.keyed F.key F.value).shadow (d.1, a, image a.2 d.2)).bind fun r => accepts call 55 (.of a (image a.2 d.2)) r.1 r.2) := by
    simp only [keyed_shadow]
    refine Eq.trans ?_ (key_first World.rom.env _ deal F.key fun a d k =>
      (fixSide (F.value k) (B.shadow (d.1, a, image a.2 d.2))).bind fun r => accepts call 55 (.of a (image a.2 d.2)) r.1 r.2).symm
    congr 1
    refine congrArg (Prog.draw _) (funext fun k => congrArg (Prog.draw _) (funext fun a => congrArg (Prog.draw _) (funext fun d => ?_)))
    exact (fixSide_bind (Q := Bytes) (R := fun _ => Out) _ _ _).trans (congrArg _ (funext fun r => fix_up _ _))
  rw [l, r]
  exact (add_sub_cancel _ _).symm
theorem joinedAtCaps_of (all : AllJoined) : JoinedAtCaps := by
  intro Γ n C U j 𝒜 q d h M fit caps sub c hq hd hh hM
  have hm : Γ.ρ.m ≤ 7 := (by decide : ∀ ρ ∈ rows, ρ.m ≤ 7) _ fit.row
  obtain ⟨a, a', -⟩ := all Γ n C U j 𝒜 q d h M fit sub c
  obtain ⟨e, e', -⟩ := namedCircuits Γ n C U j 𝒜 q d h fit.row c
  have x₀ : 0 ≤ keyOnlyAt n C U j 𝒜 := ENNReal.toReal_nonneg
  have x₁ : 0 ≤ hardnessAt n C U j 𝒜 := x₀.trans (by rw [← e, ← e']; exact keyOnly_le_hardness fit U _)
  have s := le_sqrt_of_sq_le (sizes n q d h _ hq hd hh hM hm caps.counts.1 caps.counts.2.2.2.1).1
  have read {x : ℝ} (hx : 0 ≤ x) := (readAtCaps n q d h _ x caps hq hd hh hM hm hx fit.covers.1).trans_eq (by
    rw [max_eq_right (le_add_of_nonneg_of_le (add_nonneg hx (mul_nonneg n.Qa.cast_nonneg fit.covers.1)) (by norm_num))])
  exact ⟨le_trans a (add_le_add (sqrt_le_sqrt (read x₀)) s), le_trans a' (add_le_add (sqrt_le_sqrt (read x₁)) s)⟩
theorem keyedForger_of (all : JoinedAtCaps) : KeyedForger := by
  intro Γ n C U j 𝒜 q d h M fit caps sub c hq hd hh hM L F B g
  have e : keyOnlyAt n C U j 𝒜 = keyOnly (shownDeal U) (Function.curry B.shadow) + g := keyOnly_keyed _ _ _ F
  obtain ⟨w, -, keyed⟩ := (solvers Γ n C U j _ _ .pure JointTest.Quantum.lastPair 0 fit.row fun _ _ => trivial).2 𝒜 q d h c
  refine ⟨e, (all Γ n C U j 𝒜 q d h M fit caps sub c hq hd hh hM).1.trans ?_, (keyed _ F.key F.value).1, w⟩
  have k := keyOnly_le_hardness fit U (Function.curry B.shadow)
  have R : 0 ≤ n.R := zero_le_one.trans caps.counts.2.2.2.2.2
  rw [e]; gcongr
theorem crossed : Crossed := by
  intro n h x b
  have form (q d m : ℕ) : x q d m = 2 * √(d * q * (m.choose 2 / 2 ^ 256)) + 2 * √(d * q * (1 / 2 ^ 256)) := by
    simp only [x, rootTerm, sharp, Gains.quantum, Nat.cast_one, one_mul]
  have up : (2 : ℝ) ^ (0.47 : ℝ) ≤ 1.42 := (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.47 : ℝ) ≤ 1 / 2)).trans (by
    rw [← sqrt_eq_rpow]; exact sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
  have low : (1.3 : ℝ) ≤ 2 ^ (0.47 : ℝ) := le_trans (by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by positivity) ?_
    rw [← rpow_natCast _ 5, ← rpow_natCast _ 5, ← rpow_mul (by norm_num)]; norm_num)
    (rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (2 / 5 : ℝ) ≤ 0.47))
  refine ⟨fun q hq d hd m hm => ⟨fun R hR => ?_, fun R hR => ?_⟩, fun R hR => ?_, ?_⟩
  · have t : 2 * x q d m * _ ≤ _ := ((depths n h).1 q hq m hm).1 d hd (1 / 2 ^ 33) le_rfl
    have b₀ : 1 / 2 ^ 33 ≤ b R := div_le_div_of_nonneg_right
      (le_trans (by norm_num) (low.trans (le_mul_of_one_le_right (by positivity) hR))) (by positivity)
    have s := sqrt_le_sqrt b₀
    have s₀ : 0 < √(1 / 2 ^ 33 : ℝ) := by positivity
    have y : 2 * x q d m ≤ √(1 / 2 ^ 33 : ℝ) / 2 ^ 11 := by
      refine le_of_mul_le_mul_right ?_ s₀
      rw [div_mul_eq_mul_div, mul_self_sqrt (by positivity)]; exact t.trans (by norm_num)
    calc _ ≤ √(1 / 2 ^ 33 : ℝ) / 2 ^ 11 * √(b R) := by gcongr
      _ ≤ √(b R) / 2 ^ 11 * √(b R) := by gcongr
      _ = b R / 2 ^ 11 := by rw [div_mul_eq_mul_div, mul_self_sqrt (le_trans (by positivity) b₀)]
  · have small : b R / 4 ≤ 1 / 2 ^ 33 := by
      have : (2 : ℝ) ^ (0.47 : ℝ) * R ≤ 4 := (mul_le_mul_of_nonneg_left hR (by positivity)).trans (by linarith)
      simp only [b]; linarith
    have t := ((depths n h).1 q hq m hm).1 d hd _ small
    rw [sqrt_div' _ (by norm_num), show √(4 : ℝ) = 2 from sqrt_eq_iff_mul_self_eq_of_pos two_pos |>.2 (by norm_num)] at t
    change 2 * x q d m * _ ≤ _ at t
    linarith
  · have a : (4.58 / 2 ^ 32 : ℝ) ≤ √(((2 ^ 64 : ℕ) : ℝ) * (2 ^ 128 : ℕ) * ((Nat.choose 7 2 : ℕ) / 2 ^ 256)) :=
      le_sqrt_of_sq_le (by rw [show Nat.choose 7 2 = 21 from rfl]; norm_num)
    have a' : (1 / 2 ^ 32 : ℝ) ≤ √(((2 ^ 64 : ℕ) : ℝ) * (2 ^ 128 : ℕ) * (1 / 2 ^ 256)) := le_sqrt_of_sq_le (by norm_num)
    have c : (0.8 / 2 ^ 16 : ℝ) ≤ √(b R) := le_sqrt_of_sq_le (by
      have : 1.3 ≤ (2 : ℝ) ^ (0.47 : ℝ) * R := low.trans (le_mul_of_one_le_right (by positivity) hR)
      simp only [b]; linarith)
    rw [form]
    exact lt_of_lt_of_le (b := 2 * (2 * (4.58 / 2 ^ 32) + 2 * (1 / 2 ^ 32)) * (0.8 / 2 ^ 16)) (by norm_num) (by gcongr)
  · have a : √(((2 ^ 64 : ℕ) : ℝ) * (2 ^ 128 : ℕ) * (1 / 2 ^ 256)) = 1 / 2 ^ 32 := by
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]; norm_num
    have c : √((1 : ℝ) / 2 ^ 33) ≤ 1 / 2 ^ 16 := sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    rw [form, a, show Nat.choose 1 2 = 0 from rfl, Nat.cast_zero, zero_div, mul_zero, sqrt_zero]
    linarith
end Glaze.Game.Quantum.Sessions
