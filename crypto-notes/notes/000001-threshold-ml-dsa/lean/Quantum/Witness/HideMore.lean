import Quantum.Witness.HideCase
import Quantum.Witness.Grover
import Common.Oracle
import Common.Prog
/-! # Controls for the depth, the term for classical calls and the stems, and the witness for Search -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset Matrix

/-! ## Two layers -/
/-- A layer, the reflection about the uniform vector, a layer and the test. -/
def twice (M : ℕ) : Attacker Unit (Fin M) (fun _ => Bool) Bool := ⟨regs M, vec (flat M), fun _ =>
  .layer {0} single (.act 0 (turn (vec (flat M))) fun _ => .layer {0} single (last (vec (flat M)) (· = 1)))⟩
theorem mass_turn {S : Regs} {u : S.Basis → ℂ} (hu : mass u = 1) (i) (ψ : S.Basis → ℂ) : mass (turn u i *ᵥ ψ) = mass ψ := by
  have := sum_mass_op (turn_keeps hu) ψ
  rwa [Fin.sum_univ_one] at this
theorem fixed_turn {Q α : Type} {R : Q → Type} {S : Regs} (g : (x : Q) → R x) (u ψ : S.Basis → ℂ) (k : Tree S Q R α) :
    fixed g ((Tree.act 0 (turn u) fun _ => k).shadow ψ) = fixed g (k.shadow (turn u 0 *ᵥ ψ)) :=
  PMF.bind_const (born (turn u) ψ) (fixed g (k.shadow (turn u 0 *ᵥ ψ)))
theorem twice_value {M : ℕ} [NeZero M] (b : Bool) (s : Fin M) : (fixed (spot M b s) ((twice M).shadow ()) true).toReal =
    if b then 1 - (1 - 4 / (M : ℝ) - (2 * (1 - 4 / (M : ℝ)) + 2) / (M : ℝ)) ^ 2 else (0 : ℝ) := by
  have hf (x : Fin M) := law_single (spot M b s) x
  change (fixed _ ((Tree.layer (S := regs M) {0} single _).shadow (vec (flat M))) true).toReal = _
  rw [fixed_layer _ hf, shift_vec]
  generalize hw : (fun x => if spot M b s x then -flat M x else flat M x) = w
  have mw : mass (vec w) = 1 := hw ▸ (mass_flip _ _).trans mass_flat
  rw [fixed_turn, fixed_layer _ hf, fixed_last _ mass_flat (by rw [mass_shift, mass_turn mass_flat, mw])]
  cases b
  · have : w = mix s 1 0 := by rw [← hw, ← flat_eq]; rfl
    rw [this, turn_mix, shift_vec, dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [spot, Bool.false_and, Bool.false_eq_true, if_false, dot_mix]
    norm_num
  · have : w = mix s 1 (-(2 * 1 + 0)) := by rw [← hw, ← flip_mix, ← flat_eq]; rfl
    rw [this, turn_mix, shift_vec, dot_vec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have e := dot_mix s (1 + 2 * -(2 * 1 + 0) / M) (-(2 * (1 + 2 * -(2 * 1 + 0) / M) + - -(2 * 1 + 0)))
    rw [← flip_mix] at e
    simp only [spot, Bool.true_and, e]
    norm_num
    ring
theorem needsDepth : NeedsDepth := by
  refine ⟨⟨Fin 32, fun _ => Bool, twice 32, fun _ => true, id, Unit, _, host _ (spot 32),
    ⟨mass_flat, fun _ => ⟨stems_single id, by decide, by decide, turn_keeps mass_flat, fun _ =>
      ⟨stems_single id, by decide, by decide, caps_last mass_flat _⟩⟩⟩, host_ok _,
    by simpa using spot_hidden (M := 32) (Fin 32), fun _ _ _ => rfl,
    chance_player _ _ _ fun s => by rw [twice_value]; norm_num, chance_player _ _ _ fun s => by rw [twice_value]; norm_num⟩, not_near (by positivity) ?_⟩
  rw [add_zero, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## One classical call -/
/-- The one point is marked in world w at the secret 0. -/
def flag (w b : Bool) (s : Fin 8) (_ : Unit) : Bool := b == w && decide (s = 0)
theorem flag_hidden (Q : Type) (w : Bool) : Hide.Hidden (host Q (flag w)) (1 / 8) := by
  simpa using hidden_flag (Q := Q) (flag w) fun s _ n => by simp [flag, n]
/-- The adversary that makes one classical call and gives its answer. -/
def looker : Attacker Unit Unit (fun _ => Bool) Bool := ⟨regs 1, vec (flat 1), fun _ => .ask () .ret⟩
theorem sum_flag (w b : Bool) : (∑ s : Fin 8, (PMF.pure (flag w b s ()) true).toReal) / (8 : ℕ) = if b == w then 1 / 8 else (0 : ℝ) := by
  cases h : b == w <;> simp [flag, h, Fin.sum_univ_eight]
theorem case_flag (w : Bool) : Case 0 0 0 1 (1 / 8) (if true == w then 1 / 8 else 0) (if false == w then 1 / 8 else 0) True := by
  have c (b : Bool) : Hide.chance (host Unit (flag w)) b (Hide.playerLaw (fun _ => true) (looker.shadow ())) (fun r _ => pure r) =
      if b == w then 1 / 8 else 0 := by
    refine (chance_host (flag w) b (fun r _ => r) _).trans (.trans ?_ (sum_flag w b))
    congr 1
    exact sum_congr rfl fun s _ => congrArg (fun p : PMF Bool => (p true).toReal) (PMF.map_id _)
  exact ⟨Unit, fun _ => Bool, looker, fun _ => true, id, Unit, _, host _ (flag w), ⟨mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    host_ok _, flag_hidden _ w, fun _ _ _ => rfl, c true, c false⟩
theorem needsTerm : NeedsTerm := ⟨by simpa using case_flag true, by simpa using case_flag false, not_near le_rfl (by norm_num)⟩

/-! ## Routines that read two points -/
def low (x : Fin 4) : Fin 8 := ⟨2 * x, by omega⟩
def high (x : Fin 4) : Fin 8 := ⟨2 * x + 1, by omega⟩
def half (s : Fin 8) : Fin 4 := ⟨s / 2, by omega⟩
theorem pair_marks : ∀ (b : Bool) (s : Fin 8) (x : Fin 4),
    (spot 8 b s (low x) != spot 8 b s (high x)) = (b && decide (x = half s)) := by unfold spot; decide
/-- The routine that adds the marks of two points. -/
def double (x : Fin 4) : Prog (Fin 8) (fun _ => Bool) (ZMod 2) :=
  .ask (low x) fun r => .ask (high x) fun r' => .ret (if r != r' then 1 else 0)
theorem case_double {j : ℕ} {whole : Prop} (stem : Fin 8 → Fin 8) (hs : ∀ x, Stems (fun _ => true) stem (double x) [] j)
    (hw : whole → stem = id) : Case j 1 1 0 (1 / 8) (3 / 4) 0 whole := by
  have v (b : Bool) (s : Fin 8) := probe_value (f := double) (spot 8 b s) b (half s) (· = 1) fun x => by
    simp only [double, lawWith, PMF.pure_bind, pair_marks]
  refine ⟨Fin 8, fun _ => Bool, probe (M := 4) double (· = 1), fun _ => true, stem, Unit, _, host _ (spot 8),
    probe_meets hs, host_ok _, by simpa using spot_hidden (M := 8) (Fin 8), fun w _ _ => by rw [hw w]; rfl,
    chance_player _ _ _ fun s => ?_, chance_player _ _ _ fun s => ?_⟩
  · rw [v]; norm_num
  · rw [v]; norm_num
theorem needsStems : NeedsStems := by
  have e : ∀ x, low (half (high x)) = low (half (low x)) := by decide
  refine ⟨case_double id (fun x => by simp [double, Stems]) fun _ => rfl,
    case_double (fun p => low (half p)) (fun x => by simp [double, Stems, e]) False.elim, not_near (by positivity) ?_⟩
  rw [add_zero, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-! ## Search -/
theorem searchGains : SearchGains := by
  obtain ⟨u, ok, fits, e⟩ := Quantum.Wit.finds 15
  refine ⟨_, _, Quantum.Wit.grover 15, Sum.isLeft, _, u, fun r => ?_, ?_⟩
  · have := r Unit (Fin 4) Empty _ _ (Quantum.Wit.needle 15) _ (fun _ => Quantum.Wit.looks 15) ok (by
      simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num) fun _ => by
        convert fits using 1 <;> funext c <;> cases c <;> rfl
    have := e ▸ (show Quantum.Wit.found 15 ≤ _ from this)
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  · rw [one_mul, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
end Quantum.Hiding.Wit
