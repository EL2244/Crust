import Block.Engine.Proof.BaseLaw
import Block.Engine.Proof.Witness.Plan
import MoulinUnaided.Proof.EngineWitness.SmallIdle
open _root_.Common Common.Coin MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (lawM_bind lawM_drop lawM_pure serve_map)
export MoulinUnaided.Engine (Witness.Small.lwe_const)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Small
open Classical Finset
variable {G : Setup} {F : Face G} {α β : Type} {H : Bytes → Out} {ρ : Rules G}

def unrun : (x : Move F) → Mid F x.Reply
  | .base x => if F.outer x then some <$> Coin.call (Top.base x) else pure none
  | .look => pure []
  | .start .. | .audit _ | .coin .. | .pass .. | .reply .. => pure none
def idling : Coin.Prog (Move F) Move.Reply α → Mid F α
  | .ret a => .ret a
  | .coin n k => .coin n fun i => idling (k i)
  | .ask x k => unrun x >>= fun r => idling (k r)
theorem answer_empty (s : Crs G) (μ : Mode F) (x : Move F) (hx : (x matches .start ..) = false) :
    answer ρ s μ x ⟨[], [], [], []⟩ = (·, ⟨[], [], [], []⟩) <$> unrun x := by
  cases x with
  | start j t => exact absurd hx (by simp)
  | base x => simp only [answer, unrun]; split_ifs <;> rfl
  | coin e d =>
    refine if_neg fun h => ?_
    obtain ⟨j, hj⟩ := h.1
    simpa [World.tag] using h.2.1 j hj
  | _ => rfl
theorem serve_idle (s : Crs G) (μ : Mode F) : ∀ p : Coin.Prog (Move F) Move.Reply α, p.Calls (· matches .start ..) 0 →
    p.serve (answer ρ s μ) ⟨[], [], [], []⟩ = (·, ⟨[], [], [], []⟩) <$> idling p
  | .ret _, _ => rfl
  | .coin n k, h => congrArg (Prog.coin n) (funext fun i => serve_idle s μ (k i) (h i))
  | .ask x k, h => by
    change answer ρ s μ x _ >>= _ = _
    rw [answer_empty s μ x (by simpa using h.1), bind_map_left, idling, map_bind]
    exact congrArg _ (funext fun r => serve_idle s μ (k r) (by simpa using h.2 r))
theorem play_map (U : Upper F) (f : α → β) (p : F.I → Mid F α) :
    U.play (fun k => f <$> p k) = (fun r => (f r.1, r.2)) <$> U.play p := by
  simp only [Upper.play, serve_map, map_bind]
variable {𝒜 : Adv F α} (h𝒜 : ∀ i s, (𝒜 i s).Calls (· matches .start ..) 0) (U : Upper F) (event : α → U.σ → Prop)
include h𝒜
theorem runs_idle (s : Crs G) (μ : Mode F) (i : F.I) : runs ρ s μ 𝒜 i = (·, ⟨[], [], [], []⟩) <$> idling (𝒜 i s) :=
  serve_idle s μ _ (h𝒜 i s)
theorem solve_idle (i : ℕ) (back : Bool) (s : Crs G) (own) : distM H (solve ρ 𝒜 U event i back s own) = .pure false := by
  simp only [solve, runs_idle h𝒜, ← map_bind, play_map, bind_map_left, List.not_mem_nil, and_false, decide_false]
  rw [lawM_drop, lawM_pure]
theorem hide_idle : hide ρ 𝒜 U event H = ρ.nb * 2 ^ (-135 : ℝ) := by
  have h1 (i back) : lwe H 1 Q 1 3 (toCk ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toCk, lawM_bind, solve_idle h𝒜, PMF.bind_const]
  have h2 (i back j) : lwe H 16 Q0 6 38 (toRk ρ 𝒜 U event i back j) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toRk, lawM_bind, solve_idle h𝒜, PMF.bind_const]
  have h3 (i back) : lwe H 1 Q 1 1 (toUk ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toUk, lawM_bind, solve_idle h𝒜, PMF.bind_const]
  have h4 (i back) : lwe H 1 Q 1 657 (toSk ρ 𝒜 U event i back) = 0 := lwe_const (μ := .pure false) fun A b => by
    simp only [toSk, lawM_bind, solve_idle h𝒜, PMF.bind_const]
  simp only [hide, h1, h2, h3, h4, sum_const_zero, add_zero, zero_add]
theorem plant_idle (hs : ∀ i s s', 𝒜 i s = 𝒜 i s') : plantTerm ρ 𝒜 U event H = G.n / 2 ^ 294 := by
  have h (n) : lwe H 16 Q0 6 6 (toPlant ρ 𝒜 U event n) = 0 :=
    lwe_const (μ := distM H (toPlant ρ 𝒜 U event n 0 0)) fun A b => by
      simp only [toPlant, runs_idle h𝒜, hs _ _ ⟨0, 0, 0, 0, 0, 0, 0⟩]
  simp only [plantTerm, h, sum_const_zero, zero_add]
omit h𝒜
theorem small_sum {nb n : ℕ} (hb : nb ≤ 2 ^ 64) (hn : n ≤ 2 ^ 64) {x : ℝ} (hx : 0 ≤ x) :
    n / 2 ^ 294 + soundnessError nb + factor nb * (nb * 2 ^ (-135 : ℝ) + x) ≤ 1 / 2 ^ 66 + 1.0012 * x := by
  have hb' : (nb : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hb
  have hn' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have pw {e : ℝ} {k : ℕ} (h : k ≤ e) : (2 : ℝ) ^ (-e) ≤ 1 / 2 ^ k := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h1 : (n : ℝ) / 2 ^ 294 ≤ 1 / 2 ^ 100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show 294 = 64 + 100 + 130 from rfl, pow_add, pow_add]
    nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := 130), show (0 : ℝ) < 2 ^ 64 * 2 ^ 100 by positivity]
  have h2 : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 100 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have h3 : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 3 / 4 / 2 ^ 130 := by
    rw [show (-130.7 : ℝ) = -0.7 + -(130 : ℕ) by norm_num, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (130 : ℕ),
      Real.rpow_natCast, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (-0.7 : ℝ) ≤ 2 ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      _ ≤ 3 / 4 := by
        rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by norm_num)
  have four : (2 : ℝ) ^ (-0.8 : ℝ) ≤ 0.575 := by
    have : (2 : ℝ) ^ (-0.8 : ℝ) = ((1 / 16 : ℝ)) ^ ((5 : ℕ)⁻¹ : ℝ) := by
      rw [show (1 / 16 : ℝ) = 2 ^ (-4 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
  have h4 : factor nb ≤ 1.0012 := by
    have e : (2 : ℝ) ^ (-73.8 : ℝ) ≤ 1 / 2 ^ 73 * 0.575 := by
      rw [show (-73.8 : ℝ) = -73 + -0.8 by norm_num, Real.rpow_add two_pos]
      exact mul_le_mul (pw (k := 73) (by norm_num)) four (by positivity) (by positivity)
    have : (nb : ℝ) * 2 ^ (-73.8 : ℝ) ≤ 0.001124 := (mul_le_mul hb' e (by positivity) (by positivity)).trans (by norm_num)
    refine (Real.exp_le_exp.2 this).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_)
    norm_num
  have h5 : (nb : ℝ) * 2 ^ (-135 : ℝ) ≤ 1 / 2 ^ 71 :=
    (mul_le_mul hb' (pw (k := 135) (by norm_num)) (by positivity) (by positivity)).trans (by norm_num)
  have h6 : (nb : ℝ) * 2 ^ (-130.7 : ℝ) ≤ 3 / 4 / 2 ^ 66 :=
    (mul_le_mul hb' h3 (by positivity) (by positivity)).trans (by norm_num)
  have h7 : factor nb * (nb * 2 ^ (-135 : ℝ) + x) ≤ 1.0012 * (1 / 2 ^ 71 + x) :=
    mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
  unfold soundnessError
  generalize (1 : ℝ) / 2 ^ 93000 = a at *
  generalize (n : ℝ) / 2 ^ 294 = a' at *
  norm_num at *
  linarith
theorem _root_.MoulinBlock.Engine.Witness.idle : Idle := fun G F α H ρ 𝒜 U event h =>
  ⟨hide_idle h U event, fun hs => ⟨plant_idle h U event hs, fun hb hn x hx => by
    rw [bound, hide_idle h, plant_idle h U event hs]; exact small_sum hb hn hx⟩⟩
end MoulinBlock.Engine.Witness.Small
