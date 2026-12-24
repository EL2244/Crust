import Graupel.Proof.FloodHop
import Graupel.Proof.FloodValue
import Graupel.Proof.RoundLemma
open Graupel.Proof.Games.Engine
noncomputable section
namespace Graupel.Proof.Round
open Classical Finset Graupel.Proof.Games Common Real Graupel.Proof.Flood
open Graupel.Proof.Games.Engine (Near)
open scoped ENNReal

def squared : NoiseDraw → ℕ
  | .wide => 27626392424397350572357726963685
  | .narrow => 12286555141658130066279205636069
  | .place => 33656011499494161210055455082469
  | .two => 29850970674993178926351453194213
  | .blind => 2050097806865932655492788926988303754147157
def draws : NoiseDraw → ℕ | .blind => 27 | _ => 20
theorem chain_facts (d : NoiseDraw) : ((NoiseDraw.weights d).map (· ^ 2)).sum = squared d ∧ (NoiseDraw.weights d).length = draws d ∧
    155 * (NoiseDraw.weights d).sum * 1000 < if d = .blind then 2 ^ 78 * 1071 else 2 ^ 59 * 1866 := by
  cases d <;> simp only [reduceCtorEq, if_true, if_false] <;> decide +kernel
theorem spread_eq (d : NoiseDraw) : chainDeviation 13.2 (NoiseDraw.weights d) = 13.2 * √(squared d) := by
  rw [chainDeviation, ← (chain_facts d).1, Nat.cast_list_sum, List.map_map]; congr 3; ext k; simp
def factor (d : NoiseDraw) : ℝ := draws d * 2 ^ (-104.04 : ℝ) + (draws d - 1 : ℕ) * 2 ^ (-104.61 : ℝ)
theorem chain_near (d : NoiseDraw) : Engine.Near (NoiseDraw.noise d) (chainDeviation 13.2 (NoiseDraw.weights d)) (exp (factor d)) := by
  have p (x : ℝ) (n : ℕ) : (1 + 2 ^ x) ^ n ≤ exp (n * 2 ^ x) := by
    rw [exp_nat_mul]; gcongr; linarith [add_one_le_exp ((2 : ℝ) ^ x)]
  have l : Engine.Near (NoiseDraw.noise d) (chainDeviation 13.2 (NoiseDraw.weights d))
      ((1 + 2 ^ (-104.04 : ℝ)) ^ (NoiseDraw.weights d).length * (1 + 2 ^ (-104.61 : ℝ)) ^ ((NoiseDraw.weights d).length - 1)) := by
    cases d <;> exact Engine.laws.2 _ _ (by norm_num) (by decide +kernel)
  rw [(chain_facts d).2.1] at l
  exact l.mono (by rw [factor, exp_add]; exact mul_le_mul (p _ _) (p _ _) (by positivity) (by positivity))
theorem dev_range (d : NoiseDraw) : d.least ≤ NoiseDraw.deviation d ∧ NoiseDraw.deviation d ≤ most d := by
  rw [NoiseDraw.deviation, spread_eq, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), ← div_le_iff₀' (by norm_num),
    ← le_div_iff₀' (by norm_num)]
  cases d <;> exact ⟨le_sqrt_of_sq_le (by norm_num [NoiseDraw.least, NoiseDraw.bits, squared]),
    sqrt_le_iff.2 (by norm_num [most, NoiseDraw.bits, squared])⟩
theorem two_le_least (d : NoiseDraw) : 2 ≤ d.least := by cases d <;> norm_num [NoiseDraw.least]
theorem row_div (d : NoiseDraw) {c r : ℝ} {C : ℤ} (h : |C - 2 ^ NoiseDraw.bits d * c| ≤ r) :
    Flood.Div 16384 (roundedDraw (NoiseDraw.noise d) (NoiseDraw.bits d) C) (ideal (NoiseDraw.deviation d) (NoiseDraw.bits d) c)
      (16384 / 16383 * ((draws d * 1.94531 + (draws d - 1 : ℕ) * 1.310394) / 2 ^ 105 + 1 / 2 ^ 112) +
        8192 * r ^ 2 / (13.2 ^ 2 * squared d)) := by
  have q : (0 : ℝ) < squared d := by cases d <;> norm_num [squared]
  have s : 0 < chainDeviation 13.2 (NoiseDraw.weights d) := by rw [spread_eq]; positivity
  refine (round_one (by norm_num) s (chain_near d) h).mono (by norm_num) ?_
  have a := two_le (x := -104.04) (-105) 24 25 1.94531 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := two_le (x := -104.61) (-105) 39 100 1.310394 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : Engine.delta (chainDeviation 13.2 (NoiseDraw.weights d) / 2 ^ NoiseDraw.bits d) ≤ 1 / 2 ^ 112 :=
    (Gauss.delta_antitone two_pos ((two_le_least d).trans (dev_range d).1)).trans
      (Gauss.delta_two_le.trans (two_small 112 (by norm_num)))
  rw [show (2 : ℝ) ^ (-105 : ℤ) = 1 / 2 ^ 105 by norm_num] at a b
  have f : factor d ≤ (draws d * 1.94531 + (draws d - 1 : ℕ) * 1.310394) / 2 ^ 105 := by
    have := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (draws d))
    have := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (draws d - 1))
    unfold factor; linarith
  refine add_le_add (mul_le_mul (by norm_num) (add_le_add f e) ?_ (by norm_num)) (le_of_eq ?_)
  · exact add_nonneg (by unfold factor; positivity) (Gauss.delta_nonneg _)
  · rw [spread_eq, mul_pow, sq_sqrt q.le]; field_simp; ring
theorem table : Table := fun d => ⟨(dev_range d).1, (dev_range d).2, fun c C =>
  ⟨fun h => (row_div d h).mono (by norm_num) (by
    cases d <;> simp only [within1, draws, squared]
    · exact le_trans (by norm_num) (le_two (-98) 3 50 1.0424 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-98) 39 50 1.717 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-99) 23 25 1.892 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-98) 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-99) 11 25 1.3566 (by norm_num) (by norm_num) (by norm_num) (by norm_num))),
  fun h => (row_div d h).mono (by norm_num) (by
    cases d <;> simp only [within2, draws, squared]
    · exact le_trans (by norm_num) (le_two (-97) 41 100 1.32868 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-96) 21 50 1.33792 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-97) 19 100 1.1407 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-97) 8 25 1.24833 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · exact le_trans (by norm_num) (le_two (-99) 11 25 1.3566 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))⟩⟩

theorem draw_size {s : ℝ} {K n : ℕ} {x : ℤ} (h : x ∈ (tableDraw s K n).support) : |x| ≤ K := by
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have (p : ℕ → Prop) [DecidablePred p] : (#{k ∈ Icc 1 K | p k} : ℤ) ≤ K := by exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  dsimp only; split_ifs <;> simpa using this _
theorem fold_size {p : PMF ℤ} {B : ℤ} (hp : ∀ x ∈ p.support, |x| ≤ B) : ∀ (ws : List ℕ) (acc : PMF ℤ) (A : ℤ),
    (∀ v ∈ acc.support, |v| ≤ A) → ∀ v ∈ (ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) acc).support,
      |v| ≤ A + B * ws.sum
  | [], _, _, h => by simpa using h
  | k :: ws, acc, A, h => fun v hv => by
    refine (fold_size hp ws _ (A + B * k) (fun u hu => ?_) v hv).trans_eq (by push_cast [List.sum_cons]; ring)
    obtain ⟨a, ha, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain ⟨x, hx, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
    refine (abs_add_le _ _).trans (add_le_add (h a ha) ?_)
    rw [abs_mul, Nat.abs_cast, mul_comm]; exact mul_le_mul_of_nonneg_right (hp x hx) (Nat.cast_nonneg _)
theorem sizes : Sizes := fun d v hv => by
  have a := fold_size (B := (155 : ℕ)) (fun _ => draw_size) (NoiseDraw.weights d) (.pure 0) 0 (by simp) v hv
  have a' : |(v : ℝ)| ≤ 155 * ((NoiseDraw.weights d).sum : ℕ) := by
    generalize (NoiseDraw.weights d).sum = n at a
    have := (Int.cast_le (R := ℝ)).2 a
    push_cast at this; linarith
  have b := (Nat.cast_lt (α := ℝ)).2 (chain_facts d).2.2
  have l1 := le_two (x := 78.1) 78 1 10 1.071 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have l2 := le_two (x := 59.9) 59 9 10 1.866 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  generalize (NoiseDraw.weights d).sum = n at a' b
  split_ifs at b ⊢ <;> push_cast at b <;> norm_num at l1 l2 b ⊢ <;> linarith
theorem met : Met := fun d => ⟨(table d).1, fun w => ((table d).2.2 w.1.1 w.1.2).2 w.2 |>.mono (by norm_num)
  (rpow_le_rpow_of_exponent_le one_le_two (by cases d <;> norm_num [within2]))⟩
theorem mend : Mend := fun d η N _ c C X x h1 h hN hC sum => by
  have e : (4 : ℝ) * 4096 = 16384 := by norm_num
  have s := fun j => e ▸ ((table d).2.2 (c j) (C j)).2 (hC j)
  have p := plain _ _ _ _ _ _ 4096 _ _ _ _ (by norm_num) ((two_le_least d).trans (table d).1) h1 h sum s
  simp only [e, add_zero] at p
  refine ⟨p, ?_⟩
  unfold idealSum; split_ifs with k
  · have q := place N hN _ _ _ _ _ _ 4096 _ _ _ _ (by norm_num) (show 4.25 ≤ NoiseDraw.deviation d from k ▸ (table .place).1) h1 h sum s
    simp only [e] at q
    exact q
  · exact p.mono (by norm_num) (by linarith [ratio_nonneg fold_pos.le])
end Graupel.Proof.Round
