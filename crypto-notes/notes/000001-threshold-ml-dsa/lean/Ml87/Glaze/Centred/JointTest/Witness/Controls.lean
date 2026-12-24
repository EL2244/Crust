import Ml87.Glaze.Centred.JointTest.Statement.Core
import Ml87.Glaze.Common.Tools.LatticeSum
-- A copy of `Glaze.Centred.JointTest.Witness.Controls` at the constants of ML-DSA-87.
/-! # The rounds of the pick loop, and a design with a slow simulator -/
noncomputable section
namespace JointTest.Witness
open Common Common.KeyOnly Classical
open scoped ENNReal

/-- Over `2⁷²` attempts the loop costs a factor of at most `1 + 2⁻¹⁸` at `2¹⁶ - 2` rounds, for `η ≤ 2⁻¹¹⁰` and crews up to 128, and at least `2^(2²⁵)` at `2¹⁵` rounds. -/
def Rounds : Prop := ∀ n : Figures, 0 ≤ n.η →
  (n.η ≤ 1 / 2 ^ 110 → n.h ≤ 128 → loopFactor n (2 ^ 16 - 2) ^ (2 ^ 72 : ℕ) ≤ 1 + 1 / 2 ^ 18) ∧
  (n.η ≤ 1 / 10 ^ 4 → (2 : ℝ) ^ (2 ^ 25 : ℕ) ≤ loopFactor n (2 ^ 15) ^ (2 ^ 72 : ℕ))

theorem inv_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 1 / (1 - x) ≤ Real.exp (2 * x) := by
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [div_le_iff₀ (by linarith)]; nlinarith
theorem loop_fine (n : Figures) (h0 : 0 ≤ n.η) (h1 : n.η ≤ 1 / 2 ^ 110) (hh : n.h ≤ 128) :
    loopFactor n (2 ^ 16 - 2) ^ (2 ^ 72 : ℕ) ≤ 1 + 1 / 2 ^ 18 := by
  have small : n.η ≤ 1 / 2 := h1.trans (by norm_num)
  have hs : smoothFactor n.η ≤ Real.exp (3 * n.η) := by
    rw [smoothFactor, div_eq_mul_one_div, show 3 * n.η = n.η + 2 * n.η by ring, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp n.η]) (inv_le_exp h0 small) (by have : 0 < 1 - n.η := by linarith
                                                                                       positivity) (Real.exp_pos _).le
  have s0 : 0 ≤ smoothFactor n.η := div_nonneg (by linarith) (by linarith)
  set x : ℝ := Real.exp (-((2 ^ 16 - 2 : ℕ) : ℝ) / 1025) with hx
  have hx1 : x ≤ 1 / 2 ^ 92 := by
    have : (1 : ℝ) / 2 ^ 92 = Real.exp (-(92 * Real.log 2)) := by
      rw [Real.exp_neg, show (92 : ℝ) = (92 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
    rw [this, hx]
    exact Real.exp_le_exp.2 (by have := Real.log_two_lt_d9; norm_num; linarith)
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have x2 : x ≤ 1 / 2 := hx1.trans (by norm_num)
  have one : loopFactor n (2 ^ 16 - 2) ≤ Real.exp ((n.h + 2 : ℕ) * (3 * n.η) + 2 * x) := by
    rw [loopFactor, ← hx, div_eq_mul_one_div, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ s0 hs _) (inv_le_exp hx0 x2) (by have : 0 < 1 - x := by linarith
                                                                        positivity) (by positivity)
  have l0 : 0 ≤ loopFactor n (2 ^ 16 - 2) := div_nonneg (pow_nonneg s0 _) (by rw [← hx]; linarith)
  refine (pow_le_pow_left₀ l0 one _).trans ?_
  rw [← Real.exp_nat_mul]
  have hh' : ((n.h + 2 : ℕ) : ℝ) ≤ 130 := by exact_mod_cast Nat.add_le_add_right hh 2
  have bound : ((2 ^ 72 : ℕ) : ℝ) * (((n.h + 2 : ℕ) : ℝ) * (3 * n.η) + 2 * x) ≤ 3 / 2 ^ 20 := by
    have a : ((n.h + 2 : ℕ) : ℝ) * (3 * n.η) ≤ 130 * (3 * (1 / 2 ^ 110)) := by gcongr
    calc _ ≤ ((2 ^ 72 : ℕ) : ℝ) * (130 * (3 * (1 / 2 ^ 110)) + 2 * (1 / 2 ^ 92)) := by gcongr
      _ ≤ _ := by norm_num
  refine (Real.exp_le_exp.2 bound).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_)
  norm_num
theorem loop_void (n : Figures) (h0 : 0 ≤ n.η) (h1 : n.η ≤ 1 / 10 ^ 4) :
    (2 : ℝ) ^ (2 ^ 25 : ℕ) ≤ loopFactor n (2 ^ 15) ^ (2 ^ 72 : ℕ) := by
  have hs : 1 ≤ smoothFactor n.η ^ (n.h + 2) := by
    apply one_le_pow₀
    unfold smoothFactor
    rw [le_div_iff₀ (by linarith)]; linarith
  set x : ℝ := Real.exp (-((2 ^ 15 : ℕ) : ℝ) / 1025) with hx
  have hx1 : x < 1 := by
    rw [hx]; apply Real.exp_lt_one_iff.2; norm_num
  have hx0 : (1 : ℝ) / 2 ^ 47 ≤ x := by
    have e1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have e2 : Real.exp 32 ≤ 2 ^ 47 := by
      have : Real.exp 32 = Real.exp 1 ^ 32 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 32 ≤ (2.7182818286 : ℝ) ^ 32 := by gcongr
        _ ≤ 2 ^ 47 := by norm_num
    have e3 : Real.exp (-32) ≤ x := by rw [hx]; apply Real.exp_le_exp.2; norm_num
    refine le_trans ?_ e3
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) e2
  have hl : 1 + (1 : ℝ) / 2 ^ 47 ≤ loopFactor n (2 ^ 15) := by
    unfold loopFactor
    rw [← hx, le_div_iff₀ (by linarith)]
    have hp : (0 : ℝ) < 1 / 2 ^ 47 := by positivity
    nlinarith
  have h2 : (2 : ℝ) ≤ (1 + (1 : ℝ) / 2 ^ 47) ^ (2 ^ 47 : ℕ) := by
    have := one_add_mul_le_pow (a := (1 : ℝ) / 2 ^ 47) (by have : (0 : ℝ) < 1 / 2 ^ 47 := by positivity
                                                           linarith) (2 ^ 47)
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have e : (2 ^ 72 : ℕ) = 2 ^ 47 * 2 ^ 25 := by norm_num
  rw [e, pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  exact le_trans h2 (pow_le_pow_left₀ (by positivity) hl _)


theorem rounds : Rounds := fun n h0 => ⟨loop_fine n h0, loop_void n h0⟩

/-- A preimage of `w` under every matrix. -/
def lift (w : Common.Vec 8 Fq) : Pair := (0, centred w)
theorem image_lift (A : Mat) (w : Common.Vec 8 Fq) : image A (lift w) = w := by
  funext i
  simp [image, lift, Mat.app, modq, ringMul, centred]

theorem mean_indep_unique {ι β : Type} [Fintype ι] [Unique ι] (p : ι → PMF β) (g : (ι → β) → ℝ≥0∞) :
    mean (indep p) g = mean (p default) fun b => g fun _ => b := by
  have : indep p = (p default).map fun b _ => b := by
    ext x
    rw [indep_apply, Fintype.prod_unique, PMF.map_apply, tsum_eq_single (x default)]
    · rw [if_pos]; funext i; rw [Subsingleton.elim i default]
    · intro b hb; rw [if_neg]; intro h; exact hb (by rw [h])
  rw [this, mean_map]

/-- Zero, or the code of what the search finds, each with chance one half. -/
def leakTotal (enc : Pair → ℤ) (solve : Public → Pair) (A : Public) : PMF (ℤ × Bool) :=
  (Common.unif Bool).map fun b => (if b then enc (solve A) else 0, false)

theorem leakTotal_half (enc : Pair → ℤ) (solve : Public → Pair) (A : Public) (x : ℤ) (h : x = enc (solve A) ∨ x = 0) :
    1 ≤ 2 * leakTotal enc solve A (x, false) := by
  have key (b : Bool) (hb : x = if b then enc (solve A) else 0) : (2 : ℝ≥0∞)⁻¹ ≤ leakTotal enc solve A (x, false) := by
    rw [← mean_ind_eq, leakTotal, mean_map]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum b)
    beta_reduce
    rw [ind_pos (show ((if b = true then enc (solve A) else 0, false) : ℤ × Bool) = (x, false) by rw [hb]), mul_one, unif_apply]; simp
  have : (2 : ℝ≥0∞)⁻¹ ≤ leakTotal enc solve A (x, false) := by
    rcases h with h | h
    · exact key true (by simpa using h)
    · exact key false (by simpa using h)
  calc (1 : ℝ≥0∞) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel (by simp) (by simp)).symm
    _ ≤ _ := by gcongr

/-- A design whose game runs fast and hands the key to whoever names the public key as its team. The simulator's draw `total`
reads the matrix and `t` through the team, and runs the search `solve`. -/
abbrev leak (enc : Pair → ℤ) (solve : Public → Pair) (R : Rules) : Test where
  Known := Unit
  Open := Unit
  seen _ := ()
  Team := Public
  Member := Unit
  Twist := Unit
  Latent := Unit
  Entries := Unit
  Toss := Unit
  Proof := Unit
  crew _ := {()}
  rules _ := R
  dev _ := (20000, 20000)
  dev₀ _ := 20000
  rest _ s _ _ := real s
  off _ _ := 0
  draw _ _ _ _ _ := inside.map fun w => ((), lift w)
  score _ k A _ _ _ := pure (if A = k.pub then enc k.2 else 0, false)
  coin _ := pure (0, false)
  toss _ := pure ()
  passes _ _ _ _ _ _ := False
  total := leakTotal enc solve
  tilted A _ _ := (leakTotal enc solve A).map fun v => ((), v.1)
  top _ _ := 0
  safe _ _ _ _ _ := False
  watched _ := ()
  twist _ _ := ()

/-- The premises do not make the simulator fast. This design shows its key in a score, and still meets them. -/
def SlowSimulator : Prop := ∀ enc solve R (η : ℝ), 0 ≤ η → η ≤ 1 / 10 ^ 4 →
  (∀ (k : Key) c, (leak enc solve R).score () k k.pub () () c = pure (enc k.2, false)) ∧
  (leak enc solve R).Meets (fun _ k => Smoothing.Even η (20000 / √2) (20000 / √2) k.1.2 ∧ solve k.pub = k.2) ⟨1, 2, 1, 2, 1, 0, η⟩

theorem leak_shows_key (enc solve R) (k : Key) (c : Chal) :
    (leak enc solve R).score () k k.pub () () c = pure (enc k.2, false) := by simp

theorem leak_meets (enc : Pair → ℤ) (solve : Public → Pair) (R : Rules) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10 ^ 4) :
    (leak enc solve R).Meets (fun _ k => Smoothing.Even η (20000 / √2) (20000 / √2) k.1.2 ∧ solve k.pub = k.2)
      ⟨1, 2, 1, 2, 1, 0, η⟩ where
  ranges := by refine ⟨?_, ?_, ?_, ?_, ?_, h0, h1, ?_, ?_, ?_⟩ <;> norm_num
  crews := by intro A; simp
  sums := by intro κ k _ A; simp
  even := fun _ _ h _ => h.1
  flat := by
    intro κ k _ A i _ tw x
    have : (inside.map fun w => (((), lift w) : Unit × Pair)).map (fun d => image k.1.2 d.2) = inside := by
      rw [PMF.map_comp]
      have : ((fun d : Unit × Pair => image k.1.2 d.2) ∘ fun w => ((), lift w)) = id := by funext w; simp [image_lift]
      rw [this, PMF.map_id]
    show (inside.map fun w => (((), lift w) : Unit × Pair)).map (fun d => image k.1.2 d.2) x ≤ ENNReal.ofReal 2 * inside x
    rw [this]
    exact le_mul_of_one_le_left zero_le (by simp)
  shown := by
    intro κ k hk A tw c _ w v
    let _ : Unique ((leak enc solve R).crew A) := ⟨⟨⟨(), by simp⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [← mean_ind_eq, mean_map]
    unfold Test.joint
    rw [mean_bind', mean_indep_unique]
    simp only [mean_bind', mean_pure', mean_map, image_lift, Fintype.prod_unique, Fintype.sum_unique, zero_add,
      Finset.card_singleton, pow_one]
    set sc : ℤ := if A = k.pub then enc k.2 else 0 with hsc
    have hs : 1 ≤ 2 * leakTotal enc solve A (sc, false) := by
      apply leakTotal_half
      by_cases e : A = k.pub
      · left; rw [hsc, if_pos e, e, hk.2]
      · right; rw [hsc, if_neg e]
    calc _ ≤ mean inside (fun w' => ind (w' = w default) * (2 * leakTotal enc solve A v)) := by
          apply mean_mono
          intro w' _
          by_cases e : ((fun _ => w', sc, false) : ((leak enc solve R).crew A → Common.Vec 8 Fq) × ℤ × Bool) = (w, v)
          · obtain ⟨e1, e2⟩ := Prod.mk.inj e
            rw [ind_pos e, ind_pos (congrFun e1 default), one_mul, ← e2]; exact hs
          · rw [ind_neg e]; exact zero_le
      _ = _ := by
          rw [mean_mul_const, mean_ind_eq]
          simp only [ENNReal.ofReal_ofNat]; ring
  release := by
    intro κ k _ A tw c _
    refine ⟨fun _ _ => 0, fun w v => by simp, fun y v => ?_⟩
    intro w
    rw [← mean_ind_eq]
    unfold Test.joint
    simp
  tail := by intro A e c _; simp
  tilt := by
    intro A e c _ ω v
    refine ⟨le_of_eq ?_, fun h => h.elim⟩
    show (pure () : PMF Unit) ω * ((leakTotal enc solve A).map (·.1)) v =
      ENNReal.ofReal 1 * ((leakTotal enc solve A).map fun v => ((), v.1)) (ω, v)
    rw [← mean_ind_eq ((leakTotal enc solve A).map _), ← mean_ind_eq ((leakTotal enc solve A).map _), mean_map, mean_map]
    have : (pure () : PMF Unit) ω = 1 := by show PMF.pure () ω = 1; simp
    simp [this]

theorem slowSimulator : SlowSimulator := fun enc solve R η h0 h1 => ⟨leak_shows_key enc solve R, leak_meets enc solve R η h0 h1⟩
end JointTest.Witness
