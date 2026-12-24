import Quantum.Witness.TellControlsSquared
import Quantum.Proof.OpensGameTie
import Quantum.Proof.OpensGameRule
import Common.Prog
import Common.Tools.Mean
import Common.Laws
import Common.Dist
import Common.Oracle
/-! # A witness for Opens on 32 keys, and the join of the controls -/
noncomputable section
namespace Quantum.Opened.Small
open Classical Common Common.Tell Finset Matrix Quantum.Hiding.Wit Quantum.Opened.Game

abbrev Pt := Option (Fin 32)
abbrev Ans : Pt → Type := fun _ => ZMod 2
/-- One address with 32 keys and a secret bit as its cell. A classical call shows the bit, or the other bit. -/
def toy : Opening Ans Unit (ZMod 2) Unit (Fin 32) (ZMod 2) where
  names x := x.map fun k => ((), k)
  cell y _ := y
  read _ c := c
  table _ _ _ := 0
  shown _ := ∅
  safe _ Θ := Θ = ∅
  answer b _ y _ _ _ := if b then y else y + 1
theorem toy_law : toy.Law := by
  refine ⟨fun _ _ => le_rfl, fun _ => rfl, fun _ _ _ h e => Set.subset_eq_empty h e, fun _ _ _ h => h, ?_⟩
  intro z k xs Θ e
  exact ⟨(· + 1), add_left_injective 1, fun y => ⟨fun j hj => by rw [show Θ = ∅ from e] at hj; exact hj.elim, fun _ _ _ => rfl⟩⟩
/-- A phase call on all keys, a test whether the uniform vector moved, and a comparison with the shown bit. -/
def reader : Attacker Unit (Bool × Pt) (Flag Ans) Bool := ⟨regs 32, vec (flat 32), fun _ =>
  .layer {0} (fun x => .ask (true, some x) .ret) (.act 1 (test (vec (flat 32))) fun i =>
    .ask (false, none) fun c => .ret (decide ((if i = 1 then 1 else 0) = c)))⟩
def pass (x : Pt) (m : Unit) : Common.Coin.Prog Pt Ans (Ans x × Unit) := .ask x fun r => .ret (r, m)
def passed : Tree (regs 32) (Bool × Pt) (Flag Ans) (Bool × Unit) :=
  .layer {0} (fun x => .ask (true, some x) .ret) (.act 1 (test (vec (flat 32))) fun i =>
    .ask (false, none) fun c => .ret (decide ((if i = 1 then 1 else 0) = c), ()))
theorem reader_meets : reader.Meets (asks Option.isSome) (Stems (asks Option.isSome) (Prod.map id id) · [] 1) 1 1 0 :=
  ⟨mass_flat, fun _ => ⟨fun _ => ⟨rfl, by rw [if_neg List.not_mem_nil]; exact ⟨one_pos, fun _ => trivial⟩⟩,
    le_rfl, le_rfl, test_keeps mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem passed_caps : passed.Caps (asks Option.isSome) (fun f => Names toy Option.isSome (named toy f) f) 1 1 0 :=
  ⟨fun _ => ⟨rfl, rfl, fun _ => trivial⟩, le_rfl, le_rfl, test_keeps mass_flat, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem passed_eq : (reader.tree ()).serve (Game.host Option.isSome pass) (fun a s => .ret (a, s)) () = passed := rfl
theorem oracle_eq (y : ZMod 2) (k : Unit → Fin 32) (x : Fin 32) :
    toy.oracle ((), y, k) [] (some x) = if (decide (y = 1) && decide (x = k ())) then 1 else 0 := by
  simp only [Opening.oracle, toy, Option.map_some, Option.filter_some]
  have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  by_cases h : x = k () <;> rcases two y with rfl | rfl <;> simp [h]
theorem masses (y : ZMod 2) (k : Unit → Fin 32) (i : Fin 2) :
    mass (test (vec (flat 32)) i *ᵥ shift (S := regs 32) {0} (fun x => toy.oracle ((), y, k) [] (some x)) (vec (flat 32))) =
      if y = 1 then (if i = 1 then 31 / 256 else 225 / 256) else if i = 1 then 0 else 1 := by
  simp only [oracle_eq]
  rw [shift_vec fun x => decide (y = 1) && decide (x = k ())]
  have s : ∑ x : Fin 32, (if (decide (y = 1) && decide (x = k ())) = true then -flat 32 x else flat 32 x) ^ 2 = 1 := by
    rw [← mass_vec, mass_flip, mass_flat]
  have d : ∑ x : Fin 32, flat 32 x * (if (decide (y = 1) && decide (x = k ())) = true then -flat 32 x else flat 32 x) =
      if y = 1 then 15 / 16 else 1 := by
    by_cases h : y = 1
    · have := dot_mix (k ()) 1 (-(2 * 1 + 0))
      rw [← flip_mix, ← flat_eq] at this
      simp only [h, decide_true, Bool.true_and, if_true]
      rw [this]; norm_num
    · have := dot_mix (k ()) 1 0
      rw [← flat_eq] at this
      simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, if_false]
      rw [this]; norm_num
  fin_cases i
  · refine (test_vec_zero _).trans ?_
    rw [d]; by_cases h : y = 1 <;> norm_num [h]
  · refine (test_vec_one _).trans ?_
    rw [d, s]; by_cases h : y = 1 <;> norm_num [h]
/-- The chance at the secret bit y. -/
def value (b : Bool) (y : ZMod 2) : ℝ := if b then (if y = 1 then 31 / 256 else 1) else if y = 1 then 225 / 256 else 0
theorem passed_at (b : Bool) (ω : Unit × ZMod 2 × (Unit → Fin 32)) :
    at1 toy Option.isSome b passed (vec (flat 32)) (fun a _ => a.1 = true) ω = .ofReal (value b ω.2.1) := by
  obtain ⟨⟨⟩, y, k⟩ := ω
  have e := formed _ _ _ _ _ passed _ _ 1 1 0 _ (valAt toy ((), y, k)) (fun y => ind (y.1.1 = true)) (vec (flat 32)) []
    passed_caps fun f s hf => law_names toy Option.isSome b ((), y, k) s f hf
  rw [mass_flat, ENNReal.ofReal_one, mul_one] at e
  refine e.trans ?_
  simp only [passed, Tree.form, Telling.tsum_pure]
  refine (sum_congr rfl fun i _ => congrArg₂ (· * ·) rfl (congrArg ENNReal.ofReal (masses y k i))).trans ?_
  have z : (0 : ZMod 2) ≠ 1 := by decide
  have z2 : (1 : ZMod 2) + 1 = 0 := by decide
  have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases two y with rfl | rfl <;> cases b <;>
    simp [Fin.sum_univ_two, hostAt, asks, Opening.step, toy, ind, z, z.symm, z2, value]
theorem opensLives : OpensLives := by
  refine ⟨Pt, Bool, Ans, reader, Option.isSome, reader_meets, Pt, Unit, Unit, ZMod 2, Unit, Fin 32, ZMod 2, Ans, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Option.isSome, pass, (), toy,
    fun a _ => a.1 = true, fun x m => ⟨fun _ => trivial, fun hx => ⟨hx, one_pos, fun _ => trivial⟩⟩, toy_law, by simp, ?_⟩
  have al := shadow_serve (h := Game.host Option.isSome pass) (fun a s => .ret (a, s)) (reader_meets.2 ())
    (fun f _ => stays_unit f) reader.start ()
  rw [show (fun r : Bool × Unit => (Prog.ret (r.1, r.2) : Player Ans (Bool × Unit))) = .ret from rfl, bind_ret, passed_eq] at al
  have pr (b : Bool) : chanceOn Option.isSome (toy.step b) toy.oracle [] (Tell.via Option.isSome pass (reader.shadow ()) ())
      (fun a _ _ => a.1 = true) = (value b 0 + value b 1) / 2 := by
    refine (chanceOn_alike al ..).trans ?_
    simp only [chanceOn, Telling.valued.1]
    refine (Telling.mean_unif _ fun ω => at1_ne_top toy Option.isSome b passed (vec (flat 32)) (fun a _ => a.1 = true) ω).trans ?_
    have nn (y) : 0 ≤ value b y := by unfold value; split_ifs <;> norm_num
    refine (congrArg (· / _) (sum_congr rfl fun ω _ => (congrArg ENNReal.toReal (passed_at b ω)).trans
      (ENNReal.toReal_ofReal (nn _)))).trans ?_
    have u : ∑ y : ZMod 2, value b y = value b 0 + value b 1 := Fin.sum_univ_two _
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, u]
    simp; ring
  have z : (0 : ZMod 2) ≠ 1 := by decide
  have g : (value true 0 + value true 1) / 2 - (value false 0 + value false 1) / 2 = 31 / 256 := by simp [value, z]; norm_num
  refine Eq.trans (congrArg₂ (· - ·) ?_ ?_) g
  · convert pr true using 2
  · convert pr false using 2
end Quantum.Opened.Small
namespace Quantum
theorem tell_controls : SquaredTight ∧ SquaredNeedsAsks ∧ SquaredNeedsDepth ∧ OpensLives :=
  ⟨Hiding.Wit.squaredTight, Hiding.Wit.squaredNeedsAsks, Hiding.Wit.squaredNeedsDepth, Opened.Small.opensLives⟩
end Quantum
