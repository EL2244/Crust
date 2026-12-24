import Ml87.Quantum.Proof.OpensGameTie
import Ml87.Quantum.Proof.OpensGameRule
import Quantum.Witness.GroverMat
import Common.Prog
import Ml87.Common.Tools.Mean
import Common.Laws
import Ml87.Common.Dist
import Common.Oracle
-- A copy of `Quantum.Witness.OpensGame` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A witness for Opens: Deutsch's step on two keys reads the cell for certain -/
noncomputable section
namespace Quantum.Opened.Game
open Classical Common Common.Tell Finset Matrix

abbrev Pt := Option (Fin 2)
abbrev Ans : Pt → Type := fun _ => ZMod 2
/-- One address with two keys and a secret bit as its cell. A classical call shows the bit, or the other bit. -/
def toy : Opening Ans Unit (ZMod 2) Unit (Fin 2) (ZMod 2) where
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
def reader : Attacker Unit (Bool × Pt) (Flag Ans) Bool := ⟨Wit.one 2, Wit.first 2, fun _ =>
  .layer {0} (fun x => .ask (true, some x) .ret) (.act 1 Wit.signs fun i =>
    .ask (false, none) fun c => .ret (decide ((if i = 1 then 1 else 0) = c)))⟩
def pass (x : Pt) (m : Unit) : Common.Coin.Prog Pt Ans (Ans x × Unit) := .ask x fun r => .ret (r, m)
/-- The reader behind the host that passes calls on. -/
def passed : Tree (Wit.one 2) (Bool × Pt) (Flag Ans) (Bool × Unit) :=
  .layer {0} (fun x => .ask (true, some x) .ret) (.act 1 Wit.signs fun i =>
    .ask (false, none) fun c => .ret (decide ((if i = 1 then 1 else 0) = c), ()))
theorem acts {β : Type} {o ok} (k : Fin 2 → Tree (Wit.one 2) (Bool × Pt) (Flag Ans) β) (h : ∀ i, (k i).Caps o ok 0 0 0) :
    (Tree.act 1 Wit.signs k).Caps o ok 0 0 0 := ⟨by convert Wit.signs_keeps, h⟩
theorem reader_meets : reader.Meets (asks Option.isSome) (Stems (asks Option.isSome) id · [] 1) 1 1 0 :=
  ⟨Wit.mass_first two_pos, fun _ => ⟨fun _ => ⟨rfl, by rw [if_neg List.not_mem_nil]; exact ⟨one_pos, fun _ => trivial⟩⟩,
    le_rfl, le_rfl, acts _ fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem passed_caps : passed.Caps (asks Option.isSome) (fun f => Names toy Option.isSome (named toy f) f) 1 1 0 :=
  ⟨fun _ => ⟨rfl, rfl, fun _ => trivial⟩, le_rfl, le_rfl, by convert Wit.signs_keeps, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem passed_eq : (reader.tree ()).serve (host Option.isSome pass) (fun a s => .ret (a, s)) () = passed := rfl
theorem sum_oracle (y : ZMod 2) (k : Unit → Fin 2) :
    toy.oracle ((), y, k) [] (some 0) + toy.oracle ((), y, k) [] (some 1) = y := by
  simp only [Opening.oracle, toy, Option.map_some, Option.filter_some]
  have two : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases two (k ()) with h | h <;> simp [h]
theorem passed_at (b : Bool) (ω : Unit × ZMod 2 × (Unit → Fin 2)) :
    at1 toy Option.isSome b passed (Wit.first 2) (fun a _ => a.1 = true) ω = if b then 1 else 0 := by
  obtain ⟨⟨⟩, y, k⟩ := ω
  have e := formed _ _ _ _ _ passed _ _ 1 1 0 _ (valAt toy ((), y, k)) (fun y => ind (y.1.1 = true)) (Wit.first 2) []
    passed_caps fun f s hf => law_names toy Option.isSome b ((), y, k) s f hf
  rw [Wit.mass_first two_pos, ENNReal.ofReal_one, mul_one] at e
  have m := Wit.mass_signs fun x => toy.oracle ((), y, k) [] (some x)
  rw [sum_oracle] at m
  refine e.trans ?_
  simp only [passed, Tree.form, Telling.tsum_pure]
  refine (sum_congr rfl fun i _ => congrArg₂ (· * ·) rfl (congrArg ENNReal.ofReal (m i))).trans ?_
  have z : (0 : ZMod 2) ≠ 1 := by decide
  have z2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases Wit.bit y with rfl | rfl <;> cases b <;>
    simp [Fin.sum_univ_two, hostAt, asks, Opening.step, toy, ind, z, z.symm, z2]
theorem opensGains : OpensGains := by
  refine ⟨Pt, Bool, Ans, reader, Option.isSome, reader_meets, fun h => ?_⟩
  have key := h Pt Unit Unit (ZMod 2) Unit (Fin 2) (ZMod 2) Ans Option.isSome pass () toy (fun a _ => a.1 = true)
    (fun x m => ⟨fun _ => trivial, fun hx => ⟨hx, one_pos, fun _ => trivial⟩⟩) (fun _ _ _ => rfl) toy_law
  have al := shadow_serve (h := host Option.isSome pass) (fun a s => .ret (a, s)) (reader_meets.2 ())
    (fun f _ => stays_unit f) reader.start ()
  rw [show (fun r : Bool × Unit => (Prog.ret (r.1, r.2) : Player Ans (Bool × Unit))) = .ret from rfl, bind_ret, passed_eq] at al
  have pr (b : Bool) : chanceOn Option.isSome (toy.step b) toy.oracle [] (via Option.isSome pass (reader.shadow ()) ())
      (fun a _ _ => a.1 = true) = if b then 1 else 0 := by
    refine (chanceOn_alike al ..).trans ?_
    simp only [chanceOn, Telling.valued.1]
    refine (Telling.mean_unif _ fun ω => at1_ne_top toy Option.isSome b passed (Wit.first 2) (fun a _ => a.1 = true) ω).trans ?_
    refine (congrArg (· / _) (sum_congr rfl fun ω _ => congrArg ENNReal.toReal (passed_at b ω))).trans ?_
    cases b <;> simp
  have e : (1 : ℝ) ≤ (4 * 0 ^ 2 + 1) / Fintype.card (Fin 2) := by
    refine le_trans (le_of_eq ?_) key
    have a := pr true
    have b := pr false
    simp only [if_true, Bool.false_eq_true, if_false] at a b
    rw [← abs_one, ← sub_zero (1 : ℝ)]
    congr 2
    · convert a.symm
    · convert b.symm
  norm_num at e
end Quantum.Opened.Game
