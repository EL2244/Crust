import Refine.Serac.Statement.Bounded
import Refine.Serac.Proof.Terms.Rings
import Refine.NunatakCores.Proof.Model
import MoulinCores.MainEnds
/-! # The rows meet the premises of the bound on messages -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas.Std Rust serac Refine.SeedEngine Finset
open serac.profile (Profile)
open Refine.NunatakCores (block chain groups lines term onLine atCore)
open _root_.MoulinCores (Engine Place deviation)
open Terms Terms.Proof
variable {p : Profile} {x : noise.Noise}

theorem wide_enough (hp : Row p) (hx : IsNoise x p) : (chains x).Fit ∧ (deviation p.scale.val (max 1 (T p - f p))).1 ≤ (chains x).dev.1 ∧
    (deviation p.scale.val (max 1 (T p - f p))).2 ≤ (chains x).dev.2 := by
  have := hp.sizes
  rw [max_eq_right (by omega)]
  exact MoulinCores.Main.rows.1 _ _ _ hx
theorem line_lt (hp : Row p) (i : Place) : i.val % block p.cores / groups p.cores (block p.cores) < lines p.cores := by
  obtain ⟨-, -, lo, -⟩ := hp.cores.block_eq
  have one : 0 < lines p.cores := by
    have := chain_table hp
    have := (by decide : ∀ l ∈ allRows, ∀ y ∈ (table l[0]! l[1]! l[2]!).map (·.2), 0 < y.1) _ hp.mem _ this
    exact this
  have lt : i.val % block p.cores < block p.cores := Nat.mod_lt _ (by omega)
  refine Nat.div_lt_of_lt_mul (lt.trans_le ?_)
  have := Nat.lt_div_mul_add (a := block p.cores + lines p.cores - 1) one
  unfold groups; omega
/-- The chain of the row, with one group for each place. -/
@[reducible] def engine (hp : Row p) : Engine where
  f := f p
  b := p.cores.block_digits.val
  dealers := (chain p.cores).D
  lines := lines p.cores
  groups := 6 * 256
  inner := (chain p.cores).inner.map (·.map term)
  last l := ((chain p.cores).lines.map (·.map term))[l.val]'(by simpa [lines] using l.2)
  seat := ⟨fun i => (i, ⟨_, line_lt hp i⟩), fun _ _ h => congrArg Prod.fst h⟩
  cuts := [p.cores.middle.val]
theorem instances_holds : Instances := fun p x hp hx => by
  have z := hp.fields
  have digits : 18 ≤ p.cores.block_digits.val ∧ p.cores.block_digits.val ≤ 19 := (by decide : ∀ l ∈ allRows, 18 ≤ l[4]! ∧ l[4]! ≤ 19) _ hp.mem
  have cuts : Cuts p (engine hp) := ⟨⟨rfl, rfl, List.ext_getElem (by simp [lines]) fun _ _ _ => by simp⟩, ⟨rfl, rfl, by simp⟩, fun _ => rfl⟩
  have m := NunatakCores.Proof.modelled_holds p.cores hp.cores _ cuts.chain rfl
  have eq (l : Fin (engine hp).lines) : ((engine hp).below l : ℤ) = (onLine p.cores l).block.1 ∧ ((engine hp).above l : ℤ) = (onLine p.cores l).block.2 := by
    have := (m.2 l).2.2 (.inr rfl)
    rw [this.1, this.2]; unfold onLine; simp [hp.coarse.1]
  have ok : (engine hp).Ok p.cores.cell_bits.val (kept p) := by
    refine ⟨by simp only [kept, List.sum_singleton]; omega, m.1, fun l => ?_⟩
    have s := hp.cores.block_small (r := l) l.2
    have := eq l
    have a := abs_lt.1 s.1
    have a' := abs_lt.1 s.2
    simp only [Common.q]
    omega
  have w := wide_enough hp hx
  have h := models_model hp
  let π : Model := { model p with dev := (chains x).dev }
  have fits : π.Ok := { h.ok with widths := w.2 }
  refine ⟨engine hp, π, cuts, ok, ⟨le_rfl, ?_, fun _ _ e => e⟩, ⟨(MoulinCores.Main.engineFits _ π ok ⟨le_rfl, ?_, fun _ _ e => e⟩).1 fits, h.sizes,
    fun i => ⟨rfl, Prod.ext (eq _).1 (eq _).2⟩, fun c => (h.crews.1 c).imp fun _ => id, fun S hS => (h.crews.2 S hS).imp fun _ => id⟩, rfl⟩
  all_goals
    show (chain p.cores).D ≤ N p
    have := (by decide : ∀ l ∈ allRows, ∀ y ∈ (table l[0]! l[1]! l[2]!).map (·.2), y.2 + 1 ≤ l[1]! ∨ y.2 ≤ l[1]! ∧ y.1 ≠ 1) _ hp.mem _ (chain_table hp)
    change dealers p + 1 ≤ N p ∨ dealers p ≤ N p ∧ lines p.cores ≠ 1 at this
    unfold dealers at this
    split_ifs at this <;> omega
theorem bounded_holds : Bounded := fun p x π M C C' N h h' m E hp hx hπ dev sub card hQ hT hE => by
  have s : (chains x).Serve π N := ⟨hπ.ok, (wide_enough hp hx).1, dev, hQ, hT⟩
  have r := ((meets_holds p hp).2 π hπ).2 M
  have b := MoulinCores.Join.bits_pos 252
  refine ⟨fun k A hA => ((MoulinCores.Main.joinedSecond π _ C C' N).2 _ A h h' m _ 204 s (r.1 k) sub card hA).trans
      ((MoulinCores.Main.ends _ _ _ _ _ _ _ E hπ.ok hQ (by positivity) hE).trans_eq ?_),
    fun k A hA => ((MoulinCores.Main.joinedFirst π _ _ C C' N).2 _ A h h' m _ 204 s (r.2 k) sub card hA).trans
      ((MoulinCores.Main.ends _ _ _ _ _ _ _ E hπ.ok hQ (by positivity) hE).trans_eq ?_)⟩ <;> (congr 1; ring)

end Refine.Serac.Proof
