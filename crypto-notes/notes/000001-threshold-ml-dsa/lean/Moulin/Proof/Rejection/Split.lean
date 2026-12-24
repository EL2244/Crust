import Moulin.Proof.Rejection.Cells
import Moulin.Proof.Rejection.Verdict
open Moulin.Proof
open MeasureTheory Finset
noncomputable section
namespace Moulin.Verdict.Bridge
open Common Moulin.Rejection Moulin.Rejection.Bridge Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Window Classical

def rateOn (cell : Fp → ℕ → Prop) (v : Fp) : ℝ :=
  density * ∑ y : Fp with cell v ((v - y).val / 2 ^ 37), Real.exp (-(y.val : ℝ) / (6 * variance))
def chanceOn (cell : Fp → ℕ → Prop) (v : Fp) (y : ℤ) : ℝ :=
  ((unif Coin).toOuterMeasure {u | cell v ((v - (y + u.E)).val / 2 ^ 37)}).toReal
def onCells (ρ : Row) (s : Pair) (cell : Fp → ℕ → Prop) : _root_.Moulin.Rejection.Test (Fp × Challenge) 1 where
  ν := (test ρ s).ν
  p₀ a _ := rateOn cell a.1
  p a _ x := chanceOn cell a.1 (linearForm a.2.1 (cross ρ x s) (gram ρ s))
theorem rateOn_eq (cell : Fp → ℕ → Prop) (v : Fp) : rateOn cell v = Cells.rateC cell v := by
  have l : Chain.constants.lam = 1 / (6 * variance) := by norm_num [Cst.lam, Cst.nat, Chain.constants, variance]
  have n : Chain.constants.nat = 6 * variance := by norm_num [Cst.nat, Chain.constants, variance]
  rw [Cells.rateC, n, Cid, Cdig, fh0, tI, xI, hU]
  simp only [pI, l, Fin.val_zero, pow_zero]
  rfl
open Moulin.Proof.Test Moulin.Proof.Cells in
theorem fair_cells {ρ : Row} (hρ : ρ ∈ [Row.small, Row.large]) {s : Pair} (hs : KeyTest s) {cell : Fp → ℕ → Prop}
    (hF : Fam (old ρ) cell) : (onCells ρ s cell).Fair ρ.B := by
  have fin (hB : 0 < ρ.B) (G : Gate Nonce.rho (ρ.B / (1 - 1 / 16476570255361)) (9 * ρ.B) (84 / 5 * ρ.B) (369 / 500)
      (989 / 1000) (9 / 2 ^ 45) (actsC (old ρ) cell s (9 * ρ.B))) : (onCells ρ s cell).Fair ρ.B :=
    fair_core (fun a => (a.1, a.2.1)) hB G (shift_place ρ s) (fun a => (rateOn_eq cell a.1).symm) fun a x => by
      simp only [actsC, sc_eq]
      rw [if_neg (not_not.2 (picked a.2)), if_pos (whole_place x), floor_place]
      rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · refine fin (by norm_num [Row.small]) ?_
    have r := room_small
    rw [Room, small_B] at r
    rw [small_B]
    refine gate_cells hF s (fun c => NumA.gateNumS64 (rowC hF c s _) (hne hF c s))
      (fun c => keyB _ 4 (by decide) rfl (passes (by decide) rfl hs) c r) fun c => ?_
    exact cb_le (Th := 1341888974713) (ThM := 10705314658420) (rowC hF c s _) (by exact_mod_cast NumA.bThS64.1)
      (by exact_mod_cast NumA.bMS64.2) (by unfold NumA.bS64; exact NumA.bSS64.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)
  · refine fin (by norm_num [Row.large]) ?_
    have r := room_large
    rw [Room, large_B] at r
    rw [large_B]
    refine gate_cells hF s (fun c => NumA.gateNumS128 (rowC hF c s _) (hne hF c s))
      (fun c => keyB _ 4 (by decide) rfl (passes (by decide) rfl hs) c r) fun c => ?_
    exact cb_le (Th := 1608560234020) (ThM := 10207528307714) (rowC hF c s _) (by exact_mod_cast NumA.bThS128.1)
      (by exact_mod_cast NumA.bMS128.2) (by unfold NumA.bS128; exact NumA.bSS128.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)

theorem sum_parts {α M : Type} {k : ℕ} [Fintype α] [AddCommMonoid M] (Q : Fin k → α → Prop) (U : α → Prop)
    [i1 : ∀ d, DecidablePred (Q d)] [i2 : DecidablePred U] (hU : ∀ y, U y ↔ ∃ d, Q d y)
    (hQ : ∀ y d d', Q d y → Q d' y → d = d') (f : α → M) : ∑ d, ∑ y with Q d y, f y = ∑ y with U y, f y := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : U y
  · obtain ⟨d, hd⟩ := (hU y).1 h
    rw [if_pos h, Finset.sum_eq_single d (fun d' _ n => if_neg fun q => n (hQ y _ _ q hd)) (by simp), if_pos hd]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun d _ => if_neg fun q => h ((hU y).2 ⟨d, q⟩)
theorem outer_fin {α : Type} [Fintype α] (μ : PMF α) (E : α → Prop) : μ.toOuterMeasure {u | E u} = ∑ u with E u, μ u := by
  rw [PMF.toOuterMeasure_apply_fintype, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by by_cases h : E u <;> simp [Set.indicator, h]
theorem chance_parts {α : Type} {k : ℕ} [Fintype α] (μ : PMF α) (Q : Fin k → α → Prop) (U : α → Prop)
    (hU : ∀ y, U y ↔ ∃ d, Q d y) (hQ : ∀ y d d', Q d y → Q d' y → d = d') :
    ∑ d, (μ.toOuterMeasure {u | Q d u}).toReal = (μ.toOuterMeasure {u | U u}).toReal := by
  rw [← ENNReal.toReal_sum fun d _ => by rw [outer_fin]; exact ENNReal.sum_ne_top.2 fun u _ => μ.apply_ne_top u]
  simp only [outer_fin]
  rw [sum_parts Q U hU hQ]
theorem cell_lt (z : Fp) : z.val / 2 ^ 37 < 120 := by
  have := ZMod.val_lt z; change z.val < 16476570255361 at this; omega

variable {ρ : Row} {k : ℕ} (D : Split ρ k)
def union (v : Fp) (j : ℕ) : Prop := ∃ d, D.opens v d j
def Held (d : Fin k) (v : Fp) : Prop := ∃ j < 120, D.opens v d j
def group (d : Fin k) (v : Fp) (j : ℕ) : Prop := if Held D d v then D.opens v d j else union D v j
theorem fam_union : Cells.Fam (old ρ) (union D) :=
  ⟨fun v j ⟨d, hd⟩ hj => D.inside v d j hj hd, fun v => by obtain ⟨d, j, hj, h⟩ := D.some v; exact ⟨j, hj, d, h⟩⟩
theorem fam_group (d : Fin k) : Cells.Fam (old ρ) (group D d) := by
  refine ⟨fun v j hc hj => ?_, fun v => ?_⟩
  · unfold group at hc
    split_ifs at hc
    exacts [D.inside v d j hj hc, (fam_union D).sub v j hc hj]
  · by_cases h : Held D d v
    · obtain ⟨j, hj, ho⟩ := h
      exact ⟨j, hj, by unfold group; rw [if_pos ⟨j, hj, ho⟩]; exact ho⟩
    · obtain ⟨j, hj, ho⟩ := (fam_union D).ne v
      exact ⟨j, hj, by unfold group; rw [if_neg h]; exact ho⟩
theorem fairSplit : FairSplit := fun ρ hρ s hs k D => by
  have U := fair_cells hρ hs (fam_union D)
  have G (d) := fair_cells hρ hs (fam_group D d)
  have one (f : Fin 1 → ℝ) : ∑ j, f j = f 0 := Fin.sum_univ_one f
  have s0 (a) : ∑ d, (D.test s).p₀ a d = ∑ j, (onCells ρ s (union D)).p₀ a j := by
    rw [one]
    simp only [Split.test, onCells, rateOn, ← mul_sum]
    exact congrArg (density * ·) (sum_parts (i1 := _) (i2 := _) (fun d y => D.opens a.1 d ((a.1 - y).val / 2 ^ 37))
      (fun y => union D a.1 ((a.1 - y).val / 2 ^ 37)) (fun _ => Iff.rfl) (fun _ d d' => D.apart a.1 d d' _) _)
  have s1 (a x) : ∑ d, (D.test s).p a d x = ∑ j, (onCells ρ s (union D)).p a j x := by
    rw [one]
    exact chance_parts _ _ _ (fun _ => Iff.rfl) fun _ d d' => D.apart a.1 d d' _
  have held (a : Fp × Challenge) (d) (h : Held D d a.1) : (D.test s).p₀ a d = (onCells ρ s (group D d)).p₀ a 0 ∧
      ∀ x, (D.test s).p a d x = (onCells ρ s (group D d)).p a 0 x := by
    have e : group D d a.1 = D.opens a.1 d := funext fun _ => if_pos h
    simp only [Split.test, onCells, rateOn, chanceOn, e]
    exact ⟨trivial, fun _ => trivial⟩
  have empty (a : Fp × Challenge) (d) (h : ¬ Held D d a.1) : (D.test s).p₀ a d = 0 ∧ ∀ x, (D.test s).p a d x = 0 := by
    simp only [Split.test]
    refine ⟨by rw [Finset.filter_false_of_mem fun y _ ho => h ⟨_, cell_lt _, ho⟩, sum_empty, mul_zero], fun x => ?_⟩
    rw [Set.eq_empty_of_forall_notMem (s := {u : Coin | _}) fun u ho => h ⟨_, cell_lt _, ho⟩, measure_empty]
    rfl
  refine ⟨U.shift_le, fun a d => ?_, fun a => s0 a ▸ U.p₀_pos a, fun a => s0 a ▸ U.p₀_le a, fun a => s0 a ▸ U.room a,
    fun a d x => ENNReal.toReal_nonneg, fun a x => s1 a x ▸ U.p_le a x, fun a d x z => ?_, fun a d x h1 h2 => ?_,
    fun a d x h1 h2 => ?_, fun a x h1 h2 => by rw [s0, s1]; exact U.above_ge a x h1 h2⟩ <;> by_cases h : Held D d a.1
  · rw [(held a d h).1]; exact (G d).p₀_nonneg _ _
  · rw [(empty a d h).1]
  · have := (G d).p₀_pos a
    rw [one, ← (held a d h).1] at this
    exact absurd z this.ne'
  · exact (empty a d h).2 x
  · rw [(held a d h).1, (held a d h).2]; exact (G d).window a 0 x h1 h2
  · rw [(empty a d h).1, (empty a d h).2]; simp
  · rw [(held a d h).1, (held a d h).2]; exact (G d).above_le a 0 x h1 h2
  · rw [(empty a d h).1, (empty a d h).2]; simp
theorem split_exists : ∀ ρ ∈ [Row.small, Row.large], Nonempty (Split ρ 2) := fun ρ hρ =>
  ⟨⟨fun v d j => Admitted ρ v j ∧ j % 2 = d, fun _ _ _ _ h => h.1, fun _ _ _ _ h h' => Fin.ext (h.2.symm.trans h'.2), fun v => by
    have ne : ∃ j, 2 ^ 37 * j < 16476570255361 ∧ Proof.Admitted (old ρ) v j := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
      rcases hρ with rfl | rfl <;> exact Test.cell_ne _ (by decide) (by decide) v
    obtain ⟨j, hj, a⟩ := ne
    exact ⟨⟨j % 2, by omega⟩, j, by omega, a, rfl⟩⟩⟩
theorem claim : Claim := ⟨linear, masked, bounds, fair, hides, fairSplit⟩
end Moulin.Verdict.Bridge
