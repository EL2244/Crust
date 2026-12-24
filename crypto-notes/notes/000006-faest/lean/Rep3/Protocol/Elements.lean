import Rep3.Spec.Recording
import Rep3.Protocol.Implemented
/-! How much randomness the implemented check draws. -/
namespace Faest.Rep3.Three
open List (range range')
namespace Plans

/-- What a fold into `k` parts tosses and reshares, if the parts are numbered from `first`. -/
def foldElements (first k : Nat) : Nat :=
  k - first + ((square (range' first (k + 1 - first))).filter fun (a, b) => a ≤ b ∧ a < k).length

theorem elements_eq (p : Plan) : p.elements =
    p.vars + 163 + ((range p.folds.length).map fun j => foldElements (p.first j) (p.fold j).k).sum + 2 * p.length := by
  have s0 : (p.slots 0).length = 161 := show ((plainPlan []).slots 0).length = 161 by decide +kernel
  have add (l : List Nat) (f g : Nat → Nat) : (l.map fun j => f j + g j).sum = (l.map f).sum + (l.map g).sum := by induction l <;> grind
  simp only [Plan.elements, List.range_succ_eq_map (n := p.folds.length + 1), List.range_succ_eq_map (n := p.folds.length), List.map_cons,
    List.sum_cons, List.map_map, Function.comp_def, s0, foldElements, add]
  simp only [Plan.tossed, Plan.slots, Plan.indices]
  omega

theorem elements_le (T : Transcript) : T.plan.elements ≤ T.plan.vars + T.blocks / 512 + 3600 := by
  have a : foldElements 0 32 = 592 := by decide +kernel
  have b : foldElements 1 4 = 12 := by decide +kernel
  have c : foldElements 1 8 = 42 := by decide +kernel
  have d : foldElements 1 16 = 150 := by decide +kernel
  have e : foldElements 1 32 = 558 := by decide +kernel
  have f : T.plan.folds = blockFolds [4, 8, 16, 32] T.blocks := rfl
  rw [elements_eq]
  simp only [Plan.first, Plan.fold, Plan.length, f, blockFolds]
  generalize T.blocks = n
  repeat' split
  all_goals
    simp [List.range_succ, blockFold, a, b, c, d, e]
    omega

theorem large_le (ps : List Product) : ps.length ≤ packedSize ps ∧ 128 * (single ps).large.length ≤ packedSize ps := by
  have e : (single ps).large.length = ps.countP (·.field = .big) := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [single, List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.countP_cons, isSmall] at ih ⊢
      rw [← ih]
      by_cases h : p.field = .big <;> simp [h, Function.comp_def]
  rw [e]; clear e
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [packedSize, List.length_cons, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    generalize List.sum (α := Nat) _ = n at ih ⊢
    cases p.field <;> simp [Subfield.size] <;> omega

end Plans
open Plans

theorem single_valid (ps : List Product) : (single ps).plan.Valid ps := implementedPlanValid _ _ (records_single ps).1

theorem single_blocks (ps : List Product) : (single ps).blocks = (ps.length + 32767) / 32768 + ((single ps).large.length + 511) / 512 := by
  simp [single, Transcript.blocks, Transcript.allTiles, Transcript.groups, Function.comp_def, sum_const]

theorem product_vars (tiles gate large) :
    (Transcript.mk [.product] tiles gate large).coins.length = (Transcript.mk [.product] tiles gate large).blocks + 6 := by
  simp only [Transcript.coins, Transcript.blocks, Transcript.allTiles, List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_cons,
    List.flatMap_nil, List.length_append, List.length_cons, List.length_map, List.length_range, List.map_map, Function.comp_def, sum_const,
    List.append_nil, Kind.relations, List.length_nil]
  omega

theorem single_vars (ps : List Product) : (single ps).plan.vars = (single ps).blocks + 6 := product_vars ..

theorem single_folds (ps : List Product) : (single ps).plan.folds.length ≤ 5 := (single_valid ps).folds.2

theorem single_elements (ps : List Product) : 128 * (single ps).plan.elements ≤ packedSize ps / 128 + 2 ^ 19 := by
  have := elements_le (single ps)
  have := large_le ps
  rw [single_vars, single_blocks] at *
  omega

end Faest.Rep3.Three
