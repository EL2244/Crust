import Graupel.Keygen.Links.Statement.Tools
import Graupel.Keygen.Whole.Proof.Laws.ErrorsTools
import Graupel.Proof.Smudging
import Common.Tools.Prog
/-! # Uniform tapes give the draws of an uploader -/
noncomputable section
namespace Graupel.Keygen.Links.Tapes
open Classical Finset Function Common Whole Whole.PerGroup
open scoped ENNReal

theorem unif_indep (κ α : Type) [Fintype κ] [Fintype α] [Nonempty α] {_ : Fintype (κ → α)} {_ : Nonempty (κ → α)} :
    unif (κ → α) = indep fun _ : κ => unif α := by
  ext z
  rw [indep_apply, unif_apply, Fintype.card_eq_nat_card, Nat.card_fun]
  simp [PMF.uniformOfFintype_apply, ENNReal.inv_pow]
/-- Weights that are 0 add nothing. -/
theorem weightedSum_pad (p : PMF ℤ) (ws : List ℕ) (m : ℕ) : weightedSum p (ws ++ List.replicate m 0) = weightedSum p ws := by
  unfold weightedSum
  rw [List.foldl_append]
  generalize ws.foldl _ _ = acc
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    refine Eq.trans (congrArg (List.foldl _ · _) (ext_mean fun g => ?_)) ih
    simp
theorem weightedSum_le {α : Type} (p : PMF α) (f : α → ℤ) (ws : List ℕ) {n : ℕ} (h : ws.length ≤ n) :
    weightedSum (f <$> p) ws = (fun u => ∑ j : Fin n, (ws.getD j 0 : ℤ) * f (u j)) <$> each n fun _ => p := by
  rw [← weightedSum_pad _ ws (n - ws.length), weightedSum_eq (n := n) _ _ _ (by simp; omega)]
  congr 1; funext u
  refine sum_congr rfl fun j _ => ?_
  congr 2
  by_cases c : j.val < ws.length
  · exact List.getD_append _ _ _ _ c
  · rw [List.getD_append_right _ _ _ _ (not_lt.1 c), List.getD_eq_default _ _ (not_lt.1 c)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem table_eq (s : ℝ) (K : ℕ) : tableDraw s K 16 = scan s K <$> unif _ := rfl
theorem chain_eq (i : ℕ) (named : List ℕ) (h : i + named.length ≤ 20) : Whole.chain i named = (unif NoiseBytes).map (chained i named) := by
  rw [Whole.chain, table_eq, weightedSum_le (n := 20) _ _ _ (by simpa using h), ← unif_pi]; rfl
theorem first_eq (s : ℝ) (K : ℕ) : tableDraw s K 16 = (unif NoiseBytes).map fun y => scan s K (y 0) := ext_mean fun g => by
  rw [table_eq, unif_pi (n := 20), each_succ]
  simp only [mean_map, mean_map', mean_bind', mean_pure', Fin.cons_zero, mean_const]

/-- The draw of one mask of a projection, and of one error. -/
def maskAt (i : Fin 28672) (y : NoiseBytes) : ℤ := let b := i.val / 512
  if b < 51 then chained 3 [60, 6] y else if b < 54 then chained 5 [4218] y else if b = 54 then chained 6 [6962] y else chained 5 [6747] y
def errorAt (g : Group) (y : NoiseBytes) : ℤ := if g.Seed then chained 2 [22, 8] y else scan (√25.92) 60 (y 0)
theorem maskChain_eq (i : Fin 28672) : maskChain i = (unif NoiseBytes).map (maskAt i) := by
  unfold maskChain maskAt
  dsimp only
  split_ifs <;> exact chain_eq _ _ (by simp)
theorem errorDraw_eq (g : Group) : errorDraw g = (unif NoiseBytes).map (errorAt g) := by
  unfold errorDraw errorAt
  split_ifs
  · exact chain_eq _ _ (by simp)
  · exact first_eq ..
section
variable {a b β : Type} [Fintype a] [Fintype b] (p : PMF β)
theorem mean_elim (G : (a ⊕ b → β) → ℝ≥0∞) : mean (indep fun _ : a ⊕ b => p) G =
    mean (indep fun _ : a => p) fun y => mean (indep fun _ : b => p) fun z => G (Sum.elim y z) := by
  rw [← mean_indep_sum (fun _ : a ⊕ b => p) fun y z => G (Sum.elim y z)]
  exact congrArg _ (funext fun z => congrArg G (Sum.elim_comp_inl_inr z).symm)
theorem mean_uncurry (G : (a × b → β) → ℝ≥0∞) : mean (indep fun _ : a × b => p) G =
    mean (indep fun _ : a => indep fun _ : b => p) fun y => G (uncurry y) :=
  mean_indep_curry (fun _ : a × b => p) fun y => G (uncurry y)
end
theorem mean_errors (G : Errors → ℝ≥0∞) :
    mean (unif ErrorTape) (fun u => G (errors u)) = mean (indep fun g => partsOf (errorDraw g)) G := by
  have e (g : Group) : partsOf (errorDraw g) = (indep fun _ : Fin 4 × Fin 15360 => unif NoiseBytes).map fun y a k => errorAt g (y (a, k)) :=
    ext_mean fun φ => by rw [partsOf_eq, errorDraw_eq, mean_map, mean_map, mean_indep_map]
  rw [funext e, mean_indep_map, unif_indep, mean_uncurry]
  rfl
theorem mean_masks (G : Draw → ℝ≥0∞) : mean (unif MaskTape) (fun u => G (masks u)) =
    mean (indep fun _ => Whole.chain 12 [5018819977]) fun a => mean (indep fun _ => Whole.chain 19 [650 * 2 ^ 43]) fun b =>
    mean (indep maskChain) fun c => mean (indep fun _ => Whole.chain 9 [5764803]) fun d =>
    mean (indep fun _ => Whole.chain 10 [49407927]) fun e => mean (indep fun _ => Whole.chain 12 [5018819977]) fun f =>
      G ⟨a, b, c, d, e, f, 0⟩ := by
  rw [funext maskChain_eq, chain_eq 12 _ (by simp), chain_eq 19 _ (by simp), chain_eq 9 _ (by simp), chain_eq 10 _ (by simp), unif_indep]
  simp only [mean_indep_map, mean_elim]
  rfl
/-- **The two tapes give the law of the draws.** -/
theorem mean_draw (G : Draw → ℝ≥0∞) :
    (mean (unif MaskTape) fun u => mean (unif ErrorTape) fun w => G { masks u with e := errors w }) = mean Draw.law G := by
  rw [mean_masks fun f => mean (unif ErrorTape) fun w => G { f with e := errors w }]
  simp only [Draw.law, mean_bind', mean_pure', ← mean_errors]
end Graupel.Keygen.Links.Tapes
