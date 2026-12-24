import Seed.Proof.Dealing.Basic
/-! # Hiding and squares: each view has one law, by a one-to-one map of the draws -/
noncomputable section
namespace Seed.Dealing
open Classical Finset Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false

theorem share_comp {α : Type} [Fintype α] (Φ : α → α) (hΦ : Function.Injective Φ) (E : α → Prop) :
    share (fun z => E (Φ z)) = share E := by
  let e := Equiv.ofBijective Φ (Finite.injective_iff_bijective.1 hΦ)
  unfold share
  congr 2
  have : (univ.filter fun z => E (Φ z)) = (univ.filter E).map e.symm.toEmbedding := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm]
    rfl
  rw [this, card_map]

/-- The map of the draws for squares: A' = A - 2a λ and ζ' = ζ + A^2 - A'^2. -/
def sqMap (f : ℕ) (W : Finset F) (a : F) (z : (Fin f → F) × (Fin (2 * f) → F)) :
    (Fin f → F) × (Fin (2 * f) → F) :=
  let A := poly a z.1; let A' := A - C (2 * a) * lam W
  (tailCoeffs f A', tailCoeffs (2 * f) (poly 0 z.2 + A ^ 2 - A' ^ 2))

theorem sq_natDegree {f : ℕ} {W : Finset F} (hW : #W ≤ f) (a : F) (r : Fin f → F) :
    (poly a r - C (2 * a) * lam W).natDegree ≤ f :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (poly_natDegree _ _)
    ((Polynomial.natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW)))

theorem sq_eval_zero {f} (W : Finset F) (a : F) (r : Fin f → F) : (poly a r - C (2 * a) * lam W).eval 0 = -a := by
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, lam_eval_zero, poly_eval_zero]; ring

theorem sqMap_fst {f : ℕ} {W : Finset F} (hW : #W ≤ f) (a : F) (z : (Fin f → F) × (Fin (2 * f) → F)) :
    poly (-a) (sqMap f W a z).1 = poly a z.1 - C (2 * a) * lam W := by
  rw [sqMap, ← sq_eval_zero W a z.1]
  exact poly_tail (sq_natDegree hW a z.1)

theorem sqMap_snd {f : ℕ} {W : Finset F} (hW : #W ≤ f) (a : F) (z : (Fin f → F) × (Fin (2 * f) → F)) :
    poly 0 (sqMap f W a z).2 = poly 0 z.2 + poly a z.1 ^ 2 - (poly a z.1 - C (2 * a) * lam W) ^ 2 := by
  have h0 : (poly 0 z.2 + poly a z.1 ^ 2 - (poly a z.1 - C (2 * a) * lam W) ^ 2).eval 0 = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow, sq_eval_zero,
      poly_eval_zero, poly_eval_zero]; ring
  have hd : (poly 0 z.2 + poly a z.1 ^ 2 - (poly a z.1 - C (2 * a) * lam W) ^ 2).natDegree ≤ 2 * f := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le ((poly_natDegree _ _)) ?_)) ?_)
    · exact (Polynomial.natDegree_pow_le).trans (by have := poly_natDegree a z.1; nlinarith)
    · exact (Polynomial.natDegree_pow_le).trans (by have := sq_natDegree hW a z.1; nlinarith)
  rw [sqMap]; dsimp only
  conv_rhs => rw [← poly_tail hd, h0]

theorem sqMap_injective {f : ℕ} {W : Finset F} (hW : #W ≤ f) (a : F) : Function.Injective (sqMap f W a) := by
  intro z w h
  have h1 := congrArg (fun y => poly (-a) y.1) h
  have h2 := congrArg (fun y => poly 0 y.2) h
  simp only [sqMap_fst hW, sqMap_snd hW] at h1 h2
  have e1 : poly a z.1 = poly a w.1 := sub_left_injective h1
  rw [e1] at h2
  have e2 : poly 0 z.2 = poly 0 w.2 := by linear_combination h2
  refine Prod.ext ?_ ?_
  · rw [← tail_poly a z.1, ← tail_poly a w.1, e1]
  · rw [← tail_poly 0 z.2, ← tail_poly 0 w.2, e2]

/-- What the members of W and everyone see of a square's opening. -/
def sqView {f : ℕ} (W : Finset F) (a : F) (z : (Fin f → F) × (Fin (2 * f) → F)) : (F → F × F) × F[X] :=
  (fun j => if j ∈ W then ((poly a z.1).eval j, (poly 0 z.2).eval j) else (0, 0), poly a z.1 ^ 2 + poly 0 z.2)

theorem sqView_map {f : ℕ} {W : Finset F} (hW : #W ≤ f) (h0 : (0 : F) ∉ W) (a : F)
    (z : (Fin f → F) × (Fin (2 * f) → F)) : sqView W (-a) (sqMap f W a z) = sqView W a z := by
  unfold sqView
  rw [sqMap_fst hW, sqMap_snd hW]
  refine Prod.ext (funext fun j => ?_) (by ring)
  dsimp only
  split_ifs with hj
  · have hl := lam_eval_mem h0 hj
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      hl, mul_zero, sub_zero, add_sub_cancel_right]
  · rfl

theorem squares : Squares (F := F) := by
  intro f W a hW h0 E
  have e : ∀ b : F, (fun z : (Fin f → F) × (Fin (2 * f) → F) =>
      E (fun j => if j ∈ W then ((poly b z.1).eval j, (poly 0 z.2).eval j) else (0, 0)) (poly b z.1 ^ 2 + poly 0 z.2)) =
      fun z => (fun v : (F → F × F) × F[X] => E v.1 v.2) (sqView W b z) := fun _ => rfl
  rw [e, e, ← share_comp (sqMap f W a) (sqMap_injective hW a) (fun z => (fun v : (F → F × F) × F[X] => E v.1 v.2)
    (sqView W (-a) z))]
  simp only [sqView_map hW h0]

section Hiding
variable {d k U : ℕ} (W : Finset F) (g : Fin (k + U - 1) → F)
abbrev HDraws (d k U : ℕ) (F : Type) := (Fin U → Fin d → F) × (Fin k → F) × (Fin k → Fin d → F)

/-- What the members of W see of a dealing of x (their points of the dealt polynomials and of the blinds), and the
public response. -/
def hView (x : Fin U → F) (z : HDraws d k U F) : (F → Fin U → F) × (F → Fin k → F) × (Fin k → F[X]) :=
  (fun j i => if j ∈ W then (poly (x i) (z.1 i)).eval j else 0,
    fun j c => if j ∈ W then (poly (z.2.1 c) (z.2.2 c)).eval j else 0,
    fun c => poly (z.2.1 c) (z.2.2 c) + ∑ i : Fin U, C (weight g c.val i.val) * poly (x i) (z.1 i))

/-- The shift of the blinds that the shift of the dealt polynomials by (x' - x) λ asks. -/
def hShift (x x' : Fin U → F) (c : Fin k) : F[X] := ∑ i : Fin U, C (weight g c.val i.val) * (C (x' i - x i) * lam W)

/-- The map of the draws from the world of x to that of x'. -/
def hMap (x x' : Fin U → F) (z : HDraws d k U F) : HDraws d k U F :=
  (fun i => tailCoeffs d (poly (x i) (z.1 i) + C (x' i - x i) * lam W),
    fun c => (poly (z.2.1 c) (z.2.2 c) - hShift W g x x' c).eval 0,
    fun c => tailCoeffs d (poly (z.2.1 c) (z.2.2 c) - hShift W g x x' c))

variable {W}
theorem hShift_natDegree (hW : #W ≤ d) (x x' : Fin U → F) (c : Fin k) : (hShift W g x x' c).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW))

theorem hMap_fst (hW : #W ≤ d) (x x' : Fin U → F) (z : HDraws d k U F) (i : Fin U) :
    poly (x' i) ((hMap W g x x' z).1 i) = poly (x i) (z.1 i) + C (x' i - x i) * lam W := by
  have h0 : (poly (x i) (z.1 i) + C (x' i - x i) * lam W).eval 0 = x' i := by
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, lam_eval_zero, poly_eval_zero]; ring
  have hd : (poly (x i) (z.1 i) + C (x' i - x i) * lam W).natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (poly_natDegree _ _)
      ((Polynomial.natDegree_C_mul_le _ _).trans ((lam_natDegree W).trans hW)))
  rw [hMap]; dsimp only
  conv_rhs => rw [← poly_tail hd, h0]

theorem hMap_snd (hW : #W ≤ d) (x x' : Fin U → F) (z : HDraws d k U F) (c : Fin k) :
    poly ((hMap W g x x' z).2.1 c) ((hMap W g x x' z).2.2 c) = poly (z.2.1 c) (z.2.2 c) - hShift W g x x' c := by
  have hd : (poly (z.2.1 c) (z.2.2 c) - hShift W g x x' c).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (poly_natDegree _ _) (hShift_natDegree g hW x x' c))
  rw [hMap]; dsimp only
  exact poly_tail hd

theorem hView_map (hW : #W ≤ d) (h0 : (0 : F) ∉ W) (x x' : Fin U → F) (z : HDraws d k U F) :
    hView W g x' (hMap W g x x' z) = hView W g x z := by
  unfold hView
  refine Prod.ext (funext fun j => funext fun i => ?_) (Prod.ext (funext fun j => funext fun c => ?_) (funext fun c => ?_))
  · dsimp only
    split_ifs with hj
    · rw [hMap_fst g hW, Polynomial.eval_add, Polynomial.eval_mul, lam_eval_mem h0 hj, mul_zero, add_zero]
    · rfl
  · dsimp only
    split_ifs with hj
    · rw [hMap_snd g hW, Polynomial.eval_sub]
      have : (hShift W g x x' c).eval j = 0 := by
        rw [hShift, Polynomial.eval_finsetSum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_mul, lam_eval_mem h0 hj, mul_zero, mul_zero]
      rw [this, sub_zero]
    · rfl
  · dsimp only
    rw [hMap_snd g hW]
    simp only [hMap_fst g hW, hShift, mul_add, Finset.sum_add_distrib]
    ring

theorem hMap_injective (hW : #W ≤ d) (x x' : Fin U → F) : Function.Injective (hMap (d := d) W g x x') := by
  intro z w h
  have h1 : ∀ i, poly (x i) (z.1 i) = poly (x i) (w.1 i) := fun i => by
    have := congrArg (fun y : HDraws d k U F => poly (x' i) (y.1 i)) h
    rw [hMap_fst g hW, hMap_fst g hW] at this
    exact add_right_cancel this
  have h2 : ∀ c, poly (z.2.1 c) (z.2.2 c) = poly (w.2.1 c) (w.2.2 c) := fun c => by
    have := congrArg (fun y : HDraws d k U F => poly (y.2.1 c) (y.2.2 c)) h
    rw [hMap_snd g hW, hMap_snd g hW] at this
    exact sub_left_injective this
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun c => ?_) (funext fun c => ?_))
  · rw [← tail_poly (x i) (z.1 i), ← tail_poly (x i) (w.1 i), h1 i]
  · rw [← poly_eval_zero (z.2.1 c) (z.2.2 c), ← poly_eval_zero (w.2.1 c) (w.2.2 c), h2 c]
  · rw [← tail_poly (z.2.1 c) (z.2.2 c), ← tail_poly (w.2.1 c) (w.2.2 c), h2 c]
end Hiding

theorem hides : Hiding (F := F) := by
  intro d k U W g x x' hW h0 E
  have e : ∀ y : Fin U → F, (fun z : HDraws d k U F =>
      E (fun j i => if j ∈ W then (poly (y i) (z.1 i)).eval j else 0)
        (fun j c => if j ∈ W then (poly (z.2.1 c) (z.2.2 c)).eval j else 0)
        fun c => poly (z.2.1 c) (z.2.2 c) + ∑ i : Fin U, C (weight g c.val i.val) * poly (y i) (z.1 i)) =
      fun z => (fun v : (F → Fin U → F) × (F → Fin k → F) × (Fin k → F[X]) => E v.1 v.2.1 v.2.2) (hView W g y z) :=
    fun _ => rfl
  rw [e, e, ← share_comp (hMap W g x x') (hMap_injective g hW x x')
    (fun z => (fun v : (F → Fin U → F) × (F → Fin k → F) × (Fin k → F[X]) => E v.1 v.2.1 v.2.2) (hView W g x' z))]
  simp only [hView_map g hW h0]
end Seed.Dealing
