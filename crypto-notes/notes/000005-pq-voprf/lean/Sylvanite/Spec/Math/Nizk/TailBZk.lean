import Sylvanite.Spec.Lemmas.Math.Nizk.TailBZkLemmas
import Sylvanite.Spec.Lemmas.Math.Nizk.TailBAlg
import Sylvanite.Spec.Lemmas.Eqns.Spec.Nizk.Core
/-!
Zero knowledge of the oracle proof with tail B.
-/
open Polynomial
open scoped ENNReal
namespace Sylvanite.Nizk.TailB
open TailBZk
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype F] [Inhabited X] [Fintype X]
  [Fintype Con] [DecidableEq Con] [Fintype Grp] {m k l η nz ρ nb dq g : ℕ}
  (T : TailB F St X Con Grp m k l η nz ρ nb dq)

/-- The rows of a prover whose masks `T_j` sum to `δ_j` over `Ω`. -/
noncomputable def rowsδ (δ : Fin ρ → F) (W : Fin m → Fin k → F) (c : Coins F m k l η ρ nb) :
    Row m ρ nb → F[X]
  | .inl i => T.rows W c (.inl i)
  | .inr j => T.rowA c j + C ((k : F)⁻¹ * δ j)

/-- The view of that prover when it announces `z`. -/
noncomputable def viewδ (st : St) (xs : List X) (S : List ℕ) (z : Fin nz → F) (δ : Fin ρ → F)
    (W : Fin m → Fin k → F) (c : Coins F m k l η ρ nb) :
    List (Msg F (k + l) η nz ρ dq) × List (Leaf F (Row m ρ nb) η) :=
  ([.c (degMsg (T.chalΓ xs) (T.rowsδ δ W c) c.M), .z z,
    .q fun j => toFn _ (T.rowsδ δ W c (.inr j) + T.shifted (rowB c j) +
      T.body st (xs.getD 1 default) (T.chalβ xs j) (T.rowW W c.r))],
   S.map fun i => leafAt (T.rowsδ δ W c) c.M (T.pt i))

omit [Fintype F] [Fintype X] [DecidableEq Con] in
theorem view_eq (st : St) (W) (xs : List X) (h : xs.length = 3) (S : List ℕ) :
    T.iop.view st W xs S = T.viewδ st xs S (T.front.proj st (xs.getD 1 default) W) 0 W := by
  have e : ∀ c, T.rowsδ 0 W c = T.rows W c := fun c => by
    funext i; rcases i with i | j <;> simp [rowsδ, rows]
  obtain ⟨a, b, d, rfl⟩ := List.length_eq_three.1 h
  funext c
  simp [Iop.view, Iop.transcript, viewδ, e, iop, msg, List.range_succ, chalΓ, chalβ, rows]

variable {T}

/-- A change of table, mask sums and row blinding that keeps the opened values and the batched
sums can be absorbed by the other coins. -/
theorem transfer (wf : T.Wf g) (st : St) (xs : List X) (S : List ℕ) (hS : T.iop.Opens l S) (z)
    (δ δ' : Fin ρ → F) (W W' : Fin m → Fin k → F) (Δ : Polys F m l)
    (hsum : ∀ r r' : Polys F m l, ∀ j,
      T.sumΩ (T.body st (xs.getD 1 default) (T.chalβ xs j) (T.rowW W r)) + δ j
      = T.sumΩ (T.body st (xs.getD 1 default) (T.chalβ xs j) (T.rowW W' r')) + δ' j)
    (hpt : ∀ r i, ∀ x ∈ S, (T.rowW W' (r + Δ) i).eval (T.pt x) = (T.rowW W r i).eval (T.pt x)) :
    ∃ Φ : Coins F m k l η ρ nb → Coins F m k l η ρ nb, Function.Injective Φ ∧
      ∀ c, (Φ c).r = c.r + Δ ∧ T.viewδ st xs S z δ' W' (Φ c) = T.viewδ st xs S z δ W c := by
  set x₁ := xs.getD 1 default
  have hinj : Set.InjOn T.pt S.toFinset := wf.pt_inj.mono fun i hi =>
    Finset.mem_range.2 (hS.2.2 i (List.mem_toFinset.1 hi))
  have hcard : S.toFinset.card ≤ l := (List.toFinset_card_le _).trans hS.2.1
  have key := fun (r : Polys F m l) (j : Fin ρ) =>
    split T.shift wf.shift_prev wf.shift_top S.toFinset T.pt hinj hcard
      (T.body st x₁ (T.chalβ xs j) (T.rowW W r) - T.body st x₁ (T.chalβ xs j) (T.rowW W' (r + Δ)))
      ((natDegree_sub_le _ _).trans (max_le
        (T.natDegree_body wf.ω_inj wf.deg_lin wf.deg_quad _ _ _ (T.natDegree_rowW wf.ω_inj _ _))
        (T.natDegree_body wf.ω_inj wf.deg_lin wf.deg_quad _ _ _ (T.natDegree_rowW wf.ω_inj _ _))))
      (fun i hi => by
        simp only [eval_sub, eval_body, hpt r _ i (List.mem_toFinset.1 hi), sub_self])
  choose A B hA hB hA0 hB0 hD using key
  -- the change of every row
  let ΔP : Polys F m l → Row m ρ nb → F[X] := fun r i => match i with
    | .inl (.inl i) => T.rowW W' (r + Δ) i - T.rowW W r i
    | .inl (.inr js) => B r js.1 js.2
    | .inr j => A r j
  have hdeg : ∀ r i, (ΔP r i).natDegree ≤ k + l := by
    rintro r ((i | js) | j)
    · exact (natDegree_sub_le _ _).trans
        (max_le (T.natDegree_rowW wf.ω_inj _ _ _) (T.natDegree_rowW wf.ω_inj _ _ _))
    · exact hB ..
    · exact hA ..
  have hzero : ∀ r i, ∀ x ∈ S, (ΔP r i).eval (T.pt x) = 0 := by
    rintro r ((i | js) | j) x hx
    · simp only [ΔP, eval_sub, hpt r i x hx, sub_self]
    · exact hB0 _ _ _ _ (List.mem_toFinset.2 hx)
    · exact hA0 _ _ _ (List.mem_toFinset.2 hx)
  let ΔM : Polys F m l → Fin η → F[X] := fun r j => ∑ i, C (T.chalΓ xs j i) * ΔP r i
  have hM : ∀ r j, ofFn (k + l + 1) (toFn (k + l + 1) (ΔM r j)) = ΔM r j := fun r j =>
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hdeg r i)))
  let Φ : Coins F m k l η ρ nb → Coins F m k l η ρ nb := fun c =>
    ⟨c.r + Δ, c.B + fun j s => toFn _ (B c.r j s), c.A + fun j => toFn _ (A c.r j),
      c.M - fun j => toFn _ (ΔM c.r j)⟩
  refine ⟨Φ, ?_, fun c => ⟨rfl, ?_⟩⟩
  · rintro ⟨r, b, a, M⟩ ⟨r', b', a', M'⟩ h
    simp only [Φ, Coins.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    rw [add_left_inj] at h1 h2
    rw [sub_left_inj] at h3
    rw [h1, h2, h3]
  have eB : ∀ j s, rowB (Φ c) j s = rowB c j s + B c.r j s := fun j s => by
    simp only [rowB, Φ, Pi.add_apply, map_add,
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2 (hB c.r j s))]
  have eS : ∀ j, T.shifted (rowB (Φ c) j) = T.shifted (rowB c j) + T.shifted (B c.r j) := fun j => by
    simp only [shifted, eB, mul_add, Finset.sum_add_distrib]
  have eA : ∀ j, T.rowsδ δ' W' (Φ c) (.inr j) = T.rowsδ δ W c (.inr j) + A c.r j := fun j => by
    have h1 : T.sumΩ (A c.r j + T.shifted (B c.r j)) = δ' j - δ j := by
      have := congrArg T.sumΩ (hD c.r j)
      have e : ∀ p q, T.sumΩ (p - q) = T.sumΩ p - T.sumΩ q := fun p q => by
        simp [sumΩ, Finset.sum_sub_distrib]
      rw [e] at this
      rw [shifted, ← this]; linear_combination hsum c.r (c.r + Δ) j
    have h2 : ofFn (k + l + 1) ((Φ c).A j) = ofFn (k + l + 1) (c.A j) + A c.r j := by
      simp only [Φ, Pi.add_apply, map_add,
        ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2 (hA c.r j))]
    simp only [rowsδ, rowA, eS, h2]
    rw [add_add_add_comm, T.sumΩ_add, h1]
    simp only [mul_add, mul_sub, map_add, map_sub]
    ring
  have eP : ∀ i, T.rowsδ δ' W' (Φ c) i = T.rowsδ δ W c i + ΔP c.r i := by
    rintro ((i | js) | j)
    · simp [rowsδ, rows, ΔP, Φ]
    · exact eB ..
    · exact eA j
  have eM : ∀ j, ofFn (k + l + 1) ((Φ c).M j) = ofFn (k + l + 1) (c.M j) - ΔM c.r j := fun j => by
    simp only [Φ, Pi.sub_apply, map_sub, hM]
  refine Prod.ext ?_ (List.map_congr_left fun x hx => Prod.ext ?_ ?_)
  · simp only [viewδ, List.cons.injEq, Msg.c.injEq, Msg.q.injEq, and_true, true_and]
    constructor
    · funext j
      simp only [degMsg, eM, eP, mul_add, Finset.sum_add_distrib, ΔM]
      exact congrArg _ (by ring)
    · funext j
      refine congrArg _ ?_
      rw [eA, eS, show (Φ c).r = c.r + Δ from rfl]
      have : _ = _ + T.shifted (B c.r j) := hD c.r j
      linear_combination -this
  · funext i
    simp only [leafAt, eP, eval_add, hzero _ _ x hx, add_zero]
  · funext j
    simp only [leafAt, eM, eval_sub, ΔM, eval_finsetSum, eval_mul, hzero _ _ x hx, mul_zero,
      Finset.sum_const_zero, sub_zero]

omit [Fintype F] [Fintype X] [DecidableEq Con] [Inhabited X] [Fintype Con] [Fintype Grp] in
theorem eval_rowW_add (W W') (r Δ : Polys F m l) (i) (y : F) :
    (T.rowW W' (r + Δ) i).eval y = (T.rowW W r i).eval y + ((T.interp (W' i)).eval y
      - (T.interp (W i)).eval y
      + (Lagrange.nodal Finset.univ T.ω).eval y * (ofFn (l + 1) (Δ i)).eval y) := by
  simp only [rowW, Pi.add_apply, map_add, eval_add, eval_mul]; ring

/-- Zero knowledge of core and tail B, for all challenges. The simulator commits to the zero
table and lets the masks sum to the batched targets. -/
noncomputable def hvzk (wf : T.Wf g) :
    Hvzk T.iop (fun st W => T.quad.Holds st W) (fun st W x => T.front.proj st x W) l 0
      ((Fintype.card F : ℝ≥0∞) ^ m)⁻¹ ((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ where
  good _ _ := True
  sim st z xs S := (U (Coins F m k l η ρ nb)).map
    (T.viewδ st xs S z (fun j => T.formT st (xs.getD 1 default) (T.chalβ xs j) z) 0)
  rare st := by simp
  same st W xs S h hx _ hS := by
    have hinj : Set.InjOn T.pt S.toFinset := wf.pt_inj.mono fun i hi =>
      Finset.mem_range.2 (hS.2.2 i (List.mem_toFinset.1 hi))
    have hcard : S.toFinset.card ≤ l := (List.toFinset_card_le _).trans hS.2.1
    let Z := Lagrange.nodal Finset.univ T.ω
    let p : Fin m → F[X] := fun i => Lagrange.interpolate S.toFinset T.pt fun x =>
      (T.interp (W i)).eval (T.pt x) / Z.eval (T.pt x)
    have hp : ∀ i, ofFn (l + 1) (toFn (l + 1) (p i)) = p i := fun i =>
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2
        ((natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le _ hinj)).trans (by omega)))
    obtain ⟨Φ, h1, h2⟩ := transfer wf st xs S hS (T.front.proj st (xs.getD 1 default) W) 0
      (fun j => T.formT st (xs.getD 1 default) (T.chalβ xs j)
        (T.front.proj st (xs.getD 1 default) W)) W 0 (fun i => toFn _ (p i))
      (fun r r' j => by
        rw [T.sumΩ_body wf.ω_inj _ _ _ (T.front.proj st (xs.getD 1 default) W)]
        simp only [T.eval_rowW wf.ω_inj, (T.resid_eq_zero _ _ _ _).2 ⟨rfl, h⟩]
        simp [sumΩ, eval_body, bodyAt, T.eval_rowW wf.ω_inj])
      (fun r i x hx => by
        have hZ : Z.eval (T.pt x) ≠ 0 :=
          Lagrange.eval_nodal_not_at_node fun c _ => wf.pt_off x (hS.2.2 x hx) c
        rw [eval_rowW_add W, hp, Lagrange.eval_interpolate_at_node _ hinj (List.mem_toFinset.2 hx),
          mul_div_cancel₀ _ hZ]
        simp [interp])
    rw [view_eq T st W xs hx]
    exact map_U_of_inj Φ h1 fun c => (h2 c).2
  hidden st W xs S i v ℓ _ hx _ hS hi hiS := by
    have hcard : S.toFinset.card ≤ l := (List.toFinset_card_le _).trans hS.2.1
    let Y := Lagrange.nodal S.toFinset T.pt
    have hp : ∀ u : F, ofFn (l + 1) (toFn (l + 1) (C u * Y)) = C u * Y := fun u =>
      ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_iff.2
        ((natDegree_C_mul_le _ _).trans (Lagrange.natDegree_nodal.trans_le hcard)))
    have key := fun u : Fin m → F =>
      transfer wf st xs S hS (T.front.proj st (xs.getD 1 default) W) 0 0 W W
        (fun r => toFn _ (C (u r) * Y)) (fun _ _ _ => by simp only [T.sumΩ_body wf.ω_inj _ _ _ 0, T.eval_rowW wf.ω_inj])
        (fun r i x hx => by
          rw [eval_rowW_add W, hp, eval_mul,
            Lagrange.eval_nodal_at_node (List.mem_toFinset.2 hx)]
          simp)
    choose Φ h1 h2 using key
    have hZ : (Lagrange.nodal Finset.univ T.ω).eval (T.pt i) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun c _ => wf.pt_off i hi c
    have hY : Y.eval (T.pt i) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun x hx e => hiS (by
        have hx := List.mem_toFinset.1 hx
        rwa [wf.pt_inj (Finset.mem_range.2 hi) (Finset.mem_range.2 (hS.2.2 x hx)) e])
    rw [view_eq T st W xs hx]
    rw [show (Fintype.card F : ℝ≥0∞) ^ m = Fintype.card (Fin m → F) by simp]
    refine Pr_le_of_copies Φ h1 (fun u c h => (h2 u c).2.trans h.1) ?_
    intro u u' c c' hc hc' e
    funext r
    have e1 := congrArg (fun v : Leaf F (Row m ρ nb) η => v.1 (.inl (.inl r))) (hc.2.trans hc'.2.symm)
    have e2 := congrArg (fun c : Coins F m k l η ρ nb => (T.rowW W c.r r).eval (T.pt i)) e
    simp only [(h2 _ _).1, eval_rowW_add W, hp, eval_mul, eval_C] at e2
    change (T.rowW W c.r r).eval (T.pt i) = (T.rowW W c'.r r).eval (T.pt i) at e1
    rw [e1, add_right_inj, add_right_inj] at e2
    exact mul_right_cancel₀ hY (mul_left_cancel₀ hZ e2)
  fresh st W i ℓ := by
    let Φ : (Fin η → F) → Coins F m k l η ρ nb → Coins F m k l η ρ nb := fun u c =>
      ⟨c.r, c.B, c.A, c.M + fun j => toFn _ (C (u j))⟩
    refine (Pr_le_of_copies (B := fun _ => True) Φ ?_ (fun _ _ _ => trivial) ?_).trans_eq
      (by simp [Pr, -PMF.toOuterMeasure_apply_fintype, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2])
    · rintro u ⟨r, b, a, M⟩ ⟨r', b', a', M'⟩ h
      simpa [Φ] using h
    · intro u u' c c' hc hc' e
      funext j
      have e1 := congrArg (fun v : Leaf F (Row m ρ nb) η => v.2 j) (hc.trans hc'.symm)
      have e2 := congrArg
        (fun c : Coins F m k l η ρ nb => (ofFn (k + l + 1) (c.M j)).eval (T.pt i)) e
      have hp : ∀ u : F, ofFn (k + l + 1) (toFn (k + l + 1) (C u)) = C u := fun u =>
        ofFn_comp_toFn_eq_id_of_natDegree_lt (by simp)
      simp only [Φ, Pi.add_apply, map_add, hp, eval_add, eval_C] at e2
      change (ofFn _ (c.M j)).eval (T.pt i) = (ofFn _ (c'.M j)).eval (T.pt i) at e1
      rwa [e1, add_right_inj] at e2

end Sylvanite.Nizk.TailB
