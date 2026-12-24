import LowerBounds.Copies.Statement.Packing
import Obstacles.Lemmas.Proof.Counting
/-! # Proofs: silence limits packing

Put the further values to zero. The engine gives one value on `p` and on `-p`, so its linear part cancels. If at most `2 d`
parties are live, let `u` and `v` vanish on two parts of them. Then `v + u` and `v - u` have equal squares at live points and
different squares at each slot. From `2 d + 1` points, interpolation reads the square. -/
noncomputable section
namespace LowerBounds.Copies
open Finset Polynomial Obstacles.Lemmas
variable {F : Type} [Field F]

/-- The product of `X - x` over the points of `A`. -/
def vanishing (A : Finset F) : F[X] := ∏ x ∈ A, (X - C x)

theorem vanishing_natDegree_le (A : Finset F) : (vanishing A).natDegree ≤ #A :=
  (natDegree_prod_le _ _).trans (by simp)

theorem vanishing_eval_eq_zero {A : Finset F} {y : F} : (vanishing A).eval y = 0 ↔ y ∈ A := by
  simp [vanishing, eval_prod, prod_eq_zero_iff, sub_eq_zero]

variable {live slots : Finset F} {r d : ℕ}

/-- The products of two values of one party, when only the packed polynomial is not zero. -/
def squaresOnly (r : ℕ) (w : live → F) : Fin (r + 1) → Fin (r + 1) → live → F :=
  fun j l => if j = 0 ∧ l = 0 then w else 0

theorem products_eq (v : live → F) : (fun j l => (Fin.cons v (0 : Fin r → live → F) : Fin (r + 1) → live → F) j *
    (Fin.cons v (0 : Fin r → live → F) : Fin (r + 1) → live → F) l) = squaresOnly r (v ^ 2) := by
  funext j l
  induction j using Fin.cases <;> induction l using Fin.cases <;> simp [squaresOnly, sq]

/-- The square at a slot is read from the squares at the live points alone. -/
theorem Engine.reads_squares (E : Engine F live slots r) (h2 : (2 : F) ≠ 0) (hr : E.Reads d) (p : F[X])
    (hp : p.natDegree ≤ d) (y : slots) : E.prod (squaresOnly r (valuesAt live p ^ 2)) y = p.eval (y : F) ^ 2 := by
  have e1 := congrFun (hr p hp 0 E.zero_mem) y
  have e2 := congrFun (hr (-p) (by rwa [natDegree_neg]) 0 E.zero_mem) y
  have hneg : valuesAt live (-p) = -valuesAt live p := by funext x; simp [valuesAt]
  have hcons : (Fin.cons (-valuesAt live p) (0 : Fin r → live → F) : Fin (r + 1) → live → F) =
      -(Fin.cons (valuesAt live p) (0 : Fin r → live → F) : Fin (r + 1) → live → F) := by
    funext j; induction j using Fin.cases <;> simp
  simp only [products_eq, E.shift_zero, add_zero] at e1 e2
  rw [hneg, neg_sq, hcons, map_neg] at e2
  have v1 : (valuesAt slots p ^ 2) y = p.eval (y : F) ^ 2 := rfl
  have v2 : (valuesAt slots (-p) ^ 2) y = p.eval (y : F) ^ 2 := by simp [valuesAt]
  rw [Pi.add_apply, v1] at e1
  rw [Pi.add_apply, Pi.neg_apply, v2] at e2
  exact mul_left_cancel₀ h2 (by linear_combination e1 + e2)

theorem Engine.points_le (E : Engine F live slots r) (h2 : (2 : F) ≠ 0) (hd : Disjoint live slots) (hne : slots.Nonempty)
    (hr : E.Reads d) : 2 * d + 1 ≤ #live := by
  classical
  by_contra hlt
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := live) (n := min d #live) (min_le_right _ _)
  have hBA := card_sdiff_add_card_eq_card hA
  have hu : (vanishing A).natDegree ≤ d := (vanishing_natDegree_le A).trans (by omega)
  have hv : (vanishing (live \ A)).natDegree ≤ d := (vanishing_natDegree_le _).trans (by omega)
  have hlive : valuesAt live (vanishing (live \ A) + vanishing A) ^ 2 =
      valuesAt live (vanishing (live \ A) - vanishing A) ^ 2 := by
    funext x
    simp only [Pi.pow_apply, valuesAt, eval_add, eval_sub]
    by_cases hx : (x : F) ∈ A
    · rw [vanishing_eval_eq_zero.2 hx]; ring
    · rw [vanishing_eval_eq_zero.2 (mem_sdiff.2 ⟨x.2, hx⟩)]; ring
  obtain ⟨y, hy⟩ := hne
  have e1 := E.reads_squares h2 hr _ ((natDegree_add_le _ _).trans (max_le hv hu)) ⟨y, hy⟩
  rw [hlive, E.reads_squares h2 hr _ ((natDegree_sub_le _ _).trans (max_le hv hu)) ⟨y, hy⟩] at e1
  have key : (2 : F) * 2 * ((vanishing A).eval y * (vanishing (live \ A)).eval y) = 0 := by
    simp only [eval_add, eval_sub] at e1; linear_combination -e1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (mul_ne_zero h2 h2)) with h | h
  · exact disjoint_left.1 hd (hA (vanishing_eval_eq_zero.1 h)) hy
  · exact disjoint_left.1 hd (mem_sdiff.1 (vanishing_eval_eq_zero.1 h)).1 hy

/-- An engine with no further values that applies the linear map `read` to the squares of the live points. -/
def Engine.ofSquares (read : (live → F) →ₗ[F] (slots → F)) : Engine F live slots 0 where
  lin := 0
  prod := read ∘ₗ (LinearMap.proj 0 ∘ₗ LinearMap.proj 0)
  others := {0}
  shift := 0
  zero_mem := rfl
  shift_zero := rfl

theorem Engine.ofSquares_reads (read : (live → F) →ₗ[F] (slots → F))
    (h : ∀ p : F[X], p.natDegree ≤ d → read (valuesAt live p ^ 2) = valuesAt slots p ^ 2) :
    (Engine.ofSquares read).Reads d := fun p hp x _ => by
  simpa [Engine.ofSquares, sq] using h p hp

open Classical in
/-- Interpolation through the live points, read at the slots. -/
def interpolation (live slots : Finset F) : (live → F) →ₗ[F] (slots → F) :=
  LinearMap.pi fun a => Polynomial.leval (a : F) ∘ₗ Lagrange.interpolate univ Subtype.val

theorem interpolation_values (p : F[X]) (hp : p.natDegree < #live) :
    interpolation live slots (valuesAt live p) = valuesAt slots p := by
  classical
  funext a
  have := Lagrange.eq_interpolate (s := (univ : Finset live)) (v := Subtype.val) (f := p) Subtype.val_injective.injOn
    (degree_le_natDegree.trans_lt (by simpa using hp))
  simp only [interpolation, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, valuesAt]
  exact congrArg (eval (a : F)) (by convert this.symm; rfl)

theorem exists_engine (h : 2 * d + 1 ≤ #live) : (Engine.ofSquares (interpolation live slots)).Reads d :=
  Engine.ofSquares_reads _ fun p hp => by
    have e : ∀ S : Finset F, valuesAt S p ^ 2 = valuesAt S (p ^ 2) := fun S => by funext x; simp [valuesAt]
    rw [e, e]
    exact interpolation_values _ (natDegree_pow_le.trans_lt (by omega))

theorem squareNeedsPoints : SquareNeedsPoints := fun _ _ _ _ _ h2 hd hne =>
  ⟨fun ⟨_, E, hr⟩ => E.points_le h2 hd hne hr, fun h => ⟨0, _, exists_engine h⟩⟩

theorem productNeedsPoints : ProductNeedsPoints := by
  classical
  intro F _ live slots d r E hd ⟨y, hy⟩ hr
  by_contra hlt
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := live) (n := min d #live) (min_le_right _ _)
  have hBA := card_sdiff_add_card_eq_card hA
  have hu : (vanishing A).natDegree ≤ d := (vanishing_natDegree_le A).trans (by omega)
  have hv : (vanishing (live \ A)).natDegree ≤ d := (vanishing_natDegree_le _).trans (by omega)
  have huv : valuesAt live (vanishing A) * valuesAt live (vanishing (live \ A)) = 0 := by
    funext x
    exact mul_eq_zero.2 ((em ((x : F) ∈ A)).imp vanishing_eval_eq_zero.2 fun hx =>
      vanishing_eval_eq_zero.2 (mem_sdiff.2 ⟨x.2, hx⟩))
  have z : ∀ S : Finset F, valuesAt S 0 = 0 := fun S => by funext x; simp [valuesAt]
  have e1 := hr _ 0 hu (by simp) 0 E.zero_mem
  have e2 := hr 0 _ (by simp) hv 0 E.zero_mem
  have e3 := hr _ _ hu hv 0 E.zero_mem
  simp only [z, E.shift_zero, add_zero, mul_zero, zero_mul] at e1 e2 e3
  set a := valuesAt live (vanishing A)
  set b := valuesAt live (vanishing (live \ A))
  let H : (live → F) → (live → F) → Fin (r + 2) → live → F := fun a b => Fin.cons a (Function.update 0 0 b)
  have H0 : ∀ a b, H a b 0 = a := fun _ _ => rfl
  have H1 : ∀ a b, H a b (Fin.succ 0) = b := fun _ _ => by simp only [H, Fin.cons_succ, Function.update_self]
  have H2 : ∀ a b (i : Fin r), H a b i.succ.succ = 0 := fun _ _ i => by
    simp only [H, Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero i), Pi.zero_apply]
  have hl : H a b = H a 0 + H 0 b := by
    funext j; induction j using Fin.cases with
    | zero => simp only [Pi.add_apply, H0, add_zero]
    | succ j => induction j using Fin.cases <;> simp only [Pi.add_apply, H1, H2, add_zero, zero_add]
  have hp : (fun j l => H a b j * H a b l) = (fun j l => H a 0 j * H a 0 l) + fun j l => H 0 b j * H 0 b l := by
    funext j l
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;> rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
    · simp only [Pi.add_apply, H0, mul_zero, add_zero]
    · induction l using Fin.cases <;> simp only [Pi.add_apply, H0, H1, H2, huv, mul_zero, zero_mul, add_zero]
    · induction j using Fin.cases <;>
        simp only [Pi.add_apply, H0, H1, H2, mul_comm b a, huv, mul_zero, zero_mul, add_zero]
    · induction j using Fin.cases <;> induction l using Fin.cases <;>
        simp only [Pi.add_apply, H1, H2, mul_zero, zero_mul, add_zero, zero_add]
  have e : valuesAt slots (vanishing A) * valuesAt slots (vanishing (live \ A)) = 0 := by
    rw [← e3]
    show E.lin (H a b) + E.prod (fun j l => H a b j * H a b l) = 0
    rw [hp, hl, map_add, map_add, add_add_add_comm]
    exact (congrArg₂ (· + ·) e1 e2).trans (add_zero 0)
  rcases mul_eq_zero.1 (congrFun e ⟨y, hy⟩) with h | h
  · exact disjoint_left.1 hd (hA (vanishing_eval_eq_zero.1 h)) hy
  · exact disjoint_left.1 hd (mem_sdiff.1 (vanishing_eval_eq_zero.1 h)).1 hy

theorem serves_iff {f : ℕ} (h2 : (2 : F) ≠ 0) (hd : Disjoint live slots) (hne : slots.Nonempty) (hf : f ≤ #live) :
    Serves live slots f ↔ 2 * #slots + 2 * f ≤ #live + 1 := by
  have hk := card_pos.2 hne
  obtain ⟨a, ha⟩ := id hne
  refine ⟨fun ⟨d, _, E, hp, hr⟩ => ?_, fun h => ⟨f + #slots - 1, 0, _, fun C hC hc => ?_, exists_engine (by omega)⟩⟩
  · obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hf
    have h0 := (private_iff C slots d a (hd.mono_left hC) ha).1 (hp C hC hc)
    have h1 := E.points_le h2 hd hne hr
    omega
  · exact (private_iff C slots _ a (hd.mono_left hC) ha).2 (by omega)

theorem silenceLimitsPacking : SilenceLimitsPacking := by
  intro F _ live slots N s f h2 hd hne hN hf
  have hk := card_pos.2 hne
  rw [serves_iff h2 hd hne hf]
  exact ⟨by omega, fun _ _ _ => by omega⟩

theorem belowThreeF : BelowThreeF := by
  intro F _ live slots N f g h2 hd hne hN h3 hg hs
  have hk := card_pos.2 hne
  rw [serves_iff h2 hd hne hg] at hs
  omega
end LowerBounds.Copies
