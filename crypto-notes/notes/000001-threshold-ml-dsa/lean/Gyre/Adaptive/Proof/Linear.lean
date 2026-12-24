import Gyre.Adaptive.Proof.Solve
/-! # The system at a fall is linear, and the program on shares is the program on polynomials -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite}

theorem plus_line (ω : Coins p) (U U' : Fin p.procs → Rows p Fq) (y : Fq) :
    plus ω (U + y • (U' - U)) (Pi.single 0 1) = plus (plus ω U (Pi.single 0 1)) (U' - U) (y • Pi.single 0 1) := by
  funext n r; simp only [plus, Pi.add_apply, Pi.smul_apply, add_smul, smul_smul, smul_eq_mul, add_assoc, mul_comm]
theorem SameAt.tape {M : Members p} {D h U U'} (a : SameAt M D h U U') : tapeOf U M D h = tapeOf U' M D h := by
  funext y; simp only [tapeOf, Engine.tape]
  refine sum_congr rfl fun i hi => ?_
  cases e : (h i).bind (·.points)
  · rw [a i hi e]
  · rfl
theorem linear (G : Γ.Good) : Linear Γ := by
  refine fun p H E ω sid => ⟨fun V U U' => ?_, fun V U U' a j hk => ?_, fun D hd V U U' hk h h' => ?_, fun U U' a c => ?_,
    fun M D hd V rho t w B U U' e h => funext fun c => ?_⟩
  · simpa [values, held] using polys_length G _ _ sid V
  · have line (y : Fq) : (values Γ H E (plus ω (U + y • (U' - U)) (Pi.single 0 1)) sid V).getD j 0 =
        (values Γ H E (plus ω U (Pi.single 0 1)) sid V).getD j 0 + y * slope Γ H E (U' - U) sid V j := by
      rw [plus_line, values_getD, values_getD, polys_plus G _ _ _ hk, Poly.eval_zero_poly]; simp
    have l1 := line 1
    rw [one_smul, add_sub_cancel] at l1
    dsimp only
    rw [line, l1]; ring
  · have k : taskSlope Γ H E U sid.1 = taskSlope Γ H E U' sid.1 := funext fun c => by
      have := congrFun h' c
      dsimp only at this
      rw [taskKey_plus G, taskKey_plus G, one_poly, eval_one, one_mul, one_mul] at this
      exact add_left_cancel this
    refine values_ext G fun j => ?_
    rw [values_getD, values_getD, polys_plus G _ _ _ hk, polys_plus G _ _ _ hk]
    simp only [slope, h.tape, k]
  · have line (y : Fq) : (sid.1.keyPoly Γ H E (plus ω (U + y • (U' - U)) (Pi.single 0 1)) c).eval 0 =
        (sid.1.keyPoly Γ H E (plus ω U (Pi.single 0 1)) c).eval 0 + y * taskSlope Γ H E (U' - U) sid.1 c := by
      rw [plus_line, taskKey_plus G, Poly.eval_zero_poly]; simp
    have l1 := line 1
    rw [one_smul, add_sub_cancel] at l1
    dsimp only
    rw [line, l1]; ring
  · dsimp only
    rw [taskKey_plus G, taskKey_plus G, e]
    simp only [taskSlope, keySlope, h.tape]
theorem readAt_eq (y : Fq) (c : Plan Fq[X]) : readAt y c = c.map (eval y) := by
  induction c <;> simp only [readAt, Plan.map, *]
  rfl
theorem onShares (G : Γ.Good) : OnShares Γ := fun p H E n s1 τ task V y => by
  have h : program Γ H E n (fun i => (s1 i).eval y) (fun x => (τ x).eval y) task =
      programIn Γ H E n (fun i => (s1 i).eval y) (fun x => (τ x).eval y) task := by cases task <;> rfl
  intro c
  rw [h, programIn_eval G, Plan.run_map, readAt_eq]
end Gyre.Adaptive
