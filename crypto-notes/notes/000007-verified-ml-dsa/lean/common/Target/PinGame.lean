import Target.PinNums
import Target.ShuffleLevel
import Target.Main
/-! The game with one oracle, written out. -/
namespace MlDsa.Target.Pin
open Skel Skel.Q Skel.Dist Classical Quant
open Params (k l τ)
open Problems (unifT polysQ)
open Sig.Polys (Rq ofInts)
open Modular (Fq)
attribute [local instance] Lean.Grind.Ring.intCast
attribute [local irreducible] FinSum.FinT.elems FinSum.card List.finRange

theorem cast_sum {ι : Type} (u : List ι) (g : ι → Int) : FinSum.lsum u (fun a => ((g a : Int) : Fq)) = (((u.map g).sum : Int) : Fq) := by
  induction u with
  | nil => exact (Lean.Grind.Ring.intCast_zero).symm
  | cons a u ih => rw [FinSum.lsum_cons, ih, List.map_cons, List.sum_cons, Lean.Grind.Ring.intCast_add]
theorem coeff_sum {ι : Type} (u : List ι) (f : ι → Rq) (j : Nat) : (FinSum.lsum u f).coeff j = FinSum.lsum u fun a => (f a).coeff j := by
  induction u with
  | nil => exact Sig.NP.zero_f _
  | cons a u ih => rw [FinSum.lsum_cons, FinSum.lsum_cons, ← ih]; rfl
theorem coeff_mul (a : Fin 256 → Fq) (y : Nat → Int) (m : Nat) (j : Fin 256) :
    ((Sig.NP.ofCoeffs fun n => a (.ofNat 256 n) : Rq) * polysQ y m).coeff j = ((((List.finRange 256).map fun n : Fin 256 =>
      (a n).val * if n ≤ j then y (256 * m + (j - n)) else - y (256 * m + (256 + j - n))).sum : Int) : Fq) := by
  rw [← cast_sum, Sig.NP.coeff, Sig.NP.mul_f, ← sum_fin]
  refine FinSum.lsum_congr fun n _ => ?_
  have hn := n.isLt
  have hj := j.isLt
  rw [Lean.Grind.Ring.intCast_mul, Sig.ZP.intCast_val]
  refine congr (congrArg _ ?_) ?_
  · exact (Sig.NP.coeff_ofCoeffs _ hn).trans (congrArg a (Fin.ext (Nat.mod_eq_of_lt hn)))
  · simp only [polysQ, ofInts, Sig.NP.ofCoeffs, Fin.le_def]
    by_cases h : n.val ≤ j.val
    · rw [if_pos h, if_pos (by omega), show (((j.val : Int) - n.val) % 256).toNat = j.val - n.val by omega]
    · rw [if_neg h, if_neg (by omega), show (((j.val : Int) - n.val) % 256).toNat = 256 + j.val - n.val by omega,
        Lean.Grind.Ring.intCast_neg]
theorem image_is (A : Fin k → Fin (l + 1) → Fin 256 → Fq) (y : Nat → Int) (i : Fin k) (j : Fin 256) :
    ((image A y i j).val : Int) = (y (256 * i + j) + ((List.finRange (l + 1)).map fun m => ((List.finRange 256).map fun n =>
      (A i m n).val * if n ≤ j then y (256 * (k + m) + (j - n)) else - y (256 * (k + m) + (256 + j - n))).sum).sum) % 8380417 := by
  refine Eq.trans (congrArg (fun x : Fq => (x.val : Int)) ?_) (Sig.ZP.val_intCast (p := Modular.q) _)
  rw [Lean.Grind.Ring.intCast_add, ← cast_sum]
  have a : (polysQ y i).coeff j = ((y (256 * i + j) : Int) : Fq) := by
    unfold polysQ ofInts
    rw [Sig.NP.coeff_ofCoeffs _ j.isLt]
  have e : ∀ a b : Rq, (a + b).coeff j = a.coeff j + b.coeff j := fun _ _ => rfl
  unfold image
  rw [e, a, coeff_sum]
  exact congrArg _ (FinSum.lsum_congr fun m _ => coeff_mul (A i m) y _ j)

theorem card_ball : FinSum.card Ball = Nat.choose 256 τ * 2 ^ τ := by
  rw [← count_eq]; exact card_total Ball
theorem coef_inj {a b : Ball} (h : ∀ j, a.coef j = b.coef j) : a = b := Subtype.ext (funext fun j => by
  have := h j
  unfold Ball.coef at this
  revert this
  generalize a.1 j = x
  generalize b.1 j = y
  revert x y
  decide)
theorem coef_count (c : Ball) : (List.finRange 256).countP (c.coef · ≠ 0) = τ :=
  (List.countP_congr fun j _ => by unfold Ball.coef; generalize c.1 j = x; revert x; decide).trans c.2

theorem one_query (ζ : Nat) (p : Wide → Pt) (f : Wide → Ball → (Nat → Int) × Octets) :
    succ ζ (fun A => .ask (p A) fun c => .ret (f A c)) = (unifT Wide).E fun A => (unifT Ball).E fun c => (unifT Ball).Pr fun c' =>
      let (y, M) := f A c
      (∀ n < 256 * (k + l + 1), (y n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * (k + l) + j) = (if (image A y, M) = p A then c else c').coef j := by
  rw [succ_eq]
  refine E_congr _ fun A => ?_
  simp only [wins, Prog.bind, Prog.out, Prog.run, Dist.Pr, E_map, E_bind, E_pure, id]
  rw [E_lazy_none rfl]
  refine E_congr _ fun c => ?_
  dsimp only
  by_cases h : (image A (f A c).1, (f A c).2) = p A
  · rw [E_lazy_some (y := c) (by rw [look, if_pos h.symm])]
    simp only [if_pos h]
    rw [E_const, show (unifT Ball).mass = 1 from mass_one, Rat.one_mul]
    rfl
  · rw [E_lazy_none (by rw [look, if_neg (Ne.symm h)]; rfl)]
    simp only [if_neg h]
    rfl
/-- Classical solvers embed. -/
theorem embed (ζ : Nat) (R : Reg Pt Ball) (B) : succ ζ (Solver.den ⟨R, fun A => .ofProg (B A)⟩) = succ ζ B := by
  have key : ∀ A (f : (Nat → Int) × Octets → Prog Pt Ball Bool),
      (((Solver.den ⟨R, fun A => .ofProg (B A)⟩ A).bind f).run (lazy (FinSum.univ Ball)) []).E (fun r => ind r.1) =
        (((B A).bind f).run (lazy (FinSum.univ Ball)) []).E fun r => ind r.1 := fun A f => by
    obtain ⟨z, -, a, b⟩ := ((run_large (fullOf Ball) first ((Solver.den ⟨R, fun A => .ofProg (B A)⟩ A).bind f)).and
      (run_large (fullOf Ball) first ((B A).bind f))).some
    rw [a ind, b ind]
    refine E_congr _ fun γ => ?_
    rw [Br.pv_bind', Br.pv_bind']
    exact (pv_den ..).trans ((ev_ofProg ..).trans (by rw [Reg.nrm_v0, Rat.one_mul]))
  rw [succ_eq, succ_eq]
  refine E_congr _ fun A => ?_
  unfold wins Prog.out Dist.Pr
  simp only [E_map, E_bind, E_pure, id]
  exact key A _
end MlDsa.Target.Pin
