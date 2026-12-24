import Target.TestKit
import Target.PinGame
/-! The standard game is neither empty nor trivial. -/
namespace MlDsa.Target.Test
open Skel Skel.Q Skel.Dist Classical Quant
open Cnt (Key Str)
open Problems (Y Mat Sb Sol unifT matLaw flatT polysQ polyQ)
open Sig.Polys (Rq matVec toq ofInts coef)
open FinSum (univ card)
open Modular (Fq)
attribute [local irreducible] FinSum.FinT.elems FinSum.card List.finRange

/-! Sizes. -/
theorem card_large : 2 ^ 257 ≤ card Ball := by rw [Pin.card_ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel

/-- With z = 0 and w1 = 0, e is the centred value of c t. -/
noncomputable def long (t : List Fq) (c : Sig.NP Int) : Sol :=
  ⟨[], fun _ _ => 0, fun _ => 0, fun n => Sig.cmod (coef (toq c * polyQ (t.getD · 0) 0 (n / 256)) (n % 256)) 8380417⟩
theorem zero_poly : (ofInts fun _ => 0 : Rq) = 0 := Sig.NP.ext_coeff fun j hj => by
  unfold ofInts
  rw [Sig.NP.coeff_ofCoeffs _ hj]
  exact (Sig.NP.zero_f _).symm
theorem long_good (M t c) : Good 4190208 M t c (long t c) := by
  have b : ∀ x, (Sig.cmod x 8380417).natAbs ≤ 4190208 := fun x => by unfold Sig.cmod; split <;> omega
  refine ⟨fun _ _ => ⟨Int.le_refl 0, show (0 : Int) < _ by decide⟩, fun _ _ => Nat.zero_le _, fun n _ => by unfold long; dsimp only; generalize coef _ _ = x; exact b x, fun i _ => ?_⟩
  have e : polysQ (long t c).e i = toq c * polyQ (t.getD · 0) 0 i := Sig.NP.ext_coeff fun j hj => by
    unfold polysQ ofInts long
    rw [Sig.NP.coeff_ofCoeffs _ hj]
    dsimp only
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
    generalize toq c * polyQ (t.getD · 0) 0 i = a
    refine ((Sig.ZP.intCast_eq_iff _ _).2 ?_).trans (Sig.ZP.intCast_val _)
    show Sig.cmod (coef a j) 8380417 % 8380417 = coef a j % 8380417
    unfold Sig.cmod
    split <;> omega
  have z : matVec M (polysQ (long t c).z) i = 0 := by
    unfold matVec
    refine Sig.sumTo_eq_zero fun l _ => ?_
    rw [show polysQ (long t c).z l = 0 from zero_poly]
    grind
  rw [e, z, show (ofInts fun j => 523776 * (long t c).w1 i j) = 0 from zero_poly]
  grind

/-- One query, and a long solution. -/
noncomputable def winner (A : Wide) : Prog Pt Ball ((Nat → Int) × Octets) := .ask (point [] fun _ _ => 0) fun c =>
  .ret (fun n => if n < 2048 then (long (right A) c.poly).e n else if n < 3840 then 0 else c.coef (.ofNat 256 n), [])
theorem winner_asks (A) : (winner A).Budget (fun _ => 1) 1 := ⟨Nat.le_refl _, fun _ => trivial⟩
/-- **The game can be won.** -/
theorem won_long : succ 4190208 winner = 1 := by
  rw [succ_eq]
  refine (E_congr _ fun A => ?_).trans (unif_const (fun _ _ _ => 0) 1)
  simp only [wins, winner, Prog.bind, Prog.out, Prog.run, Dist.Pr, E_map, E_bind, E_pure, id]
  rw [E_lazy_none rfl]
  refine (E_congr _ fun c => ?_).trans (unif_const first 1)
  obtain ⟨e, h1, h2⟩ := finish_ok (ζ := 4190208) (by decide) (long_good (left A) (right A) c.poly)
  dsimp only
  refine (lazy_head _ ?_ c _).trans ?_
  · exact Prod.ext e.symm rfl
  exact congrArg ind (decide_eq_true ⟨h1, h2⟩)
/-- **Not without a query.** -/
theorem blind (ζ : Nat) {B} (h : ∀ A, (B A).Budget (fun _ => 1) 0) : succ ζ B ≤ ((card Ball : Nat) : Rat)⁻¹ := by
  have c0 : (0 : Rat) ≤ ((card Ball : Nat) : Rat)⁻¹ := inv_nonneg' Rat.natCast_nonneg
  rw [succ_eq]
  refine E_le_const _ c0 fun A _ => ?_
  simp only [wins, Prog.out, Dist.Pr, E_map, E_bind, E_pure, id, Prog.E_run_bind]
  refine run_quiet (h A) _ _ c0 fun x => ?_
  simp only [Prog.run, E_bind, E_pure]
  rw [E_lazy_none rfl]
  exact at_most_one _ fun a b ha hb => Pin.coef_inj fun j => ((of_decide_eq_true ha).2 j).symm.trans ((of_decide_eq_true hb).2 j)
theorem some_coef (c : Ball) : ∃ j, c.coef j ≠ 0 := by
  obtain ⟨j, -, hj⟩ := List.countP_pos_iff.1 (Nat.lt_of_lt_of_le (by decide) (Nat.le_of_eq c.2.symm))
  refine ⟨j, ?_⟩
  have := of_decide_eq_true hj
  unfold Ball.coef
  revert this
  generalize c.1 j = x
  revert x
  decide
/-- **Not at the bound 0.** -/
theorem bound_zero (B) : succ 0 B = 0 := by
  rw [succ_eq]
  refine (E_congr _ fun A => ?_).trans (E_zero _)
  simp only [wins, Prog.out, Dist.Pr, E_map, E_bind, E_pure, id, Prog.E_run_bind, Prog.run]
  refine (E_congr _ fun r => (E_congr _ fun s => ?_).trans (E_zero _)).trans (E_zero _)
  refine congrArg ind (decide_eq_false fun ⟨h1, h2⟩ => ?_)
  obtain ⟨j, hj⟩ := some_coef s.1
  have := h1 (256 * 15 + j) (by omega)
  rw [h2 j] at this
  omega

/-- A solver of the form with two oracles that always wins at the bound (q - 1) / 2. -/
noncomputable def reader (sb : Sb) (_ : Mat) (t : List Fq) : Prog Bytes Y Sol :=
  .ask (input (long t 0)) fun y => .ret (long t (chal (sb (cut y))))
theorem long_input (t c) : input (long t c) = input (long t 0) := by unfold input long; dsimp only
theorem reader_wins : variant 4190208 reader = 1 := by
  unfold variant
  refine (E_congr _ fun sb => ?_).trans (unif_const (fun _ _ => 0) 1)
  refine Eq.trans (E_congr _ fun M => E_congr _ fun t => ?_) ((split_law fun _ _ => 1).symm.trans (unif_const (fun _ _ _ => 0) 1))
  simp only [pay, reader, Prog.run, E_bind, E_pure]
  rw [E_lazy_none rfl]
  refine (E_congr _ fun y => ?_).trans (unif_const (fun _ => 0) 1)
  dsimp only
  rw [long_input t (chal (sb (cut y))), lazy_head _ rfl]
  exact congrArg ind (decide_eq_true (long_good ..))
variable {J : Type} [FinSum.FinT J] [Nonempty J] {D : Dist (Maps J)} {F : Rat}
/-- **The reduction keeps its chance.** -/
theorem carried (h : Fits D F) : 1 - loss 1 ≤ F * succ 4190208 (reduce D reader) := by
  have a := variant_le (ζ := 4190208) (by decide) h reader 1 fun _ _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩
  rw [reader_wins] at a
  generalize F * _ = x at a ⊢
  grind
/-- **A law that fits has inverse maps, and the factor is at least 1.** -/
theorem fits_one (h : Fits D F) : ∃ m, D.Supp m ∧ Inverse m.1 m.2 := byContradiction fun n => by
  have a := h.law _ test_one
  rw [unif_const (fun _ => first) 1, E_congr_supp (g := fun _ => 0) (fun ι s => if_neg fun e => n ⟨ι, s, e⟩), E_zero] at a
  exact absurd a (by decide +kernel)
theorem fits_factor (h : Fits D F) : 1 ≤ F := by
  obtain ⟨ι, -, e⟩ := fits_one h
  have a : (card Key : Rat) ≤ F * card Key := Rat.le_trans (Rat.natCast_le_natCast.2 (FinSum.card_le_of_inj ι.1 e.one)) h.size
  have p : (0 : Rat) < card Key := by rw [card_key]; decide +kernel
  generalize (card Key : Rat) = n at a p
  exact Rat.not_lt.1 fun l => by
    have := Rat.mul_lt_mul_of_pos_right l p
    grind
end MlDsa.Target.Test
