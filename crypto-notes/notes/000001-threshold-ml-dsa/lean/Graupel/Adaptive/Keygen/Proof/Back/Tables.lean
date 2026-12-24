import Graupel.Adaptive.Keygen.Proof.Back.Affine
import Graupel.Proof.IdealKeygen.RowLaws
import Graupel.Proof.Top.NumCap
/-! # The way back: the uniform table gets true rows on dummy secrets, at the price of the two problems at width 3.2 -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Function Common Graupel.Proof
open Common (Nothing)
open Graupel.Keygen.Whole (Halves)
open Graupel.IdealKeygen (narrowSk narrowOk half samples_eq half_add body_split)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable (rel : Bool) (S : After.Caller After.ideal)

/-! ## A solver asks once -/
section
variable {Q σ α : Type} {R : Q → Type}
theorem closed_calls (P : Prog Empty Nothing α) (n) : Law.Calls (fun _ => true) (P.via (·.elim) : Prog Q R α) n := by
  induction P with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact x.elim
theorem closed_serve (P : Prog Empty Nothing Bool) (h : (x : Q) → σ → Prog Empty Nothing (R x × σ)) (s ν T) :
    lazy ν ((P.via (·.elim) : Prog Q R Bool).serve h s >>= fun r => pure r.1) T = Common.fixed (fun _ => ()) P := by
  induction P with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact x.elim
end
theorem solving_asks {β : Type} (rows) : Asks (solving rel S (β := β) rows) 1 := ⟨le_rfl, fun _ _ _ => closed_calls ..⟩
theorem solved {β γ : Type} [Nonempty β] (secret : PMF γ) (answer : γ → PMF β) (rows) :
    (oracleGame (R := fun _ : Unit => β) 1 secret fun x _ => answer x).chance (fun _ => solving rel S rows) =
      (mean secret fun x => mean (answer x) fun y => mean (rows y) fun w => judged rel w.1 w.2.1 w.2.2 S).toReal := by
  rw [capped_chance _ _ (solving_asks rel S rows), Sign.asked, Hop.chance_on]
  exact congrArg _ ((bind_at ..).trans (congrArg _ (funext fun x => (bind_at ..).trans (congrArg _ (funext fun y => (bind_at ..).trans
    (congrArg _ (funext fun w => (congrArg (· true) (closed_serve ..)).trans (judged_eq ..).symm)))))))

/-! ## Orders of draws -/
section
variable {a b c d e f : Type} (A : PMF a) (B : PMF b) (C : PMF c) (D : PMF d) (E : PMF e) (F : PMF f)
theorem last_first (φ : a → b → c → d → ℝ≥0∞) : (mean A fun x => mean B fun y => mean C fun z => mean D fun u => φ x y z u) =
    mean D fun u => mean A fun x => mean B fun y => mean C fun z => φ x y z u := by
  simp only [mean_comm C D, mean_comm B D, mean_comm A D]
theorem second_last (Y : a → PMF f) (φ : a → f → b → c → d → e → ℝ≥0∞) :
    (mean A fun x => mean (Y x) fun w => mean B fun y => mean C fun z => mean D fun u => mean E fun v => φ x w y z u v) =
      mean B fun y => mean E fun v => mean A fun x => mean C fun z => mean D fun u => mean (Y x) fun w => φ x w y z u v := by
  simp only [mean_comm (Y _)]
  simp only [mean_comm A B, mean_comm D E, mean_comm C E, mean_comm A E]
end

/-! ## The laws of the halves c0 -/
abbrev RowLaw := IdealKeygen.Choice → Gamma → PMF Halves
def spread (law : Pair → rowsSk.R → rowsOk.R → RowLaw) : ℝ≥0∞ :=
  mean keyed fun s => mean (unif rowsSk.R) fun a => mean (unif rowsOk.R) fun a' => judged rel s (a, a') (law s a a') S
theorem spread_top (law) : spread rel S law ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
  (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => judged_le_one ..)
/-- Real or uniform rows under sk, and uniform rows under ok. -/
def upper (real : Bool) (s : Pair) (a : rowsSk.R) (_ : rowsOk.R) : RowLaw := fun c Γ => (partsOf sparseTernary).bind fun sk =>
  (half IdealKeygen.circularRows real a sk (payloadSk (sk, 0) 0 0)).bind fun u => (unif rowsOk.R).bind fun b' =>
    c.seeds.map fun v => (u + payloadSk (0, v) s Γ, b')
/-- Real rows under sk, and real or uniform rows under ok. -/
def mixed (real : Bool) (s : Pair) (a : rowsSk.R) (a' : rowsOk.R) : RowLaw := fun c Γ => (partsOf sparseTernary).bind fun sk =>
  (coefficientsOf ternary).bind fun ok => (each 5 fun _ => lockSecret).bind fun g => c.values.bind fun w =>
    (narrowSk.body a (sk, w) (payloadSk (sk, w) s Γ)).bind fun b => (half narrowOk real a' ok (payloadOk (sk, w) s.1 g ok)).map (b, ·)
theorem upper_false (s a a') : upper false s a a' = fun _ _ => unif Halves := by
  refine funext₂ fun c Γ => ext_mean fun g => ?_
  simp only [upper, half, Bool.false_eq_true, if_false, mean_bind, mean_map, mean_const, mean_unif_prod (α := rowsSk.R)]
  refine (congrArg _ (funext fun u => mean_comm ..)).trans ((mean_comm ..).trans ((congrArg _ (funext fun v => ?_)).trans (mean_const ..)))
  exact mean_unif_congr (Equiv.addRight _) fun u => mean (unif rowsOk.R) fun b' => g (u, b')
theorem mixed_upper : mixed false = upper true := by
  funext s a a' c Γ
  simp only [mixed, upper, half, Bool.false_eq_true, if_false, if_true, PMF.bind_const]
  refine congrArg _ (funext fun sk => ext_mean fun g => ?_)
  have e (v) := congrArg (mean · fun b => mean (unif rowsOk.R) fun b' => g (b, b')) (body_split a sk v s Γ)
  simp only [IdealKeygen.Choice.values, mean_bind, mean_map] at e ⊢
  exact (congrArg _ (funext e)).trans ((mean_comm ..).trans (congrArg _ (funext fun u => mean_comm ..)))

/-! ## The two solvers are exact -/
theorem circular_eq (b : Bool) : (IdealKeygen.circular b).chance (fun _ => toCircular rel S) = (spread rel S (upper b)).toReal := by
  refine (solved rel S _ (fun sk => IdealKeygen.circularRows.samples b sk (payloadSk (sk, 0) 0 0)) _).trans (congrArg _ ?_)
  simp only [samples_eq, mean_bind, mean_bind', mean_map, mean_pure', mean_unif_prod (α := rowsOk.R)]
  simp only [mean_comm _ keyed]
  refine congrArg _ (funext fun s => (mean_comm ..).trans (congrArg _ (funext fun a => ?_)))
  refine (congrArg _ (funext fun sk => mean_comm ..)).trans ((mean_comm ..).trans (congrArg _ (funext fun a' => ?_)))
  simp only [judged_mean]
  rfl
theorem opening_eq (b : Bool) : (IdealKeygen.openingLwe b).chance (fun _ => toOpening rel S) = (spread rel S (mixed b)).toReal := by
  refine (solved rel S _ (fun ok => IdealKeygen.openingRows.samples b ok 0) _).trans (congrArg _ ?_)
  let L (s : Pair) (sk g a) (u : rowsOk.R) : RowLaw := fun c Γ => c.values.bind fun w =>
    (narrowSk.body a (sk, w) (payloadSk (sk, w) s Γ)).bind fun b => .pure (b, u + (payloadOkKey (sk, w) s.1 + payloadOkLock g))
  have e (s a ok sk g) := congrArg (mean · fun y => judged rel s (a, y.1) (L s sk g a y.2) S)
    ((IdealKeygen.arrange_samples b ok (payloadOkMoved g)).trans (samples_eq ..))
  simp only [mean_bind, mean_bind', mean_map, mean_pure'] at e ⊢
  refine (second_last ..).trans (congrArg _ (funext fun s => congrArg _ (funext fun a => ?_)))
  refine (congrArg _ (funext fun ok => congrArg _ (funext fun sk => congrArg _ (funext fun g => e s a ok sk g)))).trans ?_
  refine (last_first ..).trans (congrArg _ (funext fun a' => ?_))
  simp only [judged_mean]
  refine congrArg (judged rel s (a, a') · S) (funext₂ fun c Γ => (PMF.bind_comm ..).trans ?_)
  refine congrArg _ (funext fun sk => congrArg _ (funext fun ok => congrArg _ (funext fun g => ?_)))
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun w => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))))
  rw [payloadOk, add_comm _ (_ * _), ← half_add, PMF.map_comp]
  rfl
theorem true_eq : (mean dummies fun κ => mean (unif Halves) fun a => judged rel κ.s a (trueRows κ a) S) = spread rel S (mixed true) := by
  simp only [dummies, mean_bind', mean_pure', mean_unif_prod (α := rowsSk.R)]
  refine (last_first ..).trans (congrArg _ (funext fun s => (last_first ..).trans (congrArg _ (funext fun a =>
    (last_first ..).trans (congrArg _ (funext fun a' => ?_))))))
  simp only [judged_mean]
  rfl
theorem tables : Tables := fun rel S => by
  have u : (mean keyed fun s => mean (unif Halves) fun a => judged rel s a (fun _ _ => unif _) S) = spread rel S (upper false) := by
    simp only [spread, upper_false, mean_unif_prod (α := rowsSk.R)]
  rw [u, true_eq, advantage, advantage, circular_eq, circular_eq, opening_eq, opening_eq, mixed_upper,
    ← ENNReal.ofReal_toReal (spread_top rel S (upper false)), ← ENNReal.ofReal_toReal (spread_top rel S (mixed true)),
    ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg]
  simp only [ENNReal.ofReal_toReal (spread_top rel S _)]
  refine (ENNReal.ofReal_toReal (spread_top rel S _)).ge.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [neg_abs_le ((spread rel S (upper true)).toReal - (spread rel S (upper false)).toReal),
    neg_abs_le ((spread rel S (mixed true)).toReal - (spread rel S (upper true)).toReal)]
end Graupel.Adaptive.Keygen.Back
