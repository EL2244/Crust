import Graupel.Keygen.Whole.Proof.Plan
/-! # Two leads with the same vectors pad the same shares on views with the drawn streams -/
noncomputable section
namespace Graupel.Keygen.Whole.Mirror
open Classical Finset Function Common
open Checks (Upload Layout Bits Weights groupWeight)
open Moulin (Fp)
attribute [local irreducible] rowsUnderSk rowsUnderOk places group

/-- The view of round ι has the drawn answers on the coins that are open. -/
structure Sound (P : Public) (ι : ℕ) (v : View) : Prop where
  table : 24 ≤ ι → v.table.A = P.A ∧ v.table.halvesSk = P.halves.1 ∧ v.table.halvesOk = P.halves.2
  bits : 26 ≤ ι → v.bits = P.bits
  weights : 28 ≤ ι → v.weights = P.weights

/-! ## What the maps read of a table -/
section
variable {T T' : Table} (h : T.A = T'.A ∧ T.halvesSk = T'.halvesSk ∧ T.halvesOk = T'.halvesOk)
include h
theorem phi_congr (x γ w) : phi x T γ w = phi x T' γ w := by unfold phi; rw [h.2.1, h.2.2]
theorem rows_congr (f : Draw) : f.rows T = f.rows T' := by unfold Draw.rows; rw [phi_congr h, h.1]
theorem lin_congr : (upload T).lin = (upload T').lin := by simp only [upload, phi_congr h]
theorem matrix_congr : (upload T).A = (upload T').A := by simp only [upload, h.1]
omit h in
theorem group_congr {L : Layout} {U U' : Upload L} (e : U.lin = U'.lin) : groupWeight U = groupWeight U' := by
  funext bits l c i; cases i <;> simp only [groupWeight, e]
theorem weight_congr (bits w) (t : Target) : t.weight T bits w = t.weight T' bits w := by
  funext c; unfold Target.weight; rw [group_congr (lin_congr h), matrix_congr h]
theorem factor_congr (bits w) (f : Form) : f.factor T bits w = f.factor T' bits w := by
  funext c; unfold Form.factor; simp only [weight_congr h]
end
theorem factor_second (T T' bits w w' r) : (Form.second r).factor T bits w = (Form.second r).factor T' bits w' := by
  funext c; rcases c with _ | _ | x; exacts [rfl, rfl, by cases x <;> rfl]
theorem factor_third (T T' bits w w' r) : (Form.third r).factor T bits w = (Form.third r).factor T' bits w' := by
  funext c; rcases c with p | _ | x; exacts [by cases p <;> rfl, rfl, by cases x <;> rfl]

/-! ## Forms and check values -/
theorem sum_same {κ : Type} [Fintype κ] (a : κ → Fp) {z z' : κ → Fp} (y : κ → Fp) (h : ∑ c, a c * z c = ∑ c, a c * z' c) :
    ∑ c, a c * (z + y) c = ∑ c, a c * (z' + y) c := by simp only [Pi.add_apply, mul_add, sum_add_distrib, h]
theorem on_same (v : View) (f : Form) {z z' : Cell → Fp} (y : Cell → Fp) (one : Fp)
    (h : ∑ c, (f.factor v.table v.bits v.weights c : Fp) * z c = ∑ c, (f.factor v.table v.bits v.weights c : Fp) * z' c) :
    v.form f (z + y) one = v.form f (z' + y) one :=
  congrArg₂ (· - ·) (sum_same _ y h) rfl
theorem check_same {κ φ : Type} [Fintype κ] [Fintype φ] (a : φ → κ → Fp) (y : φ → Moulin.F) (t K : Moulin.F) {z z' : κ → Fp}
    (X : Moulin.RowShare κ) (h : ∀ f, ∑ c, a f c * z c = ∑ c, a f c * z' c) :
    Moulin.Claim.check ⟨fun c => ∑ f, a f c • y f, t⟩ ((K, fun c => z c • K) + X) =
      Moulin.Claim.check ⟨fun c => ∑ f, a f c • y f, t⟩ ((K, fun c => z' c • K) + X) := by
  have e (z : κ → Fp) : ∑ c, (∑ f, a f c • y f) * z c • K = ∑ f, (∑ c, a f c * z c) • (y f * K) := by
    simp only [sum_mul, sum_smul, smul_mul_smul_comm]; exact sum_comm
  simp only [Moulin.Claim.check, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib, e, h]

theorem share_congr (v : View) {h h' : Held} {own own' : Cell → ℤ} (one : Fp) (ι : ℕ) (rest : h.2.2 = h'.2.2)
    (opened : ∀ c, h.1 c - own c = h'.1 c - own' c)
    (second : ι = 26 → ∀ r, v.form (.second r) (h.1 + one • v.shift) one = v.form (.second r) (h'.1 + one • v.shift) one)
    (third : ι = 26 → ∀ r, v.form (.third r) (h.1 + one • v.shift) one = v.form (.third r) (h'.1 + one • v.shift) one)
    (digit : ι = 28 → ∀ d, v.form (.digit d) (h.1 + one • v.shift) one = v.form (.digit d) (h'.1 + one • v.shift) one)
    (check : ι = 31 → v.check h = v.check h') : v.share h own one ι = v.share h' own' one ι := by
  unfold View.share
  split <;> simp only [rest, opened, second, third, digit, check]

variable {P : Public} {L L' : Lead} (hF : SameForms) (hU : SameUploads) (hS : Same P L L') (ω : Fin 4 → Coin) (R : Others)
theorem whole_rest (X : Held) : (L.whole ω R + X).2.2 = (L'.whole ω R + X).2.2 :=
  have e (L : Lead) : (L.whole ω R + X).2.2 = (ω, fun k r => (R.small k r, fun a => ω k r a • R.small k r)) + X.2.2 := rfl
  (e L).trans (e L').symm
theorem whole_row (X : Held) : (L.whole ω R + X).2.1 = (R.key, fun c => (L.whole ω R).1 c • R.key) + X.2.1 := rfl
include hU hS in
theorem opened_same (X : Held) (c : Cell) :
    (L.whole ω R + X).1 c - L.draw.own c = (L'.whole ω R + X).1 c - L'.draw.own c := by
  show (L.whole ω R).1 c + X.1 c - L.draw.own c = (L'.whole ω R).1 c + X.1 c - L'.draw.own c
  rcases c with p | b | x
  · have := congrArg (Int.cast : ℤ → Fp) (congrFun (hU P L L' hS).2.2.1 p)
    simp only [Pi.sub_apply, Int.cast_sub] at this
    show (L.value p : Fp) + _ - (L.draw.mask p : ℤ) = (L'.value p : Fp) + _ - (L'.draw.mask p : ℤ)
    linear_combination this
  · show L.bit b + _ - (0 : ℤ) = L'.bit b + _ - (0 : ℤ)
    rw [hS.2.2.2]
  · show R.bare x + L.draw.own (.bare x) + _ - _ = R.bare x + L'.draw.own (.bare x) + _ - _
    ring
include hF hU hS in
theorem share_same {ι : ℕ} {v : View} (hv : Sound P ι v) (X : Held) (one : Fp) :
    v.share (L.whole ω R + X) L.draw.own one ι = v.share (L'.whole ω R + X) L'.draw.own one ι := by
  have all (l : 28 ≤ ι) (f : Form) : f.factor v.table v.bits v.weights = f.factor P.table P.bits P.weights := by
    rw [hv.bits (by omega), hv.weights l]; exact factor_congr (T' := P.table) (hv.table (by omega)) ..
  have form (f : Form) (e : f.factor v.table v.bits v.weights = f.factor P.table P.bits P.weights) :
      v.form f ((L.whole ω R + X).1 + one • v.shift) one = v.form f ((L'.whole ω R + X).1 + one • v.shift) one := by
    rw [Prod.fst_add, Prod.fst_add, add_assoc, add_assoc]
    exact on_same v f _ _ (by rw [e]; exact hF P L L' ω R f hS)
  refine share_congr v one ι (whole_rest ω R X) (opened_same hU hS ω R X) (fun e r => form _ ?_) (fun e r => form _ ?_)
    (fun e d => form _ (all e.ge _)) fun e => ?_
  · rw [hv.bits e.ge]; exact factor_second ..
  · rw [hv.bits e.ge]; exact factor_third ..
  · unfold View.check
    rw [whole_rest (L' := L'), whole_row, whole_row]
    refine congrArg₂ (· + ·) ?_ rfl
    exact check_same (fun (f : Form) c => (f.factor v.table v.bits v.weights c : Fp)) v.factors _ R.key X.2.1 fun f => by
      rw [all (by omega)]; exact hF P L L' ω R f hS
end Graupel.Keygen.Whole.Mirror
