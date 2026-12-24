import MoulinTables.Proof.Two.Plan
import MoulinTables.Proof.Late.Shift

/-! # The distribution of an attempt, given what has shown -/
noncomputable section
namespace MoulinTables.Two.Late
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {r : Row} {m : ℕ} (key : Key)

/-- What a Commit named and showed. -/
abbrev Done := Moves × Vec 5 Fq × Vec 6 Fq
/-- The attempt with these hidden values. -/
def build (φ : Cover r m) (x : Pair) (h : Fm m) (d : Piece r m) (E : ℕ × ℕ) (μ : Vec 5 Fq) : Attempt r m :=
  ⟨φ, x, ((fitted key.2 x φ).hidden.1, (fitted key.2 x φ).hidden.2.1, h), d, E, μ⟩
/-- The summed noise on the coset of `Ω`. -/
def onCoset (r : Row) (v : Moves) (x : Pair) (Ω : Vec 6 Fq) : PMF Pair :=
  (smoothed r v.offset x).bind fun z => given (v.rest r z) (image key.1.2 · = Ω)
/-- The mask `μ`, before and after Commit. -/
def maskLaw (r : Row) (x : Pair) : Option Done → PMF (Vec 5 Fq)
  | none => unif _
  | some y => (onCoset key r y.1 x (y.2.2 + key.1.2.app y.2.1)).map fun z => modq z.1 - y.2.1
/-- The attempt, given its public part and its Commit. -/
def law (φ : Cover r m) (y : Option Done) : PMF (Attempt r m) :=
  r.table.bind fun x => (unif (Fm m)).bind fun h => (unif (Piece r m)).bind fun d => r.coin.bind fun E =>
    (maskLaw key r x y).map (build key φ x h d E)

/-- The opened values with the hidden piece of `r̂` are a bijective image of the hidden pieces and `o`. -/
def reveal (a : Fin 256 → Ring r) (b : Fin 128 → Fp) (c : Fm m → Dial) : Piece r m × Dial ≃ Opened r × Fm m where
  toFun y := ((a - y.1.1, b - y.1.2.1, y.2 - c y.1.2.2), y.1.2.2)
  invFun y := ((a - y.1.1, b - y.1.2.1, y.2), y.1.2.2 + c y.2)
  left_inv y := by simp
  right_inv y := by simp

/-- **At the birth** the known `υ` and the opened values are uniform. -/
theorem born (v : Fin m → Piece r m) (g : (Fin m → Piece r m) × Opened r → Attempt r m → ℝ≥0∞) :
    (mean r.table fun x => mean (unif (Fin m → Piece r m)) fun υ => mean (unif (Piece r m)) fun hid => mean (unif (Piece r m)) fun d =>
      mean r.coin fun E => mean (unif Dial) fun o => mean (unif (Vec 5 Fq)) fun μ =>
        let e : Opened r := ((fun i : Fin 256 => (product x key.2 i : Ring r)) - ∑ U, (v U).1 - hid.1,
          (fun i : Fin 128 => (r.gain * gram key.2 (i.castLE (by norm_num)) : Fp)) - ∑ U, (v U).2.1 - hid.2.1,
          o - E.1 - (∑ U, (v U).turn (υ U) + hid.turn d))
        g (υ, e) ⟨⟨v, υ, e⟩, x, hid, d, E, μ⟩) =
    mean (unif ((Fin m → Piece r m) × Opened r)) fun y => mean (law key ⟨v, y.1, y.2⟩ none) (g y) := by
  simp only [law, maskLaw, mean_bind, mean_map]
  rw [mean_unif_prod, mean_comm]
  refine mean_congr _ fun υ _ => ?_
  rw [mean_comm (unif (Opened r))]
  refine mean_congr _ fun x _ => ?_
  rw [mean_comm]
  conv_rhs => enter [2, e]; rw [mean_comm]
  rw [mean_comm (unif (Opened r))]
  refine mean_congr _ fun d _ => ?_
  rw [mean_comm]
  conv_rhs => enter [2, e]; rw [mean_comm]
  rw [mean_comm (unif (Opened r))]
  refine mean_congr _ fun E _ => ?_
  have := mean_unif_congr (reveal ((fun i : Fin 256 => (product x key.2 i : Ring r)) - ∑ U, (v U).1)
    ((fun i : Fin 128 => (r.gain * gram key.2 (i.castLE (by norm_num)) : Fp)) - ∑ U, (v U).2.1)
    fun h => E.1 + (∑ U, (v U).turn (υ U) + Piece.turn (r := r) (0, 0, h) d))
    fun y => mean (unif (Vec 5 Fq)) fun μ => g (υ, y.1) (build key ⟨v, υ, y.1⟩ x y.2 d E μ)
  rw [mean_unif_prod (α := Piece r m), mean_unif_prod (α := Opened r)] at this
  refine Eq.trans (mean_congr _ fun hid _ => mean_congr _ fun o _ => mean_congr _ fun μ _ => ?_) this
  simp only [reveal, Equiv.coe_fn_mk, build, fitted, sub_sub_cancel, ← sub_sub o, Piece.turn]

/-- **At Commit** the sums are uniform, and they fix `μ`. -/
theorem committed (φ : Cover r m) (v : Moves) (g : Vec 5 Fq × Vec 6 Fq → Attempt r m → ℝ≥0∞) :
    (mean (law key φ none) fun t => mean (unif (Vec 5 Fq)) fun e => mean (unif (Vec 6 Fq)) fun Ω => mean (onCoset key r v t.x Ω) fun y =>
      g (e, Ω - key.1.2.app e) { t with mask := modq y.1 - e }) =
    mean (unif (Vec 5 Fq)) fun e => mean (unif (Vec 6 Fq)) fun Ω =>
      mean (law key φ (some (v, e, Ω - key.1.2.app e))) (g (e, Ω - key.1.2.app e)) := by
  have e (t : Attempt r m → ℝ≥0∞) y : mean (law key φ y) t = mean (r.table.bind fun x => (unif (Fm m)).bind fun h => (unif (Piece r m)).bind fun d =>
      r.coin.map fun E => (x, h, d, E)) fun w => mean (maskLaw key r w.1 y) fun μ => t (build key φ w.1 w.2.1 w.2.2.1 w.2.2.2 μ) := by
    simp only [law, mean_bind, mean_map]
  simp only [e, maskLaw, mean_map, sub_add_cancel, build, mean_const]
  rw [mean_comm]
  exact mean_congr _ fun e _ => mean_comm ..

/-- A coin with the chance of an event is the test of this event. -/
theorem mean_biased_event {α : Type} (d : PMF α) (P : α → Prop) (a b : ℝ≥0∞) :
    mean d (fun y => if P y then a else b) = mean (biased (d.toOuterMeasure {y | P y})) fun t => if t then a else b := by
  have one := mean_ind_add_not d P
  have e (y) : (if P y then a else b) = ind (P y) * a + ind (¬ P y) * b := by by_cases h : P y <;> simp [ind, h]
  rw [mean_biased, ← mean_ind, min_eq_left (mean_ind_le_one d P), ← one, ENNReal.add_sub_cancel_left (mean_ind_ne_top d P)]
  simp only [e, mean_add, mean_mul_const, if_true, Bool.false_eq_true, if_false]

/-- **At Answer** the value is uniform, and the verdict and the response are those of the late test. -/
theorem answered (p' : ℕ) (φ : Cover r m) {y : Done} (w : y.1.Wide r) (c : Chal) (g : Fm m × Option (Vec 5 Fq) → ℝ≥0∞) :
    (mean (law key φ (some y)) fun t =>
      g (t.value c, if t.Passes (arc r p' (t.value c)) then some (t.mask + modq (scale c key.2.1)) else none)) =
    mean (unif (Fm m)) fun v => mean (keyed (form r m p') key.2 φ () c v y.1) fun z => z.elim (g (v, none)) fun z =>
      mean (given (y.1.rest r z) (image key.1.2 · = y.2.2 + key.1.2.app y.2.1 + scale c key.pub.2)) fun Z => g (v, some (modq Z.1 - y.2.1)) := by
  simp only [law, maskLaw, keyed, trueTest, mean_bind, mean_map, mean_bind', mean_map']
  rw [mean_comm (unif (Fm m))]
  refine mean_congr _ fun x _ => ?_
  let pass (v : Fm m) := mean (onCoset key r y.1 x (y.2.2 + key.1.2.app y.2.1)) fun z => g (v, some (modq z.1 - y.2.1 + modq (scale c key.2.1)))
  calc _ = mean (unif (Piece r m)) fun d => mean (unif (Fm m)) fun v => mean r.coin fun E =>
        if ((fitted key.2 x φ).at c v d E).Passes (arc r p' v) then pass v else g (v, none) := by
        rw [mean_comm]
        refine mean_congr _ fun d _ => ?_
        rw [← mean_unif_equiv (Equiv.subRight ((fitted key.2 x φ).part c + (fitted key.2 x φ).hidden.share d c))]
        refine mean_congr _ fun v _ => mean_congr _ fun E _ => ?_
        have val (μ) : (build key φ x (v - ((fitted key.2 x φ).part c + (fitted key.2 x φ).hidden.share d c)) d E μ).value c = v :=
          add_sub_cancel _ _
        have ps (μ j) : (build key φ x (v - ((fitted key.2 x φ).part c + (fitted key.2 x φ).hidden.share d c)) d E μ).Passes j ↔
            ((fitted key.2 x φ).at c v d E).Passes j := by rw [← sub_sub]; rfl
        simp only [Equiv.subRight_apply, val, ps]
        split_ifs
        · rfl
        · exact mean_const ..
    _ = _ := by
        rw [mean_comm]
        refine mean_congr _ fun v _ => ?_
        have := mean_biased_event (do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ))
          (fun y => ((fitted key.2 x φ).at c v y.1 y.2).Passes (arc r p' v)) (pass v) (g (v, none))
        simp only [mean_bind', mean_pure'] at this
        refine this.trans (mean_congr _ fun t _ => ?_)
        cases t
        · simp
        · simp only [if_true, mean_map', Option.elim_some, Key.pub, MoulinTables.Late.coset_shift w, mean_map, pass, onCoset, mean_bind]
          simp only [shift, Prod.fst_add, modq_add, add_sub_right_comm]

end MoulinTables.Two.Late
