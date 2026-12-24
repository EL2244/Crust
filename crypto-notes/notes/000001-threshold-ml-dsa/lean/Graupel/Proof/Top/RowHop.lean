import Graupel.Proof.Top.NumCap
import Graupel.Proof.Top.RowOpening
import Graupel.Proof.Top.RowSplit
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopBuilt
open Common.Hop Graupel.Proof Graupel.Proof.Sign.Table
/-! # Graupel: the table becomes uniform, at the price of the two plain problems and a factor -/
noncomputable section
namespace Graupel
open Classical Function Common Graupel.Proof.Hops.Tool
open Graupel.Proof.Sign (Holder Rowed Premises Shaped)
open Graupel.Reductions (toCore)
open Graupel.Proof.Two Graupel.Proof.Two.Sign.Table
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
theorem opening_shaped : Shaped toOpening Sign.Call.isOra (fun _ => false) (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧
    ∀ B, Sends (fun _ => false) (toOpening.run B) 1 := by
  refine Sign.tabled_shaped caps engine _ ?_
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_shaped : Shaped toCircular Sign.Call.isOra (fun _ => false) (·.1.1) (fun _ => 1) (fun _ => True) 35 ∧
    ∀ B, Sends (fun _ => false) (toCircular.run B) 1 := by
  refine Sign.tabled_shaped caps engine _ ?_
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
variable (B : Sign.Caller engine)
theorem opening_asks : Asks (toOpening.run B ()) 1 := opening_shaped.2 B ()
theorem circular_asks : Asks (toCircular.run B ()) 1 := circular_shaped.2 B ()

theorem map_thrice {α β γ δ : Type} (p : PMF α) (f : α → β) (g : β → γ) (h : γ → δ) :
    ((p.map f).map g).map h = p.map fun y => h (g (f y)) := by rw [PMF.map_comp, PMF.map_comp]; rfl
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) :
    (openingLwe b).chance (fun _ => toOpening.run B ()) = (table caps engine B (rowed engine true b)).toReal := by
  refine (capped_chance _ _ (opening_asks B)).trans ((asked_tabled caps engine B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
    (Rows.samples rowsSk true x (payloadSk x k.s k.γ)).bind fun r => (Rows.samples openingRows b ok 0).map fun y =>
      (seedOf x, r, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D)))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Sign.Table.via_sample, Sign.Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lazy_sample, avg_then,
      avg_map, comp_def]
  · refine congrArg _ (funext fun ok => congrArg _ (funext fun x => congrArg _ (funext fun r => ?_)))
    refine Eq.trans ?_ (congrArg (PMF.map _) (drawn_fed engine b x k ok)).symm
    refine Eq.trans ?_ (congrArg (fun p => (PMF.map _ p).map _) (arrange_samples b ok (payloadOkKey x k.s.1 + payloadOkLock k.D)))
    refine Eq.symm ((map_thrice ..).trans ?_)
    rfl

/-- The seed with rows under sk that are real or uniform, for the seed values w, beside uniform rows under ok. -/
def seeded (b : Bool) (w : Fin 3 → Parts) (k : Holder) : PMF (Rowed engine) := (partsOf sparseTernary).bind fun S =>
  (Rows.samples rowsSk b (S, w) (payloadSk (S, w) k.s k.γ)).bind fun r => (unif _).map (seedOf (S, w), r, ·)
theorem rowed_eq (b : Bool) : rowed engine b false = fun k => dealt.bind (seeded b · k) := by
  funext k
  refine Eq.trans (b := engine.main.secret.bind fun x => (engine.main.drawn b x (engine.pay x k.s k.γ)).bind fun r =>
    (unif _).map (engine.key x, r, ·)) ?_ (Eq.trans ?_ (PMF.bind_comm ..))
  · simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const]
  · exact (PMF.bind_bind ..).trans (congrArg _ (funext fun S => (PMF.bind_bind ..).trans
      (congrArg _ (funext fun w => PMF.pure_bind ..))))
/-- The reduction to circular security is exact for seed values v + tp e. -/
theorem circular_table (b : Bool) : (circular b).chance (fun _ => toCircular.run B ()) =
    (table caps engine B fun k => summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (circular_asks B)).trans ((asked_tabled caps engine B _ _ _ (fun S k => seedRest.bind fun v =>
    (Rows.samples circularRows b S (payloadSk (S, 0) 0 0)).bind fun y => (unif (rowsOk.R × rowsOk.R)).map
      (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), ·)) fun s k f => ?_).trans
    (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Sign.Table.via_sample, Sign.Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, lazy_sample, avg_then]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => Eq.symm ?_))
    exact avg_map ..
  · rw [summed, PMF.bind_bind]
    refine (PMF.bind_comm ..).trans (congrArg _ (funext fun v => ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun S => ?_)) (PMF.bind_comm ..)
    simp only [key_joined]
    rw [← PMF.bind_bind, rows_split, PMF.bind_map]; rfl
theorem table_ratio {c : ℝ} (c0 : 0 ≤ c) {p p' : PMF (Fin 3 → Parts)} (h : RatioLe (.ofReal c) p p') (b : Bool) :
    (table caps engine B fun k => p.bind (seeded b · k)).toReal ≤
      c * (table caps engine B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _

/-- The price of splitting the seed values, once on real rows and once on uniform rows. -/
def splitFactor : ℝ := (1 + 1 / 2 ^ 126) ^ 2
theorem rows_hop {L : Sign.Constants} (P : Premises caps engine L) : (Sign.sign caps engine).chance B ≤
    splitFactor * ((Sign.core caps engine).chance ((toCore engine.toEngine).run B) +
      (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) + L.eK)) := by
  have fin (rows) : table caps engine B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio B (by positivity) ratio.1 true
  have ideal := table_ratio B (by positivity) ratio.2 false
  have seed := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (key_le caps engine B P.one)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal P.signs.2.2.2.2, ← core_eq] at seed
  rw [← rowed_eq] at real ideal
  rw [sign_eq, advantage, advantage, opening_table, opening_table, circular_table, circular_table, splitFactor]
  have a := le_abs_self ((table caps engine B (rowed engine true true)).toReal - (table caps engine B (rowed engine true false)).toReal)
  have b := le_abs_self ((table caps engine B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine B fun k => summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg
    ((table caps engine B (rowed engine true true)).toReal - (table caps engine B (rowed engine true false)).toReal)
  have b0 := abs_nonneg ((table caps engine B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine B fun k => summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Graupel
