import Graupel.Adaptive.Keys.Proof.RowsBase
open Common.Hop
/-! # After an altered dealer: the table becomes uniform at the price of the two plain problems, and the move of the seed drops out -/
noncomputable section
namespace Graupel.Adaptive.After.Uniform
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (rowed drawn_fed)
open Graupel.IdealKeygen (spread spread_avg)
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable {Q S : Type} {R : Q → Type} (rel : Bool) (B : Caller dealer)

/-- The chance of a win when the generator's seed and the rows have the law rows. -/
def dealtTable (rows : Holder → PMF (Rowed engine)) : ℝ≥0∞ := spread fun rho seed A k => avg (rows k) fun r =>
  won rel B rho seed A k (r.2.1.1, r.2.2.1) fun _ => .pure (settled (r.2.1.2, r.2.2.2) k r.1)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF (Rowed engine)) :
    dealtTable rel B (fun k => p.bind (rows · k)) = avg p fun s => dealtTable rel B (rows s) := by
  simp only [dealtTable, Table.avg_then, spread_avg]
theorem table_le_one (rows) : dealtTable rel B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => won_le_one ..
theorem sign_rowed : (sign dealer rel).chance B = (dealtTable rel B (rowed engine true true)).toReal := by
  refine (sign_eq rel B).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_)))
  simp only [rowed, Rows.drawn, if_true, Table.avg_then, avg_map, comp_def, PMF.pure_map]
  refine Eq.trans (congrArg _ (funext fun a => (Table.avg_comm ..).trans (congrArg _ (funext fun x => (Table.avg_comm ..).trans
    (congrArg _ (funext fun x' => Table.avg_comm ..)))))) ?_
  refine (Table.avg_comm ..).trans ((congrArg _ (funext fun x => Table.avg_comm ..)).trans ((Table.avg_comm ..).trans ?_))
  rfl
/-- A solver that shows the halves c0 of its rows at the choice. -/
abbrev showing (rows : Holder → Prog Q R (Rowed engine)) :=
  later (Signer.tabled caps engine rel rows) fun d s => ((s.1.1, Tamper.shifted d s.1.2), s.2)
theorem asked_showing (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed engine))
    (law : S → Holder → PMF (Rowed engine)) (h : ∀ s k (f : _ → Code engine Bool),
      lazy (Top.dist engine.toEngine) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist engine.toEngine) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (showing rel rows).run B ()) = (dealtTable rel B fun k => secret.bind (law · k)).toReal := by
  have run (P : Plant engine.toEngine) (k) (b : Bodies) (s p) :
      (Prog.serve (showing rel rows).host p (.inl (false, b, (P, k), (.start, ()), .start)) >>= fun y =>
        (showing rel rows).last y.1 y.2).via (Table.tell (answer s)) =
        (whole caps engine rel (fun _ => pure (b, k)) (fun k d => pure (Tamper.shifted d k)) p).via (Sign.Table.route P) :=
    planting_run (S := dealer) rel _ _ P b k _ (fun _ => rfl) _ p
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  show lazy (Top.dist engine.toEngine) (Prog.via (R := Two R (Top.Ans engine.toEngine)) (Table.tell (answer s))
    (((fun y => (y.1, Sum.inl (false, y.2))) <$> (fun y => (blank y.1, (y.1.main, y.1.sub), y.2)) <$>
      (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder engine t.1 t.2.2) >>= fun k =>
      (rows k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public engine.toEngine),
        ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant engine.toEngine), k, r.1), (Tries.start, ()), Signer.Strings.start))) >>= fun y =>
          (B y.1).serve (showing rel rows).host y.2 >>= fun y => (showing rel rows).last y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (bind_true ..).trans ?_
  simp only [dealtTable, spread, Table.avg_prod]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    (bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  refine (congrArg (lazy _ · _ true) (Hop.via_bind _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (rows k)) _)).trans ?_
  simp only [Table.via_via, Table.via_call, Table.tell]
  refine (h ..).trans (congrArg _ (funext fun r => ?_))
  refine (congrArg (lazy _ · _ true) (run ..)).trans ((congrArg (· true) (lazy_cells ..).symm).trans ?_)
  refine (whole_value _ (fun _ => .pure ((r.2.1.2, r.2.2.2), k, r.1)) (fun t d => .pure (Tamper.shifted d t))
    (fun _ _ _ => pure_now ..) fun _ _ _ _ => pure_now ..).trans (congrArg _ (funext fun c => PMF.pure_map ..))
theorem showing_asks {rows : Holder → Prog Q R (Rowed engine)} (one : ∀ k, Law.Calls (fun _ => true) (rows k) 1) :
    Asks ((showing rel rows).run B ()) 1 := by
  refine planting_asks (S := dealer) rel B (Law.calls_map.2 fun _ _ k _ => ?_) fun _ _ => trivial
  change Law.Calls _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (rows k) >>= _) _
  refine calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)
  exact fun _ => trivial
theorem key_le {e : ℝ≥0∞} (h : ∀ X, Graupel.chance (engine.main.secret.map engine.key) X ≤ Graupel.chance (unif GeneratorSeed) X + e) :
    dealtTable rel B (rowed engine false false) ≤ dealtTable rel B (fun _ => (unif GeneratorSeed).bind (Table.beside engine)) + e := by
  have := avg_le_of_sets h fun K => table_le_one rel B fun _ => Table.beside engine K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, Table.beside]
/-- No answer before the change reads the seed, so a uniform seed stays uniform after its move. -/
theorem uniform_core : (dealtTable rel B fun _ => (unif GeneratorSeed).bind (Table.beside engine)).toReal =
    Game.chance (core rel dealt) (tableless dealt B) := by
  rw [core_eq, dealtTable]
  refine congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))
  simp only [Table.beside, Table.avg_then, avg_map, comp_def, Table.avg_comm (unif GeneratorSeed), won_avg]
  refine congrArg _ (funext fun r => congrArg _ (funext fun r' => value_congr _ fun c T q => ?_))
  simp only [Table.avg_then, avg_pure, settled, after_avg]
  refine congrArg _ (funext fun d => ext_mean fun g => ?_)
  simp only [Drift.move, mean_bind, mean_map, mean_pure]
  exact mean_unif_congr (Equiv.addRight d.1) fun K => g ({ k with γ := k.γ + d.2 }, K)
theorem dealt_opening_asks : Asks ((Dealt.toOpening rel).run B ()) 1 := by
  refine showing_asks rel B ?_; exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem dealt_circular_asks : Asks ((Dealt.toCircular rel).run B ()) 1 := by
  refine showing_asks rel B ?_; exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem dealt_opening (b : Bool) :
    (openingLwe b).chance (fun _ => (Dealt.toOpening rel).run B ()) = (dealtTable rel B (rowed engine true b)).toReal := by
  refine (capped_chance _ _ (dealt_opening_asks rel B)).trans ((asked_showing rel B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
    (Rows.samples rowsSk true x (payloadSk x k.s k.γ)).bind fun r => (Rows.samples openingRows b ok 0).map fun y =>
      (seedOf x, r, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D)))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  · refine congrArg _ (funext fun ok => congrArg _ (funext fun x => congrArg _ (funext fun r => ?_)))
    refine Eq.trans ?_ (congrArg (PMF.map _) (drawn_fed engine b x k ok)).symm
    refine Eq.trans ?_ (congrArg (fun p => (PMF.map _ p).map _) (arrange_samples b ok (payloadOkKey x k.s.1 + payloadOkLock k.D)))
    refine Eq.symm ((map_thrice ..).trans ?_)
    rfl
/-- The reduction to circular security is exact for seed values v + tp e. -/
theorem dealt_circular (b : Bool) : (circular b).chance (fun _ => (Dealt.toCircular rel).run B ()) =
    (dealtTable rel B fun k => summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (dealt_circular_asks rel B)).trans ((asked_showing rel B _ _ _ (fun S k => seedRest.bind fun v =>
    (Rows.samples circularRows b S (payloadSk (S, 0) 0 0)).bind fun y => (unif (rowsOk.R × rowsOk.R)).map
      (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), ·)) fun s k f => ?_).trans
    (congrArg _ (congrArg _ (funext fun k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then]
    refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => Eq.symm ?_))
    exact avg_map ..
  · rw [summed, PMF.bind_bind]
    refine (PMF.bind_comm ..).trans (congrArg _ (funext fun v => ?_))
    rw [PMF.bind_map]
    refine Eq.trans (congrArg _ (funext fun S => ?_)) (PMF.bind_comm ..)
    simp only [key_joined]
    rw [← PMF.bind_bind, rows_split, PMF.bind_map]; rfl
theorem table_ratio {c : ℝ} (c0 : 0 ≤ c) {p p' : PMF (Fin 3 → Parts)} (h : RatioLe (.ofReal c) p p') (b : Bool) :
    (dealtTable rel B fun k => p.bind (seeded b · k)).toReal ≤ c * (dealtTable rel B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _
theorem _root_.Graupel.Adaptive.After.rows_dealt : Rows dealt Dealt.table := fun rel B => by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have fin (rows) : dealtTable rel B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio rel B (by positivity) ratio.1 true
  have ideal := table_ratio rel B (by positivity) ratio.2 false
  have seed := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (key_le rel B P.one)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal P.signs.2.2.2.2, uniform_core] at seed
  rw [← rowed_eq] at real ideal
  rw [sign_rowed, Dealt.table, advantage, advantage, dealt_opening, dealt_opening, dealt_circular, dealt_circular, splitFactor]
  have a := le_abs_self ((dealtTable rel B (rowed engine true true)).toReal - (dealtTable rel B (rowed engine true false)).toReal)
  have b := le_abs_self ((dealtTable rel B fun k => summed.bind (seeded true · k)).toReal -
    (dealtTable rel B fun k => summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg ((dealtTable rel B (rowed engine true true)).toReal - (dealtTable rel B (rowed engine true false)).toReal)
  have b0 := abs_nonneg ((dealtTable rel B fun k => summed.bind (seeded true · k)).toReal -
    (dealtTable rel B fun k => summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
theorem _root_.Graupel.Adaptive.After.asks_dealt : Asks ((Dealt.toOpening rel).run B ()) 1 ∧ Asks ((Dealt.toCircular rel).run B ()) 1 :=
  ⟨dealt_opening_asks rel B, dealt_circular_asks rel B⟩
end Graupel.Adaptive.After.Uniform
