import Graupel.Adaptive.Keys.Proof.RowsBase
open Common.Hop
/-! # After the ideal key generation: the table becomes uniform, at the price of the two problems at width 3.2 -/
noncomputable section
namespace Graupel.Adaptive.After.Uniform
open Classical Function Common Graupel.Falls Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.IdealKeygen (spread spread_avg cutGamma narrowSk narrowOk half samples_eq half_add body_split)
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable (rel : Bool) (B : Caller ideal)

def drawnTable (law : Holder → Bodies → Laws ideal) : ℝ := (spread fun rho seed A k =>
  avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => won rel B rho seed A k (a, a') (law k (a, a'))).toReal
/-- Real rows under sk, and real or uniform rows under ok. -/
def mixed (real : Bool) (k : Holder) (a : Bodies) : Laws ideal := fun c => (partsOf sparseTernary).bind fun S =>
  (coefficientsOf ternary).bind fun ok => (cutGamma k.s c.centre).bind fun γ => c.values.bind fun w =>
    (narrowSk.body a.1 (S, w) (payloadSk (S, w) k.s γ)).bind fun b =>
      (half narrowOk real a.2 ok (payloadOk (S, w) k.s.1 k.D ok)).map fun b' => settled (b, b') { k with γ } (seedOf (S, w))
/-- Real or uniform rows under sk, and uniform rows under ok. -/
def upper (real : Bool) (k : Holder) (a : Bodies) : Laws ideal := fun c => (partsOf sparseTernary).bind fun S =>
  (unif rowsOk.R).bind fun b' => (cutGamma k.s c.centre).bind fun γ => c.seeds.bind fun v =>
    (half IdealKeygen.circularRows real a.1 S (payloadSk (S, 0) 0 0)).map fun u =>
      settled (u + payloadSk (0, v) k.s γ, b') { k with γ } (seedOf (0, v))
theorem mixed_upper : mixed false = upper true := IdealKeygen.mixed_upper
theorem sign_mixed : (sign ideal rel).chance B = drawnTable rel B (mixed true) := by
  refine (sign_eq rel B).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k =>
    congrArg _ (funext fun a => congrArg _ (funext fun a' => ?_)))))
  refine Eq.trans (b := avg rowsSk.secret fun x => avg rowsOk.secret fun x' => won rel B rho seed A k (a, a') fun c =>
    (ideal.draw c (Tamper.above ⟨⟨⟨rho, k.T, seed, 0, 0⟩, A, a, a'⟩, k, x, x'⟩)).map fun y =>
      settled y.1 { k with γ := y.2.1 } (seedOf (x.1, y.2.2))) (congrArg _ (funext fun x => congrArg _ (funext fun x' => ?_))) ?_
  · refine (congrArg _ (funext fun b => (congrArg _ (funext fun b' => ?_)).trans (avg_const ..))).trans (avg_const ..)
    refine congrArg _ (funext fun c => ext_mean fun g => ?_)
    simp only [IdealKeygen.Choice.draw, mean_bind', mean_map, mean_pure']; rfl
  simp only [won_avg]
  refine congrArg _ (funext fun c => ext_mean fun g => ?_)
  simp only [mixed, half, if_true, IdealKeygen.Choice.draw, skSecrets, mean_bind, mean_bind', mean_map, mean_pure', Tamper.above,
    Table.above, mean_const]
  rfl

/-! ## The two solvers -/
theorem asked_tabled {Q S τ : Type} {R : Q → Type} (secret : PMF S) (answer : S → (x : Q) → PMF (R x))
    (start : Holder → Prog Q R (Bodies × τ)) (finish) (law : S → Holder → PMF (Bodies × τ)) (h : ∀ s k (f : _ → Code engine Bool),
      lazy (Top.dist engine.toEngine) (((start k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist engine.toEngine) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (tabled rel start finish).run B ()) = (spread fun rho seed A k => avg secret fun s =>
      avg (law s k) fun r => won rel B rho seed A k r.1 fun c => (cutGamma k.s c.centre).bind fun γ =>
        (finish c { k with γ } r.2).map fun y => settled y.2 { k with γ } y.1).toReal := by
  let μ (k : Holder) (t : τ) (c : IdealKeygen.Choice) : Code engine (Bodies × Holder × GeneratorSeed) :=
    sample (cutGamma k.s c.centre) >>= fun γ => (fun y => (y.2, { k with γ }, y.1)) <$> sample (finish c { k with γ } t)
  have run (P : Plant engine.toEngine) (k : Holder) (t : τ) (s p) :
      (Prog.serve (tabled rel start finish).host p (.inl (false, t, (P, k, 0), (.start, ()), .start)) >>= fun y =>
        (tabled rel start finish).last y.1 y.2).via (Table.tell (answer s)) =
        (whole caps engine rel (μ k t) (fun k d => pure (Tamper.shifted d k)) p).via (Sign.Table.route P) :=
    planting_run (S := ideal) rel _ _ P t (k, 0) (μ k t) (fun _ => rfl) _ p
  rw [← spread_avg]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  show lazy (Top.dist engine.toEngine) (Prog.via (R := Two R (Top.Ans engine.toEngine)) (Table.tell (answer s))
    (((fun y => (y.1, Sum.inl (false, y.2))) <$> (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder engine t.1 t.2.2) >>= fun k =>
      (start k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, 0, 0⟩ : Public engine.toEngine), r.2,
        ((⟨t.1, t.2.1, t.2.2, r.1.1, r.1.2⟩ : Plant engine.toEngine), k, 0), (Tries.start, ()), Signer.Strings.start))) >>= fun y =>
          (B y.1).serve (tabled rel start finish).host y.2 >>= fun y => (tabled rel start finish).last y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (bind_true ..).trans ?_
  simp only [spread, Table.avg_prod]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    (bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  refine (congrArg (lazy _ · _ true) (Hop.via_bind _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k)) _)).trans ?_
  simp only [Table.via_via, Table.via_call, Table.tell]
  refine (h ..).trans (congrArg _ (funext fun r => ?_))
  refine (congrArg (lazy _ · _ true) (run ..)).trans ((congrArg (· true) (lazy_cells ..).symm).trans ?_)
  refine (whole_value _ (fun c : IdealKeygen.Choice => (cutGamma k.s c.centre).bind fun γ => (finish c { k with γ } r.2).map fun y =>
    (y.2, { k with γ }, y.1)) (fun t d => .pure (Tamper.shifted d t)) (fun c f T => ?_) fun _ _ _ _ => pure_now ..).trans
      (congrArg _ (funext fun c => ?_))
  · simp only [μ, LawfulMonad.bind_assoc, bind_map_left, Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  · simp only [PMF.map_bind, PMF.map_comp]; rfl
theorem tabled_asks {Q τ : Type} {R : Q → Type} {start : Holder → Prog Q R (Bodies × τ)} {finish}
    (one : ∀ k, Law.Calls (fun _ => true) (start k) 1) : Asks ((tabled rel start finish).run B ()) 1 := by
  refine planting_asks (S := ideal) rel B (fun _ _ k _ => ?_) fun _ _ _ _ _ _ => trivial
  change Law.Calls _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k) >>= _) _
  refine calls_le (m := 0) (calls_via (one k) fun _ => calls_one _) ?_ (show 1 * 1 + 0 ≤ 1 from le_rfl)
  exact fun _ => trivial
theorem ideal_opening_asks : Asks ((Ideal.toOpening rel).run B ()) 1 := by
  refine tabled_asks rel B ?_; exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem ideal_circular_asks : Asks ((Ideal.toCircular rel).run B ()) 1 := by
  refine tabled_asks rel B ?_; exact fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem ideal_opening (b : Bool) :
    (IdealKeygen.openingLwe b).chance (fun _ => (Ideal.toOpening rel).run B ()) = drawnTable rel B (mixed b) := by
  refine (capped_chance _ _ (ideal_opening_asks rel B)).trans ((asked_tabled rel B _ _ _ _ (fun ok k => (partsOf sparseTernary).bind fun S =>
    (unif rowsSk.R).bind fun a => (IdealKeygen.openingRows.samples b ok 0).map fun y => ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  let L (S a) (u : rowsOk.R) : Laws ideal := fun c => (cutGamma k.s c.centre).bind fun γ => (c.values.bind fun w =>
    (narrowSk.body a (S, w) (payloadSk (S, w) k.s γ)).bind fun b => .pure
      (seedOf (S, w), b, u + (payloadOkKey (S, w) k.s.1 + payloadOkLock k.D))).map fun y => settled y.2 { k with γ } y.1
  have e (ok S a) := congrArg (avg · fun y => won rel B rho seed A k (a, y.1) (L S a y.2))
    ((IdealKeygen.arrange_samples b ok (payloadOkMoved k.D)).trans (samples_eq ..))
  simp only [Table.avg_then, avg_map, comp_def] at e ⊢
  refine (congrArg _ (funext fun ok => congrArg _ (funext fun S => congrArg _ (funext fun a => e ok S a)))).trans ?_
  simp only [Table.avg_comm _ (unif rowsSk.R), Table.avg_comm (partsOf sparseTernary) (unif rowsOk.R),
    Table.avg_comm (coefficientsOf ternary) (unif rowsOk.R), won_avg]
  refine congrArg _ (funext fun a => congrArg _ (funext fun a' => congrArg _ (funext fun c => (PMF.bind_comm ..).trans ?_)))
  refine congrArg _ (funext fun S => congrArg _ (funext fun ok => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => ?_))))
  simp only [PMF.map_bind, PMF.pure_map]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun w => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))))
  rw [payloadOk, add_comm _ (_ * _), ← half_add, PMF.map_comp]
  rfl
/-- The reduction to circular security is exact. -/
theorem ideal_circular (b : Bool) :
    (IdealKeygen.circular b).chance (fun _ => (Ideal.toCircular rel).run B ()) = drawnTable rel B (upper b) := by
  refine (capped_chance _ _ (ideal_circular_asks rel B)).trans ((asked_tabled rel B _ _ _ _ (fun S _ =>
    (IdealKeygen.circularRows.samples b S (payloadSk (S, 0) 0 0)).bind fun y =>
      (unif (rowsOk.R × rowsOk.R)).map fun r => ((y.1, r.1), y.2, r.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  simp only [samples_eq, Table.avg_then, avg_map, comp_def, Table.avg_prod (α := rowsOk.R), PMF.map_comp]
  simp only [Table.avg_comm (partsOf sparseTernary) (unif rowsSk.R), won_avg]
  refine congrArg _ (funext fun a => (congrArg _ (funext fun S => Table.avg_comm ..)).trans ((Table.avg_comm ..).trans ?_))
  simp only [won_avg]
  refine congrArg _ (funext fun a' => congrArg _ (funext fun c => congrArg _ (funext fun S => (PMF.bind_comm ..).trans ?_)))
  exact congrArg _ (funext fun b' => (PMF.bind_comm ..).trans (congrArg _ (funext fun γ => PMF.bind_comm ..)))
/-- Uniform rows hide the payloads, and the seed is uniform, so Γ and the seed may be drawn at the change. -/
theorem upper_core : drawnTable rel B (upper false) = Game.chance (core rel drawn) (tableless drawn B) := by
  rw [core_eq, drawnTable]
  refine congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => Eq.symm ?_))
  simp only [Table.avg_prod (α := rowsSk.R), Table.avg_prod (α := rowsOk.R), Table.avg_comm (unif GeneratorSeed), won_avg]
  refine congrArg _ (funext fun a => (Table.avg_comm ..).trans (congrArg _ (funext fun a' => ?_)))
  rw [won_avg]
  refine value_congr _ fun c T q => ?_
  simp only [upper, half, Bool.false_eq_true, if_false, Table.avg_then, avg_map, avg_pure, avg_const, comp_def, settled]
  have shift (b' γ v) : (avg (unif rowsSk.R) fun u => after caps engine rel T (q (u + payloadSk (0, v) k.s γ, b')) fun d =>
      .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))) = avg (unif rowsSk.R) fun u => after caps engine rel T (q (u, b')) fun d =>
        .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v))) := mean_unif_congr (Equiv.addRight _) fun u =>
    after caps engine rel T (q (u, b')) fun d => .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))
  simp only [shift, Table.avg_comm _ (unif rowsSk.R), after_avg]
  refine congrArg _ (funext fun u => (Table.avg_comm ..).trans (congrArg _ (funext fun b' => (after_avg ..).trans ?_)))
  refine congrArg _ (funext fun d => ext_mean fun g => ?_)
  simp only [Drift.move, mean_bind, mean_map, mean_pure]
  refine (mean_comm ..).trans (congrArg _ (funext fun γ => Eq.symm ?_))
  refine (mean_map c.seeds (fun v => seedOf (0, v)) fun K => g (Tamper.shifted d ({ k with γ }, K))).symm.trans ?_
  rw [c.uniform]
  exact mean_unif_congr (Equiv.addRight d.1) fun K => g ({ k with γ := γ + d.2 }, K)
theorem _root_.Graupel.Adaptive.After.rows_drawn : Rows drawn Ideal.table := fun rel B => by
  have k : 0 ≤ Actual.proved.eK := (Two.Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have c : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have c0 := Hop.chance_nonneg (core rel drawn) (tableless drawn B)
  have t0 : 0 ≤ Ideal.table rel B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) c)
  rw [sign_mixed, Ideal.table, advantage, advantage, ideal_opening, ideal_opening, ideal_circular, ideal_circular, ← upper_core, mixed_upper]
  linarith [le_abs_self (drawnTable rel B (mixed true) - drawnTable rel B (upper true)),
    le_abs_self (drawnTable rel B (upper true) - drawnTable rel B (upper false))]
theorem _root_.Graupel.Adaptive.After.asks_ideal : Asks ((Ideal.toOpening rel).run B ()) 1 ∧ Asks ((Ideal.toCircular rel).run B ()) 1 :=
  ⟨ideal_opening_asks rel B, ideal_circular_asks rel B⟩
end Graupel.Adaptive.After.Uniform
