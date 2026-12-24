import Graupel.Turns.Keys.Strong.Proof.RowsStages
open Common.Hop
/-! # After the ideal key generation, the strong forms: the table becomes uniform, at the price of the two problems -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Uniform.Ideal
open Classical Function Common Graupel.Proof Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (avg_holder)
open Graupel.Tamper (mm bm)
open Graupel.IdealKeygen (Choice Drift Both Next cutGamma narrowSk inside spread spread_avg settled mixed upper half
  samples_eq half_add moved_now told lazy_core coreRoute)
open Graupel.Release.Marks (Points core_noted)
open WithTokens (toCore)
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk

abbrev Laws := Choice → PMF (Halves × Next Moves)
variable (up : Sign.Output → Prop) (B : Public engine.toEngine → Both engine Moves Choice Halves)
/-- The chance of a win for the holder k and the halves c1 in a, where law gives the reply to the choice. -/
def wonAt (rho seed : Key) (A : Mat) (k : Holder) (a : Halves) (law : Laws) : ℝ≥0∞ :=
  value caps engine up (cells ⟨rho, seed, A, a.1, a.2⟩) (B ⟨rho, k.T, seed, 0, 0⟩) law
def table (law : Holder → Halves → Laws) : ℝ := (spread fun rho seed A k =>
  avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => wonAt up B rho seed A k (a, a') (law k (a, a'))).toReal
theorem won_avg {β : Type} (rho seed A k a) (μ : PMF β) (law : β → Laws) :
    avg μ (fun b => wonAt up B rho seed A k a (law b)) = wonAt up B rho seed A k a fun c => μ.bind (law · c) := value_avg ..
theorem sign_eq : Game.chance (sign .ideal up) B = table up B (mixed true) := by
  refine (sign_value ..).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k =>
    congrArg _ (funext fun a => congrArg _ (funext fun a' => ?_)))))
  refine Eq.trans (b := avg rowsSk.secret fun x => avg rowsOk.secret fun x' =>
    wonAt up B rho seed A k (a, a') fun c => (c.low ⟨⟨⟨rho, k.T, seed, 0, 0⟩, A, a, a'⟩, k, x, x'⟩).map fun κ =>
      settled (IdealKeygen.halves κ) κ.k κ.k.γ (seedOf κ.x)) (congrArg _ (funext fun x => congrArg _ (funext fun x' => ?_))) ?_
  · refine (congrArg _ (funext fun b => (congrArg _ (funext fun b' => ?_)).trans (avg_const ..))).trans (avg_const ..)
    refine congrArg _ (funext fun c => ext_mean fun g => ?_)
    simp only [WithTokens.low, Origin.draw, Choice.low, Choice.draw, mean_bind', mean_map, mean_pure']; rfl
  simp only [won_avg]
  refine congrArg _ (funext fun c => ext_mean fun g => ?_)
  simp only [mixed, half, if_true, Choice.low, Choice.draw, skSecrets, mean_bind, mean_bind', mean_map, mean_pure', Tamper.above,
    Table.above, mean_const]
  rfl

/-! ## The two solvers -/
theorem asked_tabled {Q S τ : Type} {R : Q → Type} (secret : PMF S) (answer : S → (x : Q) → PMF (R x))
    (start : Holder → Prog Q R (Halves × τ)) (finish) (law : S → Holder → PMF (Halves × τ)) (h : ∀ s k (f : _ → Code engine Bool),
      lazy (Top.dist engine.toEngine) (((start k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist engine.toEngine) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (drawnTable up start finish).run B ()) = (spread fun rho seed A k => avg secret fun s =>
      avg (law s k) fun r => wonAt up B rho seed A k r.1 fun c => (cutGamma k.s c.centre).bind fun γ =>
        (finish c { k with γ } r.2).map fun y => settled y.2 k γ y.1).toReal := by
  let μ (k : Holder) (t : τ) (c : Choice) : Code engine (Halves × Holder × GeneratorSeed) := sample (cutGamma k.s c.centre) >>= fun γ =>
    (fun y => (y.2, { k with γ }, y.1)) <$> sample (finish c { k with γ } t)
  have run (P : Plant engine.toEngine) (k : Holder) (t : τ) (s p) :
      (Prog.serve (drawnTable up start finish).host p (some t, none, ((P, k, 0), .start, ()), .start) >>= fun y =>
        (drawnTable up start finish).last y.1 y.2).via (Table.tell (answer s)) =
        (whole caps engine up (μ k t) (fun k d => pure (Tamper.shifted d k)) p).via (route P) := by
    exact (congrArg _ (run_layer caps engine up
      (Low.tabling up (R := R) fun _ => pure (0, 0, 0))
      (inside engine P) (fun s => (((P, s.1.1), s.1.2), s.2)) (planted_step caps engine P) (planted_last caps engine up P) Tamper.shifted
      (fun _ _ => rfl) (μ k t) t (k, 0) (fun _ => rfl) p)).trans (told ..)
  rw [← spread_avg]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  show lazy (Top.dist engine.toEngine) (Prog.via (R := Two R (Top.Ans engine.toEngine)) (Table.tell (answer s))
    (((fun y => (y.1, some y.2.1, y.2.2)) <$> (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder engine t.1 t.2.2) >>= fun k =>
      (start k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, 0, 0⟩ : Public engine.toEngine), r.2, none,
        (((⟨t.1, t.2.1, t.2.2, r.1.1, r.1.2⟩ : Plant engine.toEngine), k, 0), Tries.start, ()), Points.start))) >>= fun y =>
          (B y.1).serve (drawnTable up start finish).host y.2 >>= fun y => (drawnTable up start finish).last y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (bind_true ..).trans ?_
  simp only [spread, Table.avg_prod]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    (bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  refine (congrArg (lazy _ · _ true) (Hop.via_bind _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (start k)) _)).trans ?_
  simp only [Table.via_via, Table.via_call, Table.tell]
  refine (h ..).trans (congrArg _ (funext fun r => ?_))
  refine (congrArg (lazy _ · _ true) (run ..)).trans ((congrArg (· true) (lazy_cells ..).symm).trans ?_)
  refine (whole_value _ (fun c : Choice => (cutGamma k.s c.centre).bind fun γ => (finish c { k with γ } r.2).map fun y =>
    (y.2, { k with γ }, y.1)) (fun t d => .pure (Tamper.shifted d t)) (fun c f T => ?_) moved_now).trans (congrArg _ (funext fun c => ?_))
  · simp only [μ, LawfulMonad.bind_assoc, bind_map_left, Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  · simp only [PMF.map_bind, PMF.map_comp]; rfl
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) : (WithTokens.openingLwe .ideal b).chance (fun _ => (toOpening up .ideal).run B ()) = table up B (mixed b) := by
  refine (capped_chance _ _ (opening_asks .ideal up B)).trans ((asked_tabled up B _ _ _ _ (fun ok k => (partsOf sparseTernary).bind fun S =>
    (unif rowsSk.R).bind fun a => (IdealKeygen.openingRows.samples b ok 0).map fun y =>
      ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
    fun s k f => ?_).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_))))
  · simp only [Hop.via_bind, Hop.via_pure, Table.via_sample, Table.via_call, LawfulMonad.bind_assoc, LawfulMonad.pure_bind,
      Table.lazy_sample, Table.avg_then, avg_map, comp_def]
  let L (S a) (u : rowsOk.R) : Laws := fun c => (cutGamma k.s c.centre).bind fun γ => (c.values.bind fun w =>
    (narrowSk.body a (S, w) (payloadSk (S, w) k.s γ)).bind fun b => .pure
      (seedOf (S, w), b, u + (payloadOkKey (S, w) k.s.1 + payloadOkLock k.D))).map fun y => settled y.2 k γ y.1
  have e (ok S a) := congrArg (avg · fun y => wonAt up B rho seed A k (a, y.1) (L S a y.2))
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
theorem circular_table (b : Bool) : (WithTokens.circular .ideal b).chance (fun _ => (toCircular up .ideal).run B ()) = table up B (upper b) := by
  refine (capped_chance _ _ (circular_asks .ideal up B)).trans ((asked_tabled up B _ _ _ _ (fun S _ =>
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

/-! ## The game with no table -/
abbrev joined := (toCore .ideal).comp (tableFree .ideal up)
abbrev coreHost (x s) := raise ((joined up).host x s)
theorem core_live (P u b b' c s x) (h : u.isNone ∧ b.isSome ∧ b'.isSome ∨ Sign.Call.isOra x) :
    coreHost up (.inl (.inl x)) ((u, b, P, c), b', s) = (fun y => (y.1, (u, b, P, c), b', y.2)) <$>
      (signer caps engine x s).via (coreRoute P) := by
  let E := engine.toEngine
  have only : b'.isSome ∨ Tamper.Only Sign.Call.isOra ((Reductions.toCore E).host x P) := h.imp (·.2.2) fun hx =>
    let ⟨f, e, w⟩ := Solver.shaped_profile (core_shaped E).1 x P hx; e ▸ (Tamper.only_weigh (w 0)).map _
  have e : IdealKeygen.toCore.host (.inl (.inl x)) (u, b, P, c) =
      (fun r => (r.1, u, b, r.2, c)) <$> ((Reductions.toCore E).host x P).via Tamper.widen :=
    (if_pos (h.imp_left (·.1))).trans ((congrArg _ ((if_pos (h.imp_left (·.2.1))).trans (congrArg _ (Hop.via_map ..)))).trans
      ((mm ..).trans (mm ..)))
  refine (congrArg (fun q => raise (_ <$> Prog.serve _ q _)) e).trans ((congrArg (fun q => raise (_ <$> q)) ((Common.serve_map ..).trans
    (congrArg _ (Tamper.serve_widen _ _ _ _ _ _ b' only s)))).trans ((congrArg raise ((mm ..).trans (mm ..))).trans ((raise_map ..).trans
      ((congrArg _ ((raise_serve ..).trans (congrArg (Prog.serve · _ s) (core_under caps engine up)))).trans ?_))))
  exact (mm (fun y => (y.1, (u, b, y.2.1, c), b', y.2.2)) ..).symm.trans ((congrArg _ (core_noted caps engine P x s)).trans (mm ..))
theorem core_run (P k K) (b : Halves) (p) : (Prog.serve (coreHost up) p ((some b, none, P, ⟨0, by simp⟩), none, fresh engine (k, K)) >>= fun y =>
      raise ((joined up).last y.1 y.2)) = (whole caps engine up (fun c : Choice => pure (b, c.centre))
        (fun c (d : Moves) => (·, K) <$> sample (Drift.move (c, d.2) k)) p).via (coreRoute P) := by
  have ora (u b b' c s z) : coreHost up (.inl (.inl (.ora z))) ((u, b, P, c), b', s) = (·, (u, b, P, c), b', s) <$>
      (call z).via (coreRoute P) := (core_live up P u b b' c s _ (.inr rfl)).trans ((congrArg _ (noting_ora ..)).trans (mm ..))
  exact run_whole caps engine up (coreRoute P) (l := fun a s => raise ((joined up).last a s)) _ _ _
    (fun c => ((none, none, P, c), none, fresh engine (k, K))) (fun c s => ((none, some true, P, c), some true, s))
    (by rintro ((z | _ | _) | _); exacts [ora .., rfl, rfl, rfl]) (by rintro _ (z | _ | _); exacts [ora .., rfl, rfl])
    (fun _ _ _ => core_live up _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ a s => (congrArg (fun q => raise (right q)) (id_map _)).trans
      (core_last caps engine up P a s)) p
theorem core_won (rho seed A k K) (a b : Halves) : lazy (laws (Fixed.dist engine.toEngine) Mid.dist)
    (Prog.serve (coreHost up) (B ⟨rho, k.T, seed, 0, 0⟩) ((some b, none, ⟨rho, seed, A, a.1, a.2⟩, ⟨0, by simp⟩), none, fresh engine (k, K)) >>=
      fun y => raise ((joined up).last y.1 y.2)) (fun _ => none) true =
    wonAt up B rho seed A k a fun c => .pure (b, fun d => (Drift.move (c.centre, d.2) k).map (·, K)) := by
  refine (congrArg (lazy _ · _ true) ((core_run ..).trans (Table.via_via ..).symm)).trans
    ((congrArg (· true) ((lazy_swapped ..).trans (lazy_cells ..).symm)).trans ?_)
  refine (whole_value _ (fun c : Choice => .pure (b, c.centre)) (fun c d => (Drift.move (c, d.2) k).map (·, K))
    (fun c f T => (avg_pure _ fun r => lazy _ (f r) T true).symm) fun c d f T => ?_).trans ?_
  · rw [bm, Table.lazy_sample, avg_map]; rfl
  · simp only [PMF.pure_map, wonAt]
theorem core_eq : Game.chance (tableFree .ideal up) ((toCore .ideal).run B) = (spread fun rho seed A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => wonAt up B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))).toReal := by
  rw [← chance_comp, chance_eq]
  refine congrArg _ (Eq.trans (b := avg (Two.Sign.holders engine) fun k => avg (unif GeneratorSeed) fun K =>
    avg (unif (Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R)) fun x => wonAt up B k.pk.rho x.1 k.pk.A k (x.2.1.1, x.2.2.1) fun c =>
      .pure ((x.2.1.2, x.2.2.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun K => (bind_true ..).trans
      (congrArg _ (funext fun x => core_won up B _ _ _ k K (x.2.1.1, x.2.2.1) (x.2.1.2, x.2.2.2)))))))
  refine (lazy_core engine _).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => ?_))))
  exact avg_holder engine rho A fun rho A k => avg (unif GeneratorSeed) fun K =>
    avg (unif (rowsSk.R × rowsSk.R)) fun r => avg (unif (rowsOk.R × rowsOk.R)) fun r' => wonAt up B rho seed A k (r.1, r'.1) fun c =>
      .pure ((r.2, r'.2), fun d => (Drift.move (c.centre, d.2) k).map (·, K))
/-- Uniform rows hide the payloads, and the seed is uniform, so Γ and the seed may be drawn at the change. -/
theorem upper_core : table up B (upper false) = Game.chance (tableFree .ideal up) ((toCore .ideal).run B) := by
  rw [core_eq, table]
  refine congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => Eq.symm ?_))
  simp only [Table.avg_prod (α := rowsSk.R), Table.avg_prod (α := rowsOk.R), Table.avg_comm (unif GeneratorSeed), won_avg]
  refine congrArg _ (funext fun a => (Table.avg_comm ..).trans (congrArg _ (funext fun a' => ?_)))
  rw [won_avg]
  refine value_congr _ fun c T q => ?_
  simp only [upper, half, Bool.false_eq_true, if_false, Table.avg_then, avg_map, avg_pure, avg_const, comp_def, settled]
  have shift (b' γ v) : (avg (unif rowsSk.R) fun u => after caps engine up T (q (u + payloadSk (0, v) k.s γ, b')) fun d =>
      .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))) = avg (unif rowsSk.R) fun u => after caps engine up T (q (u, b')) fun d =>
        .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v))) := mean_unif_congr (Equiv.addRight _) fun u =>
    after caps engine up T (q (u, b')) fun d => .pure (Tamper.shifted d ({ k with γ }, seedOf (0, v)))
  simp only [shift, Table.avg_comm _ (unif rowsSk.R), after_avg]
  refine congrArg _ (funext fun u => (Table.avg_comm ..).trans (congrArg _ (funext fun b' => (after_avg ..).trans ?_)))
  refine congrArg _ (funext fun d => ext_mean fun g => ?_)
  simp only [Drift.move, mean_bind, mean_map, mean_pure]
  refine (mean_comm ..).trans (congrArg _ (funext fun γ => Eq.symm ?_))
  refine (mean_map c.seeds (fun v => seedOf (0, v)) fun K => g (Tamper.shifted d ({ k with γ }, K))).symm.trans ?_
  rw [c.uniform]
  exact mean_unif_congr (Equiv.addRight d.1) fun K => g ({ k with γ := γ + d.2 }, K)
/-- The bound holds with no factor and no term for the seed. -/
theorem rows : Rows .ideal := fun up B => by
  have e : 0 ≤ Actual.proved.eK := (Two.Actual.premised caps _ _ _ _ ready).signs.2.2.2.2
  have c : 1 ≤ splitFactor := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have f : 0 ≤ table up B (upper false) := ENNReal.toReal_nonneg
  rw [sign_eq, advantage, advantage, opening_table, opening_table, circular_table, circular_table, ← upper_core, IdealKeygen.mixed_upper]
  refine le_trans ?_ (le_mul_of_one_le_left (add_nonneg f (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) e)) c)
  linarith [le_abs_self (table up B (mixed true) - table up B (upper true)), le_abs_self (table up B (upper true) - table up B (upper false))]
end Graupel.Turns.Keys.Strong.Uniform.Ideal
