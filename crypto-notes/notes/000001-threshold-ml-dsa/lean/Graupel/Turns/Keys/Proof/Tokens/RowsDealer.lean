import Graupel.Turns.Keys.Proof.Tokens.RowsStages
open Common.Hop
/-! # After a tampered dealer, Graupel with tokens: the table becomes uniform, and the move of the seed drops out -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Uniform.Dealer
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (rowed drawn_fed avg_holder)
open Graupel.Tamper (Named Near any mm bm)
open Graupel.IdealKeygen (Late Both Next drop early_congr noting_ora inside spread spread_avg moved_now planted_step told lazy_core coreRoute)
open Graupel.Release (Freed core_noted)
open Graupel.Seed
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk

/-! ## The layer showing -/
/-- The caller p under the layer showing, from the state s. -/
def shown (s : showing.σ) (p : Both engine Moves Unit Halves) (T : Tab showing.V := fun _ => none) :
    Prog _ (Named (Sign.Reply engine.toEngine) Moves) Sign.Output :=
  Prod.fst <$> (p.serve showing.host s >>= fun r => showing.last r.1 r.2).serve (keeps showing.ν) T
theorem shown_after (p T) : shown (none, ()) p T = drop (fun _ => none) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih => rcases y with x | c; exacts [congrArg (Prog.ask x) (funext ih), ih _]
theorem whole_shown (b : Halves) (m : Next Moves) (p) : whole caps engine (fun _ => pure (b, m)) (fun m d => sample (m d)) p =
    middle caps engine (fun d => sample (m d)) (shown (some b, ()) p) := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih =>
    rcases y with ((z | _ | _) | d) | c
    exacts [congrArg (Prog.ask z) (funext ih), ih _, ih _, ih _, congrArg _ (shown_after ..).symm]
theorem value_shown (T p) (b : Halves) (m : Next Moves) :
    value caps engine T p (fun _ => .pure (b, m)) = after caps engine T (shown (some b, ()) p) m :=
  (early_congr _ (fun _ _ _ => (Table.lazy_sample ..).trans (avg_pure ..)) p T).trans (congrArg (lazy _ · T true) (whole_shown ..))

/-! ## The chance of a win for a law of the rows -/
variable (B : Public engine.toEngine → Late engine Moves)
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed engine) : ℝ≥0∞ := after caps engine (cells ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)
  (B ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩) fun d => .pure (Tamper.shifted d (k, r.1))
/-- The chance of a win when the generator's seed and the rows have the law rows. -/
def table (rows : Holder → PMF (Rowed engine)) : ℝ≥0∞ := spread fun rho seed A k => avg (rows k) (won B rho seed A k)
theorem table_bind {S : Type} (p : PMF S) (rows : S → Holder → PMF (Rowed engine)) :
    table B (fun k => p.bind (rows · k)) = avg p fun s => table B (rows s) := by
  simp only [table, spread_avg, Table.avg_then]
theorem table_le_one (rows : Holder → PMF (Rowed engine)) : table B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _
/-- The game against a caller is the game of one change against this caller under the layer showing. -/
theorem sign_eq (B) : Game.chance (sign .dealer) B = (table (showing.run B) (rowed engine true true)).toReal := by
  refine (sign_value ..).trans (congrArg _ (congrArg _ (funext₂ fun rho seed => funext₂ fun A k => ?_)))
  refine Eq.trans (b := avg (unif rowsSk.R) fun a => avg (unif rowsOk.R) fun a' => avg rowsSk.secret fun x => avg rowsOk.secret fun x' =>
    avg (rowsSk.body a x (engine.pay x k.s k.γ)) fun b => avg (rowsOk.body a' x' (engine.fed x k x')) fun b' =>
      won (showing.run B) rho seed A k (engine.key x, (a, b), a', b')) ?_ ?_
  · iterate 6 refine congrArg _ (funext fun _ => ?_)
    refine (congrArg _ (funext fun c => ?_)).trans (value_shown ..)
    exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)
  simp only [rowed, Rows.drawn, if_true, Table.avg_then, avg_map, comp_def]
  simp only [Table.avg_comm (unif rowsOk.R), Table.avg_comm (unif rowsSk.R) rowsSk.secret, Table.avg_comm (unif rowsSk.R) rowsOk.secret,
    Table.avg_comm rowsSk.secret rowsOk.secret]
  rfl
theorem asked_tabled {Q S : Type} {R : Q → Type} (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed engine))
    (law : S → Holder → PMF (Rowed engine)) (h : ∀ s k (f : _ → Code engine Bool),
      lazy (Top.dist engine.toEngine) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist engine.toEngine) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (Tamper.late (Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine rows) id id)
      Sign.Call.isOra any false fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)).run B ()) =
      (table B fun k => secret.bind (law · k)).toReal := by
  let L := Tamper.late (Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine rows) id id)
    Sign.Call.isOra any false fun d s => pure (true, ((s.1.1.1, Tamper.shifted d s.1.1.2), s.1.2), s.2)
  have run (P : Plant engine.toEngine) (k s q) : (Prog.serve L.host q (none, ((P, k), .start, ()), .start) >>= fun y =>
      L.last y.1 y.2).via (Table.tell (answer s)) = (middle caps engine (fun d => pure (Tamper.shifted d k)) q).via (route P) :=
    (congrArg _ (run_late caps engine (Graupel.Release.noted (Sign.Tokens.Listed.tabled caps engine rows) id id) (inside engine P)
      (fun s => (((P, s.1.1), s.1.2), s.2)) (planted_step caps engine P) (planted_last caps engine P) Tamper.shifted (fun _ _ => rfl) k q)).trans (told ..)
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  show lazy (Top.dist engine.toEngine) (Prog.via (R := Two R (Top.Ans engine.toEngine)) (Table.tell (answer s))
    (((fun y => (y.1, none, y.2)) <$> (fun y => (y.1, y.2, Freed.start)) <$>
    (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder engine t.1 t.2.2) >>= fun k =>
      (rows k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public engine.toEngine),
        ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant engine.toEngine), k, r.1), Tries.start, ()))) >>= fun y =>
          (B y.1).serve L.host y.2 >>= fun y => L.last y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine (bind_true ..).trans ?_
  simp only [table, spread, Table.avg_prod]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A =>
    (bind_true ..).trans (congrArg _ (funext fun k => ?_)))))
  refine (congrArg (lazy _ · _ true) (Hop.via_bind _ (Prog.via (R' := Two R _) (fun x => call (Sum.inl x)) (rows k)) _)).trans ?_
  simp only [Table.via_via, Table.via_call, Table.tell]
  refine (h ..).trans (congrArg _ (funext fun r => ?_))
  exact (congrArg (lazy _ · _ true) (run ..)).trans ((congrArg (· true) (lazy_cells ..).symm).trans (middle_after _ _ (moved_now _)))
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) :
    (Graupel.openingLwe b).chance (fun _ => dealtOpening.run B ()) = (table B (rowed engine true b)).toReal := by
  refine (capped_chance _ _ (dealtOpening_asks B)).trans ((asked_tabled B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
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
theorem circular_table (b : Bool) : (Graupel.circular b).chance (fun _ => dealtCircular.run B ()) =
    (table B fun k => summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (dealtCircular_asks B)).trans ((asked_tabled B _ _ _ (fun S k => seedRest.bind fun v =>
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
    (table B fun k => p.bind (seeded b · k)).toReal ≤ c * (table B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _
theorem key_le {e : ℝ≥0∞}
    (h : ∀ X, Graupel.chance (engine.main.secret.map engine.key) X ≤ Graupel.chance (unif GeneratorSeed) X + e) :
    table B (rowed engine false false) ≤ table B (fun _ => (unif GeneratorSeed).bind (Table.beside engine)) + e := by
  have := avg_le_of_sets h fun K => table_le_one B fun _ => Table.beside engine K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, Table.beside]

/-! ## The game with no table -/
abbrev nested := (Reductions.toCore engine.toEngine).comp (Whole.Pass.core caps engine)
abbrev joined := Tamper.late nested Sign.Call.isOra any false fun (d : Moves) s =>
  (fun k => (true, s.1, ((k, s.2.1.1.2), s.2.1.2), s.2.2)) <$> sample (move .dealer d.2 s.2.1.1.1)
theorem core_step (P x s) : raise (nested.host x (P, s)) = (fun y => (y.1, P, y.2)) <$> (signer caps engine x s).via (coreRoute P) := by
  have under : (fun y t => raise ((Whole.Pass.core caps engine).inner (Fixed.Ans engine.toEngine) y t)) =
      Hop.under _ (Graupel.Release.noting caps (coring caps engine.toEngine) (·.1.pk)) := by
    funext y t; rcases y with x | z
    exacts [raise_right _, rfl]
  exact (raise_map ..).trans ((congrArg _ ((raise_serve ..).trans (congrArg (Prog.serve · _ s) under))).trans (core_noted caps engine P x s))
theorem core_won (rho seed A k K) (a b : Halves) : lazy (laws (Fixed.dist engine.toEngine) Mid.dist)
    (Prog.serve (fun x s => raise (joined.host x s)) (B ⟨rho, k.T, seed, b.1, b.2⟩) (none, ⟨rho, seed, A, a.1, a.2⟩, fresh engine (k, K)) >>=
      fun y => raise (joined.last y.1 y.2)) (fun _ => none) true =
    after caps engine (cells ⟨rho, seed, A, a.1, a.2⟩) (B ⟨rho, k.T, seed, b.1, b.2⟩) fun d => .pure (d.2.move k, K) := by
  have run (P q) := run_middle caps engine (coreRoute P) (h := fun x s => raise (joined.host x s)) (l := fun a s => raise (joined.last a s))
    (fun d : Moves => (·, K) <$> sample (move .dealer d.2 k)) (none, P, fresh engine (k, K)) (fun s => (some true, P, s))
    (by
      rintro (z | _ | _)
      exacts [(raise_map ..).trans ((congrArg _ ((core_step ..).trans ((congrArg _ (noting_ora ..)).trans (mm ..)))).trans (mm ..)), rfl, rfl])
    (fun _ _ => (raise_map ..).trans ((congrArg _ (core_step ..)).trans (mm ..))) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun a s => (congrArg raise (id_map _)).trans ((raise_right _).trans (core_last caps engine P a s))) q
  refine (congrArg (lazy _ · _ true) ((run ..).trans (Table.via_via ..).symm)).trans
    ((congrArg (· true) ((lazy_swapped ..).trans (lazy_cells ..).symm)).trans (middle_after _ _ fun d f T => ?_))
  rw [bm, Table.lazy_sample, avg_pure]; exact avg_pure ..
/-- No answer before the change reads the seed, so a uniform seed stays uniform after its move. -/
theorem core_eq : Game.chance (tableFree .dealer) (Tamper.toCore.run B) =
    (table B fun _ => (unif GeneratorSeed).bind (Table.beside engine)).toReal := by
  refine (congrArg (fun p : Unit → Closed Bool => odds (p ())) (Tamper.run_passing _ _ _ _ _ _ _ _
    (Solver.shaped_profile (core_shaped _).1) (fun _ _ => trivial) _ _ _ B)).trans ((chance_eq joined B).trans ?_)
  refine congrArg _ (Eq.trans (b := avg (Two.Sign.holders engine) fun k => avg (unif GeneratorSeed) fun K =>
    avg (unif (Key × (rowsSk.R × rowsSk.R) × rowsOk.R × rowsOk.R)) fun x => after caps engine
      (cells ⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩) (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩) fun d => .pure (d.2.move k, K)) ?_ ?_)
  · exact (bind_true ..).trans (congrArg _ (funext fun k => (bind_true ..).trans (congrArg _ (funext fun K => (bind_true ..).trans
      (congrArg _ (funext fun x => core_won B _ _ _ k K (x.2.1.1, x.2.2.1) (x.2.1.2, x.2.2.2)))))))
  refine (lazy_core engine _).trans (congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => ?_))))
  refine (avg_holder engine rho A fun rho A k => avg (unif GeneratorSeed) fun K => avg (unif (rowsSk.R × rowsSk.R)) fun r =>
    avg (unif (rowsOk.R × rowsOk.R)) fun r' => after caps engine (cells ⟨rho, seed, A, r.1, r'.1⟩) (B ⟨rho, k.T, seed, r.2, r'.2⟩)
      fun d => .pure (d.2.move k, K)).trans (congrArg _ (funext fun k => ?_))
  simp only [won, Table.beside, Table.avg_then, avg_map, comp_def, Table.avg_comm (unif GeneratorSeed), after_avg]
  refine congrArg _ (funext fun r => congrArg _ (funext fun r' => congrArg _ (funext fun d => ext_mean fun g => ?_)))
  simp only [mean_bind, mean_pure]
  exact (mean_unif_congr (Equiv.addRight d.1) fun K => g (d.2.move k, K)).symm
theorem rows : Rows .dealer := fun A => by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have top := sign_eq A
  have free : Game.chance (tableFree .dealer) ((toCore .dealer).run A) = _ := (congrArg _ (composes ..)).trans (core_eq _)
  have one : (toOpening .dealer).run A = dealtOpening.run (showing.run A) := composes ..
  have two : (toCircular .dealer).run A = dealtCircular.run (showing.run A) := composes ..
  generalize showing.run A = B at *
  have fin (rows) : table B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio B (by positivity) ratio.1 true
  have ideal := table_ratio B (by positivity) ratio.2 false
  have seed := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (key_le B P.one)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal P.signs.2.2.2.2, ← free] at seed
  rw [← rowed_eq] at real ideal
  rw [top, one, two, openingLwe, circular, advantage, advantage, opening_table, opening_table, circular_table, circular_table, splitFactor]
  have a := le_abs_self ((table B (rowed engine true true)).toReal - (table B (rowed engine true false)).toReal)
  have b := le_abs_self ((table B fun k => summed.bind (seeded true · k)).toReal - (table B fun k => summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg ((table B (rowed engine true true)).toReal - (table B (rowed engine true false)).toReal)
  have b0 := abs_nonneg ((table B fun k => summed.bind (seeded true · k)).toReal - (table B fun k => summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Graupel.Turns.Keys.WithTokens.Uniform.Dealer
