import Graupel.Proof.IdealKeygen.Draws
import Graupel.Proof.Strong.Release.SignRows
import Graupel.Proof.Tamper.Rows
import Graupel.Proof.Tamper.Strong.RowCounts
open Common.Hop
/-! # Graupel after a tampered key generation: the table becomes uniform, with the record of picked points -/
noncomputable section
namespace Graupel.Tamper.Strong
namespace Uniform
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (rowed drawn_fed avg_holder)
open Graupel.Release.Marks (noting noting_eq ending tabling Points core_noted via_ending)
open scoped ENNReal

section
variable {Q S D : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine) (mv : D → Holder × GeneratorSeed → Holder × GeneratorSeed)
  (B : Public E → Prog (Sign.Call Top Sign.Batch ⊕ D) (Named (Sign.Reply E) D) Sign.Output)
/-- The run of the game after its first step. -/
def signed (k : Holder × GeneratorSeed) (i : Public E) : Prog Top (Top.Ans E) Bool :=
  (B i).serve (hostL (noting C (Sign.signing C E) (·.1.pk)) Sign.Call.isOra any fun d s => ((mv d s.1.1, s.1.2), s.2))
    (none, (k, Tries.start, ()), .start) >>= fun y =>
      lastL (ending (Sign.signing C E) (·.1.pk)) y.1 y.2
/-- The chance of a win when the three cells are read from the written values. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed E) : ℝ≥0∞ := lazy (Top.dist E)
  ((signed C E mv B (k, r.1) ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩).via (route ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)) (fun _ => none) true
/-- The chance of a win when the generator's seed and the rows have the law rows. -/
def table (rows : Holder → PMF (Rowed E)) : ℝ≥0∞ := avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A =>
  avg (holder E rho A) fun k => avg (rows k) (won C E mv B rho seed A k)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF (Rowed E)) :
    table C E mv B (fun k => p.bind (rows · k)) = avg p fun s => table C E mv B (rows s) := by
  simp only [table, Table.avg_then, Table.avg_comm p]
theorem table_le_one (rows : Holder → PMF (Rowed E)) : table C E mv B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _
theorem sign_eq : Game.chance (Tamper.late (Graupel.Release.Marks.sign C E) Sign.Call.isOra any false
    fun d s => pure (true, (mv d s.1.1, s.1.2), s.2)) B = (table C E mv B (rowed E true true)).toReal := by
  refine (Tamper.late_on (mv := fun d s => ((mv d s.1.1, s.1.2), s.2))).trans ?_
  rw [lateOn, chance_on, Hop.play, bind_map_left, bind_map_left, Two.Sign.start]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Table.lazy_sample, table]
  refine congrArg _ (congrArg _ (funext fun rho => congrArg _ (funext fun seed => ?_)))
  rw [Table.lazy_call _ _ _ rfl]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
  refine Eq.trans (b := avg (unif E.main.R) fun a => avg (unif E.sub.R) fun a' => avg (holder E rho A) fun k =>
    avg E.main.secret fun x => avg E.sub.secret fun x' => avg (E.main.body a x (E.pay x k.s k.γ)) fun b =>
      avg (E.sub.body a' x' (E.fed x k x')) fun b' => won C E mv B rho seed A k (E.key x, (a, b), a', b'))
    (congrArg _ (funext fun a => ?_)) ?_
  · rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [Table.lazy_sample, won, ← lazy_cells]
    rfl
  · simp only [rowed, Rows.drawn, if_true, Table.avg_then, avg_map, comp_def]
    simp only [Table.avg_comm (unif E.sub.R), Table.avg_comm (unif E.main.R) (holder E rho A), Table.avg_comm (unif E.main.R)
      E.main.secret, Table.avg_comm (unif E.main.R) E.sub.secret, Table.avg_comm E.main.secret E.sub.secret]
theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed E))
    (law : S → Holder → PMF (Rowed E)) (h : ∀ s k (f : Rowed E → Prog Top (Top.Ans E) Bool),
      lazy (Top.dist E) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist E) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (Tamper.late (tabling C E rows) Sign.Call.isOra any false
      fun d s => pure (true, ((s.1.1.1, mv d s.1.1.2), s.1.2), s.2)).run B ()) = (table C E mv B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind, Layer.run, Tamper.host_late (tabling C E rows) false fun d s => (((s.1.1.1, mv d s.1.1.2), s.1.2), s.2)]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) :
      ((B i).serve (hostL (noting C (planted C E (R := R)) (·.2.1.pk)) Sign.Call.isOra any
        fun d s => (((s.1.1.1, mv d s.1.1.2), s.1.2), s.2)) (none, ((P, k), Tries.start, ()), .start) >>= fun y =>
          lastL (ending (planted C E) (·.2.1.pk)) y.1 y.2).via (Table.tell (answer s)) =
        (signed C E mv B k i).via (route P) := by
    refine (congrArg _ (run_late_via (fun z => (route P z).via fun z => call (R := Two R (Top.Ans E)) (Sum.inr z))
      (h := noting C (Sign.signing C E) (·.1.pk)) (l := ending (Sign.signing C E) (·.1.pk))
      (h' := noting C (planted C E) (·.2.1.pk)) (l' := ending (planted C E) (·.2.1.pk))
      (m := fun d s => ((mv d s.1.1, s.1.2), s.2)) (fun s : Table.State E × Points => (((P, s.1.1), s.1.2), s.2))
      (fun x s => by simp only [noting_eq, Hop.via_map, via_code, planted_eq, Functor.map_map])
      (fun a s => by simp only [ending, via_ending, planted_eq]) (fun _ _ => rfl) (B i) ((k, Tries.start, ()), .start))).trans ?_
    simp only [Table.via_via, Table.via_call, Table.tell, Table.via_self]
    rfl
  show lazy (Top.dist E) (Prog.via (R := Two R (Top.Ans E)) (Table.tell (answer s)) (((fun y => (y.1, none, y.2)) <$> (fun y => (y.1, y.2, Points.start)) <$>
    (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder E t.1 t.2.2) >>= fun k =>
      (rows k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public E),
        ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant E), k, r.1), (Tries.start : Tries E.Block), ()))) >>= fun y =>
          (B y.1).serve (hostL (noting C (planted C E) (·.2.1.pk)) Sign.Call.isOra any
            fun d s => (((s.1.1.1, mv d s.1.1.2), s.1.2), s.2)) y.2 >>= fun y =>
              lastL (ending (planted C E) (·.2.1.pk)) y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hop.via_bind, Table.via_sample, Table.via_via,
    Table.via_call, Table.lazy_sample, table, Table.avg_prod, Table.tell, h]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => congrArg _
    (funext fun k => congrArg _ (funext fun r => ?_)))))
  rw [won, ← run, Hop.via_bind]
theorem key_le {e : ℝ≥0∞} (h : ∀ X, Graupel.chance (E.main.secret.map E.key) X ≤ Graupel.chance (unif GeneratorSeed) X + e) :
    table C E mv B (rowed E false false) ≤ table C E mv B (fun _ => (unif GeneratorSeed).bind (Table.beside E)) + e := by
  have := avg_le_of_sets h fun K => table_le_one C E mv B fun _ => Table.beside E K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, Table.beside]
end

section
variable (C : Caps) (E : Two.Sign.Engine)
  (B : Public E → Prog (Sign.Call Top Sign.Batch ⊕ GeneratorSeed × Near) (Named (Sign.Reply E) (GeneratorSeed × Near)) Sign.Output)
theorem core_eq : Game.chance (Tamper.late (Graupel.Release.Marks.core C E) Sign.Call.isOra any false
      fun (d : Near) s => pure (true, ((d.move s.1.1.1, s.1.1.2), s.1.2), s.2))
    ((passing (Reductions.toCore E.toEngine) Sign.Call.isOra any none Prod.snd fun _ s => pure s).run B) =
      (table C E seedless B fun _ => (unif GeneratorSeed).bind (Table.beside E)).toReal := by
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) := congrArg (lazy (laws (Fixed.dist E) Mid.dist) · (fun _ => none))
    (run_late_via (fun z => (route P z).via (swapped E)) (h := noting C (Sign.signing C E) (·.1.pk))
      (l := ending (Sign.signing C E) (·.1.pk)) (h' := Law.nest (Reductions.toCore E.toEngine).host (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk))))
      (l' := fun a s => second (ending (coring C E) (·.1.pk) a s.2)) (o := Sign.Call.isOra) (no := any)
      (m := fun d s => ((seedless d s.1.1, s.1.2), s.2)) (m' := fun d s => (s.1, ((d.2.move s.2.1.1.1, s.2.1.1.2), s.2.1.2), s.2.2))
      (fun s : Table.State E × Points => (P, s)) (core_noted C E P) (fun a s => by rw [second, via_ending, via_ending, coring_eq, second_eq]; rfl)
      (fun _ _ => rfl) (B i) ((k, Tries.start, ()), .start))
  simp only [← Table.via_via, lazy_swapped] at run
  refine (Tamper.pass_late (Reductions.toCore E.toEngine) (Solver.shaped_profile (core_shaped _).1) (fun _ _ => trivial) Prod.snd
    (fun _ s => s) fun (d : Near) (s : Table.State E × Points) => (((d.move s.1.1.1, s.1.1.2), s.1.2), s.2)).trans ?_
  rw [Tamper.joint, lateOn, chance_on]
  show (lazy (laws (Fixed.dist E) Mid.dist) (sample (Two.Sign.holders E) >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) >>= fun x =>
      (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩).serve (hostL (Law.nest (Reductions.toCore E.toEngine).host (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk)))) Sign.Call.isOra
        any fun d s => (s.1, ((d.2.move s.2.1.1.1, s.2.1.1.2), s.2.1.2), s.2.2))
        (none, ⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, ((k, K), Tries.start, ()), .start) >>= fun y =>
          lastL (fun a s => second (ending (coring C E) (·.1.pk) a s.2)) y.1 y.2) (fun _ => none) true).toReal = _
  simp only [Table.lazy_sample, run, Two.Sign.holders, Table.avg_then, Table.avg_prod (α := Key),
    Table.avg_prod (α := E.main.R × E.main.R), table, Table.beside, avg_map, comp_def]
  refine congrArg _ (congrArg _ (funext fun rho => ?_))
  rw [Table.avg_comm (unif Key)]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.avg_comm (unif Key)]
  refine Eq.trans ?_ (avg_holder E rho A fun rho A k => avg (unif Key) fun seed => avg (unif GeneratorSeed) fun K =>
    avg (unif _) fun r => avg (unif _) fun r' => won C E seedless B rho seed A k (K, r, r'))
  exact congrArg _ (funext fun k => Table.avg_comm ..)
/-- No answer before the change reads the seed, so a uniform seed stays uniform after its move. -/
theorem seed_gone (rho seed A k r) : (avg (unif GeneratorSeed) fun K => won C E shifted B rho seed A k (K, r)) =
    avg (unif GeneratorSeed) fun K => won C E seedless B rho seed A k (K, r) := by
  have := @Up.Sums.top_countable E
  simp only [won, ← lazy_cells, ← Table.lazy_sample]
  generalize cells _ = T, (⟨rho, k.T, seed, r.1.2, r.2.2⟩ : Public E) = i
  have same (g : (z : Top) → z.Ans E) : fixed g (sample (unif GeneratorSeed) >>= fun K => signed C E shifted B (k, K) i) true =
      fixed g (sample (unif GeneratorSeed) >>= fun K => signed C E seedless B (k, K) i) true := by
    let a : (x : Sign.Call Top Sign.Batch) → Sign.Reply E x := fun | .ora z => g z | x => any x
    have e (mv : GeneratorSeed × Near → Holder × GeneratorSeed → Holder × GeneratorSeed) (K) := fixed_late (h := noting C (Sign.signing C E) (·.1.pk)) (o := Sign.Call.isOra) (no := any)
      (l := ending (Sign.signing C E) (·.1.pk)) (mv := fun d s => ((mv d s.1.1, s.1.2), s.2)) g (a := a)
      (s := (((k, K), Tries.start, ()), .start)) (fun x hx => by cases x <;> first | rfl | cases hx)
      (fun x hx => by cases x <;> first | rfl | exact (hx rfl).elim) (B i)
    have whole (mv) : fixed g (sample (unif GeneratorSeed) >>= fun K => signed C E mv B (k, K) i) true = _ :=
      (bind_true ..).trans ((congrArg _ (funext (e mv))).trans (upto_avg ..))
    rw [whole, whole]
    refine congrArg (upto a · (B i)) (funext₂ fun d q => ?_)
    exact mean_unif_congr (Equiv.addRight d.1) fun K => fixed g (q.serve (noting C (Sign.signing C E) (·.1.pk))
      (((d.2.move k, K), Tries.start, ()), .start) >>= fun r =>
        ending (Sign.signing C E) (·.1.pk) r.1 r.2) true
  have le (p p' : Prog Top (Top.Ans E) Bool) (u : ∀ g, fixed g p true = fixed g p' true) :
      lazy (Top.dist E) (p.via (fromTable T)) (fun _ => none) true ≤ lazy (Top.dist E) (p'.via (fromTable T)) (fun _ => none) true := by
    have v (g) (p : Prog Top (Top.Ans E) Bool) : fixed g (p.via (fromTable T)) = fixed (fun z => (T z).getD (g z)) p :=
      Labels.fixed_via (fun z => by unfold fromTable; cases T z <;> rfl) p
    simpa [lazy_pure] using lazy_le _ _ _ (pure false) 1 0 fun g => by rw [v, v, u, one_mul, add_zero]; exact le_self_add
  have := le_antisymm (le _ _ same) (le _ _ fun g => (same g).symm)
  simpa only [lazy_fromTable, Option.or_none] using this
theorem table_seedless : table C E shifted B (fun _ => (unif GeneratorSeed).bind (Table.beside E)) =
    table C E seedless B fun _ => (unif GeneratorSeed).bind (Table.beside E) := by
  simp only [table, Table.beside, Table.avg_then, avg_map, comp_def, Table.avg_comm (unif GeneratorSeed), seed_gone]
end

/-- A change whose draw is sure sets the state without a draw. -/
theorem chance_sure {I Q α D β : Type} {R : Q → Type} (Γ : Game I R α) (o no) (μ : D → Γ.σ → PMF β) (b : D → Γ.σ → β)
    (sure : ∀ d s, μ d s = .pure (b d s)) (put : β → Γ.σ → Γ.σ) (A) :
    Game.chance (late Γ o no false fun d s => (fun k => (true, put k s)) <$> sample (μ d s)) A =
      Game.chance (late Γ o no false fun d s => pure (true, put (b d s) s)) A := by
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Common.Alike.fixed_eq ?_ _)
  refine ((Common.Alike.bind_right _ fun y => (Common.Alike.serve_host _ (fun x s => ?_) _).bind_left _).serve_left ..).fmap _
  rcases x with x | d
  · exact .refl _
  · obtain ⟨_ | c, s⟩ := s
    · refine (congrArg (fun q => Common.Alike (.draw q _) _) (sure d s)).mpr ?_
      exact .sure (b d s) fun k => .ret ((), some true, put k s)
    · exact .refl _
theorem free_eq (B) : Game.chance (tableFree moving) B = Game.chance (late (Graupel.Release.Marks.core caps engine) Sign.Call.isOra
    any false fun (d : Near) s => pure (true, ((d.move s.1.1.1, s.1.1.2), s.1.2), s.2)) B :=
  chance_sure (Graupel.Release.Marks.core caps engine) _ _ (fun d s => turned moving d s.1.1.1) (fun d s => Near.move d s.1.1.1)
    (fun _ _ => PMF.pure_map ..) (fun k s => (((k, s.1.1.2), s.1.2), s.2)) B

open Graupel.Seed
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable (B : Public engine.toEngine → Prog (Sign.Call Top Sign.Batch ⊕ GeneratorSeed × Near)
  (Named (Sign.Reply engine.toEngine) (GeneratorSeed × Near)) Sign.Output)
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) :
    (openingLwe b).chance (fun _ => toOpening.run B ()) = (table caps engine shifted B (rowed engine true b)).toReal := by
  refine (capped_chance _ _ (opening_asks B)).trans ((asked_tabled caps engine shifted B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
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
theorem circular_table (b : Bool) : (circular b).chance (fun _ => toCircular.run B ()) =
    (table caps engine shifted B fun k => summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (circular_asks B)).trans ((asked_tabled caps engine shifted B _ _ _ (fun S k => seedRest.bind fun v =>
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
    (table caps engine shifted B fun k => p.bind (seeded b · k)).toReal ≤
      c * (table caps engine shifted B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _
theorem _root_.Graupel.Tamper.Strong.rows : Rows := fun B => by
  have P := Two.Actual.premised caps _ _ _ _ ready
  have fin (rows) : table caps engine shifted B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio B (by positivity) ratio.1 true
  have ideal := table_ratio B (by positivity) ratio.2 false
  have seed := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (key_le caps engine shifted B P.one)
  have free : Game.chance (tableFree moving) (toCore.run B) = _ := (free_eq _).trans (core_eq caps engine B)
  have top : sign.chance B = _ := sign_eq caps engine shifted B
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal P.signs.2.2.2.2, table_seedless, ← free] at seed
  rw [← rowed_eq] at real ideal
  rw [top, advantage, advantage, opening_table, opening_table, circular_table, circular_table, splitFactor]
  have a := le_abs_self ((table caps engine shifted B (rowed engine true true)).toReal -
    (table caps engine shifted B (rowed engine true false)).toReal)
  have b := le_abs_self ((table caps engine shifted B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine shifted B fun k => summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg ((table caps engine shifted B (rowed engine true true)).toReal -
    (table caps engine shifted B (rowed engine true false)).toReal)
  have b0 := abs_nonneg ((table caps engine shifted B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine shifted B fun k => summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Uniform
end Graupel.Tamper.Strong
