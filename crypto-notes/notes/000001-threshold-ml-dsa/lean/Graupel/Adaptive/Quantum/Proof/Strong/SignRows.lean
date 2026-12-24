import Graupel.Adaptive.Quantum.Proof.Strong.SignBase
open Common.Hop
/-! # With the record of picked points: the table becomes uniform at the price of the two plain problems -/
noncomputable section
namespace Graupel.Falls.Signer.Pointed
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Adaptive.Strong (next pointed)
open Graupel.Release (recorded_own)
open Graupel.Release.Marks (Points via_ending calls_beaten)
open Graupel.Proof.Two.Sign.Table (drawn_fed avg_holder)
open scoped ENNReal

section
variable {Q S : Type} {R : Q → Type} (C : Caps) (E : Engine) (B : Public E → Prog (Call Top Batch) (Reply C E) Output)
/-- The rules on the oracles of the game, on a written table, and once the table is gone. -/
abbrev signingKept := keeping C (Sign.signing C E) (fun k => real C E (fun z => call (Sum.inl (Sum.inl z))) k.1.D) (·.1.pk)
abbrev plantedKept (R : Q → Type) := keeping C (planted C E (R := R))
  (fun k => real C E (fun z => call (Sum.inr (Sum.inl (Sum.inl z)))) k.2.1.D) (·.2.1.pk)
abbrev coringKept := keeping C (Sign.coring C E) (fun k => real C E (fun z => call (Sum.inl z)) k.1.D) (·.1.pk)
/-- The signer on a table from below, with the record. -/
abbrev tabling (rows : Holder → Prog Q R (Rowed E)) := pointed (κ := Plant E × Holder × GeneratorSeed) (tabled C E true rows) id (·.2.1.pk)
  fun o (s : State ..) n => n.beaten ((planted C E s.1).hash s.2.1.2) s.1.2.1.pk o
/-- The run of the game after its first step. -/
def run (k : Holder × GeneratorSeed) (i : Public E) : Prog Top (Sign.Top.Ans E) Bool :=
  (B i).serve (signingKept C E) ((k, (Sign.Tries.start, ()), .start), .start) >>= fun y => ending (Sign.signing C E) (·.1.pk) y.1 y.2
/-- The chance of a win when the three cells are read from the written values. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed E) : ℝ≥0∞ := lazy (Sign.Top.dist E)
  ((run C E B (k, r.1) ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩).via (route ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)) (fun _ => none) true
/-- The chance of a win when the generator's seed and the rows have the law rows. -/
def table (rows : Holder → PMF (Rowed E)) : ℝ≥0∞ := avg (unif Key) fun rho => avg (unif Key) fun seed => avg (unif Mat) fun A =>
  avg (holder E rho A) fun k => avg (rows k) (won C E B rho seed A k)
theorem table_bind (p : PMF S) (rows : S → Holder → PMF (Rowed E)) :
    table C E B (fun k => p.bind (rows · k)) = avg p fun s => table C E B (rows s) := by
  simp only [table, Table.avg_then, Table.avg_comm p]
theorem table_le_one (rows : Holder → PMF (Rowed E)) : table C E B rows ≤ 1 := by
  have one {γ : Type} (p : PMF γ) {F : γ → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 :=
    (avg_le_avg fun a _ => h a).trans (avg_const p 1).le
  exact one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => PMF.coe_le_one _ _
theorem signed_eq : (signed C E).chance B = (table C E B (Two.Sign.Table.rowed E true true)).toReal := by
  rw [signed, chance_on, Hop.play, bind_map_left, Two.Sign.start]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Table.lazy_sample, table]
  refine congrArg _ (congrArg _ (funext fun rho => congrArg _ (funext fun seed => ?_)))
  rw [Table.lazy_call _ _ _ rfl]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
  refine Eq.trans (b := avg (unif E.main.R) fun a => avg (unif E.sub.R) fun a' => avg (holder E rho A) fun k =>
    avg E.main.secret fun x => avg E.sub.secret fun x' => avg (E.main.body a x (E.pay x k.s k.γ)) fun b =>
      avg (E.sub.body a' x' (E.fed x k x')) fun b' => won C E B rho seed A k (E.key x, (a, b), a', b'))
    (congrArg _ (funext fun a => ?_)) ?_
  · rw [Table.lazy_call _ _ _ (by simp [Table.put_ne])]
    refine congrArg _ (funext fun a' => ?_)
    simp only [Table.lazy_sample, won, ← lazy_cells]
    rfl
  · simp only [Two.Sign.Table.rowed, Rows.drawn, if_true, Table.avg_then, avg_map, comp_def]
    simp only [Table.avg_comm (unif E.sub.R), Table.avg_comm (unif E.main.R) (holder E rho A), Table.avg_comm (unif E.main.R)
      E.main.secret, Table.avg_comm (unif E.main.R) E.sub.secret, Table.avg_comm E.main.secret E.sub.secret]
theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed E))
    (law : S → Holder → PMF (Rowed E)) (h : ∀ s k (f : Rowed E → Prog Top (Sign.Top.Ans E) Bool),
      lazy (Sign.Top.dist E) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Sign.Top.dist E) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (tabling C E rows).run B ()) =
      (table C E B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  have once (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) :
      ((B i).serve (plantedKept C E R) (((P, k), (Sign.Tries.start, ()), .start), .start) >>= fun y =>
        ending (planted C E) (·.2.1.pk) y.1 y.2).via (Table.tell (answer s)) = (run C E B k i).via (route P) := by
    refine (congrArg _ (Table.run_via (fun z => (route P z).via fun z => call (R := Two R (Sign.Top.Ans E)) (Sum.inr z))
      (h := signingKept C E) (l := ending (Sign.signing C E) (·.1.pk)) (h' := plantedKept C E R) (l' := ending (planted C E) (·.2.1.pk))
      (fun s : State (Holder × GeneratorSeed) E.Block Unit × Points => (((P, s.1.1), s.1.2), s.2))
      (fun x s => ?_) (fun a s => by simp only [ending, via_ending, planted_eq]) (B i) ((k, (Sign.Tries.start, ()), .start), .start))).trans ?_
    · simp only [signingKept, plantedKept, keeping]
      rw [Hop.via_map, via_hosting]
      simp only [hosting, planted_eq, Functor.map_map, routed_real, Table.via_call, route]
    simp only [Table.via_via, Table.via_call, Table.tell, Table.via_self]
    rfl
  show lazy (Sign.Top.dist E) (Prog.via (R := Two R (Sign.Top.Ans E)) (Table.tell (answer s)) (((fun y => (y.1, y.2, Points.start)) <$>
    (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder E t.1 t.2.2) >>= fun k =>
      (rows k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public E),
        ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant E), k, r.1), ((Sign.Tries.start : Tries E.Block), ()), Strings.start))) >>= fun y =>
          (B y.1).serve (plantedKept C E R) y.2 >>= fun y => ending (planted C E) (·.2.1.pk) y.1 y.2)) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hop.via_bind, Table.via_sample, Table.via_via,
    Table.via_call, Table.lazy_sample, table, Table.avg_prod, Table.tell, h]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => congrArg _
    (funext fun k => congrArg _ (funext fun r => ?_)))))
  rw [won, ← once, Hop.via_bind]
theorem key_le {e : ℝ≥0∞} (h : ∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + e) :
    table C E B (Two.Sign.Table.rowed E false false) ≤ table C E B (fun _ => (unif GeneratorSeed).bind (Table.beside E)) + e := by
  have := avg_le_of_sets h fun K => table_le_one C E B fun _ => Table.beside E K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [Two.Sign.Table.rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, Table.beside]
theorem core_kept (P : Plant E) (x : Call Top Batch) (s : State (Holder × GeneratorSeed) E.Block Unit × Points) :
    Law.nest (toCore C E).host (Hop.under (Sign.Fixed.Ans E) (coringKept C E)) x (P, s) =
      (fun y => (y.1, P, y.2)) <$> (signingKept C E x s).via fun z => (route P z).via (swapped E) := by
  have pass (x : Call Mid Batch) : (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two (MidReply C) (Sign.Fixed.Ans E)) (.inl x)
      fun v => .ret (v, P)).serve (Hop.under (Sign.Fixed.Ans E) (coringKept C E)) s =
      (fun r => (r.1, P, r.2)) <$> (coringKept C E x s).via fun z => call (Sum.inr z) := by
    show _ <$> (second (coringKept C E x s) >>= fun r => pure ((r.1, P), r.2)) = _
    rw [second, _root_.map_bind]
    rfl
  simp only [signingKept, keeping]
  rw [Hop.via_map, via_hosting]
  rcases x with (z | z) | x | x | x
  · rfl
  · simp only [hosting_ora, noting, coring_eq]
    rcases z with z | z | z <;> simp only [Law.nest, toCore, Code.serve, Sign.real, route, Plant.read] <;> split_ifs <;> rfl
  all_goals
    refine (pass _).trans ?_
    simp only [coringKept, keeping]
    rw [Hop.via_map, via_hosting]
    simp only [hosting, serve, coring_eq, second_eq, routed_real, Table.via_call, next_round]
    rfl
theorem core_eq : (core C E).chance ((toCore C E).run B) =
    (table C E B fun _ => (unif GeneratorSeed).bind (Table.beside E)).toReal := by
  have once (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) := congrArg (lazy (laws (Sign.Fixed.dist E) Sign.Mid.dist) · (fun _ => none))
    (Table.run_via (fun z => (route P z).via (swapped E)) (h := signingKept C E) (l := ending (Sign.signing C E) (·.1.pk))
      (h' := Law.nest (toCore C E).host (Hop.under (Sign.Fixed.Ans E) (coringKept C E)))
      (l' := fun a s => second (ending (coring C E) (·.1.pk) a s.2))
      (fun s : State (Holder × GeneratorSeed) E.Block Unit × Points => (P, s)) (core_kept C E P)
      (fun a s => by rw [second, via_ending, via_ending, coring_eq, second_eq]; rfl) (B i) ((k, (Sign.Tries.start, ()), .start), .start))
  simp only [← Table.via_via, lazy_swapped] at once
  rw [core, comp_on, chance_on]
  show (lazy (laws (Sign.Fixed.dist E) Sign.Mid.dist) (sample (holders E) >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) >>= fun x =>
      (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩).serve
        (Law.nest (toCore C E).host (Hop.under (Sign.Fixed.Ans E) (coringKept C E)))
        (⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, ((k, K), (Sign.Tries.start, ()), .start), .start) >>= fun y =>
          second (ending (coring C E) (·.1.pk) y.1 y.2.2)) (fun _ => none) true).toReal = _
  simp only [Table.lazy_sample, once, holders, Table.avg_then, Table.avg_prod (α := Key),
    Table.avg_prod (α := E.main.R × E.main.R), table, Table.beside, avg_map, comp_def]
  refine congrArg _ (congrArg _ (funext fun rho => ?_))
  rw [Table.avg_comm (unif Key)]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.avg_comm (unif Key)]
  refine Eq.trans ?_ (avg_holder E rho A fun rho A k => avg (unif Key) fun seed => avg (unif GeneratorSeed) fun K =>
    avg (unif _) fun r => avg (unif _) fun r' => won C E B rho seed A k (K, r, r'))
  exact congrArg _ (funext fun k => Table.avg_comm ..)
theorem tabling_sends (rows : Holder → Prog Q R (Rowed E)) (one : ∀ k, Law.Calls (fun _ => true) (rows k) 1) :
    Sends (fun _ => false) ((tabling C E rows).run B) 1 := by
  have b := planted_counts (R := R) C E (onBelow fun _ => !false) 0 fun _ => le_rfl
  have round (D stage x s) : Law.Calls (onBelow fun _ => !false) ((real C E (R := Two R (Sign.Top.Ans E))
      (fun z => call (Sum.inr (Sum.inl (Sum.inl z)))) D).serve stage x s) 0 := by
    refine calls_real E (fun z => ?_) ..; exact ⟨le_rfl, fun _ => trivial⟩
  refine (Hops.tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (pointed_profile (tabled_profile C E true rows))).2.1 B _ ?_
  refine recorded_own (L := tabled C E true rows) (fun _ => 0) (fun i => Law.spends_of_calls (n := 1 * 1) ?_ le_rfl
      fun _ _ _ => Nat.zero_le _) (fun x s k hx _ => Law.spends_of_calls (k := 0) ?_ k.zero_le fun _ m _ => m.zero_le)
    (fun o s n => calls_beaten (d := 0) n _ ((b s.1).hash _) o) B
  · exact Sign.drawn fun _ => Sign.drawn fun k => calls_le (m := 0) (calls_via (k := 1) (one k) fun _ => calls_one _) (fun _ => trivial) le_rfl
  · rcases x with _ | x | x | x
    · exact (hx rfl).elim
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.more x) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 ((b s.1).serve s.1.2.1.pk (.use (.moment x)) nofun s.2.1))
    · exact Law.calls_map.2 (Law.calls_map.2 (round ..))
end

open Graupel.Seed
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable (B : Caller)
theorem opening_asks : Asks (Adaptive.Strong.toOpening.run B ()) 1 := by
  refine tabling_sends caps engine B _ ?_ ()
  exact fun _ _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩
theorem circular_asks : Asks (Adaptive.Strong.toCircular.run B ()) 1 := by
  refine tabling_sends caps engine B _ ?_ ()
  exact fun _ _ _ => ⟨le_rfl, fun _ _ _ => trivial⟩
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) :
    (openingLwe b).chance (fun _ => Adaptive.Strong.toOpening.run B ()) = (table caps engine B (Two.Sign.Table.rowed engine true b)).toReal := by
  refine (capped_chance _ _ (opening_asks B)).trans ((asked_tabled caps engine B _ _ _ (fun ok k => rowsSk.secret.bind fun x =>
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
theorem circular_table (b : Bool) : (circular b).chance (fun _ => Adaptive.Strong.toCircular.run B ()) =
    (table caps engine B fun k => summed.bind (seeded b · k)).toReal := by
  refine (capped_chance _ _ (circular_asks B)).trans ((asked_tabled caps engine B _ _ _ (fun S k => seedRest.bind fun v =>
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
    (table caps engine B fun k => p.bind (seeded b · k)).toReal ≤
      c * (table caps engine B fun k => p'.bind (seeded b · k)).toReal := by
  rw [← ENNReal.toReal_ofReal c0, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..))) ?_
  rw [table_bind, table_bind]
  exact mean_law_le h _
omit B in
theorem rows : Rows := fun L B P => by
  have fin (rows) : table caps engine B rows ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (table_le_one ..)
  have real := table_ratio B (by positivity) ratio.1 true
  have ideal := table_ratio B (by positivity) ratio.2 false
  have seed := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.ofReal_ne_top⟩) (key_le caps engine B P.one)
  rw [ENNReal.toReal_add (fin _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal P.signs.2.2.2.2, ← core_eq] at seed
  rw [← rowed_eq] at real ideal
  rw [signed_eq, tableless, advantage, advantage, opening_table, opening_table, circular_table, circular_table, splitFactor]
  have a := le_abs_self ((table caps engine B (Two.Sign.Table.rowed engine true true)).toReal - (table caps engine B (Two.Sign.Table.rowed engine true false)).toReal)
  have b := le_abs_self ((table caps engine B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine B fun k => summed.bind (seeded false · k)).toReal)
  have a0 := abs_nonneg
    ((table caps engine B (Two.Sign.Table.rowed engine true true)).toReal - (table caps engine B (Two.Sign.Table.rowed engine true false)).toReal)
  have b0 := abs_nonneg ((table caps engine B fun k => summed.bind (seeded true · k)).toReal -
    (table caps engine B fun k => summed.bind (seeded false · k)).toReal)
  have c : (1 : ℝ) ≤ 1 + 1 / 2 ^ 126 := le_add_of_nonneg_right (by positivity)
  generalize (1 + 1 / 2 ^ 126 : ℝ) = c' at *
  nlinarith [mul_le_mul_of_nonneg_left ideal (zero_le_one.trans c), mul_le_mul_of_nonneg_left seed (sq_nonneg c'),
    mul_le_mul_of_nonneg_left b (zero_le_one.trans c), mul_nonneg a0 (sub_nonneg.2 (one_le_pow₀ (n := 2) c)),
    mul_nonneg b0 (mul_nonneg (zero_le_one.trans c) (sub_nonneg.2 c))]
end Graupel.Falls.Signer.Pointed
