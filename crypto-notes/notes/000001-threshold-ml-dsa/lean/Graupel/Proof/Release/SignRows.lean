import Graupel.Proof.Release.Counts
import Graupel.Proof.Release.SignBase
import Graupel.Proof.TwoSignTableAll
open Common.Hop
/-! # Graupel: the table becomes uniform at the price of the two plain problems, for the count at a true release -/
noncomputable section
namespace Graupel.Release
open Classical Function Common Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool Graupel.Proof.Sign
  Graupel.Proof.Sign.Table
open Graupel (Key)
open Graupel.Reductions (toCore tabled)
open Graupel.Proof.Two.Sign (holder)
open Graupel.Proof.Two.Sign.Table (rowed drawn_fed avg_holder)
open scoped ENNReal

section
variable {Q S : Type} {R : Q → Type} (C : Caps) (E : Two.Sign.Engine) (B : Caller E)
/-- The run of the game after its first step. -/
def signed (k : Holder × GeneratorSeed) (i : Public E) : Prog Top (Top.Ans E) Bool :=
  (B i).serve (noting C (Sign.signing C E) (·.1.pk)) ((k, Tries.start, ()), .start) >>= fun y =>
    (Sign.signing C E y.2.1.1).forges y.2.1.1.1.pk y.1 (read y.2)
/-- The chance of a win when the three cells are read from the written values. -/
def won (rho seed : Key) (A : Mat) (k : Holder) (r : Rowed E) : ℝ≥0∞ := lazy (Top.dist E)
  ((signed C E B (k, r.1) ⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩).via (route ⟨rho, seed, A, r.2.1.1, r.2.2.1⟩)) (fun _ => none) true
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
theorem sign_eq : (sign C E).chance B = (table C E B (rowed E true true)).toReal := by
  rw [sign, chance_on, Hop.play, bind_map_left, Two.Sign.start]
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
  · simp only [rowed, Rows.drawn, if_true, Table.avg_then, avg_map, comp_def]
    simp only [Table.avg_comm (unif E.sub.R), Table.avg_comm (unif E.main.R) (holder E rho A), Table.avg_comm (unif E.main.R)
      E.main.secret, Table.avg_comm (unif E.main.R) E.sub.secret, Table.avg_comm E.main.secret E.sub.secret]
theorem asked_tabled (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) (rows : Holder → Prog Q R (Rowed E))
    (law : S → Holder → PMF (Rowed E)) (h : ∀ s k (f : Rowed E → Prog Top (Top.Ans E) Bool),
      lazy (Top.dist E) (((rows k).via fun x => sample (answer s x)) >>= f) (fun _ => none) true =
        avg (law s k) fun r => lazy (Top.dist E) (f r) (fun _ => none) true) :
    (Sign.asked secret answer).chance (fun _ => (noted (tabled C E rows) id id).run B ()) =
      (table C E B fun k => secret.bind (law · k)).toReal := by
  rw [table_bind]
  refine (asked_aside ..).trans (congrArg _ (congrArg _ (funext fun s => ?_)))
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) :
      ((B i).serve (noting C (planted C E (R := R)) (·.2.1.pk)) (((P, k), Tries.start, ()), .start) >>= fun y =>
        (planted C E y.2.1.1).forges y.2.1.1.2.1.pk y.1 (read y.2)).via (Table.tell (answer s)) = (signed C E B k i).via (route P) := by
    refine (congrArg _ (Table.run_via (fun z => (route P z).via fun z => call (R := Two R (Top.Ans E)) (Sum.inr z))
      (h := noting C (Sign.signing C E) (·.1.pk)) (l := fun o s => (Sign.signing C E s.1.1).forges s.1.1.1.pk o (read s))
      (h' := noting C (planted C E) (·.2.1.pk)) (l' := fun o s => (planted C E s.1.1).forges s.1.1.2.1.pk o (read s))
      (fun s : Table.State E × Freed => (((P, s.1.1), s.1.2), s.2))
      (fun x s => by simp only [noting_eq, Hop.via_map, via_code, planted_eq, Functor.map_map])
      (fun a s => by simp only [via_forges, planted_eq]; rfl) (B i) ((k, Tries.start, ()), .start))).trans ?_
    simp only [Table.via_via, Table.via_call, Table.tell, Table.via_self]
    rfl
  show lazy (Top.dist E) (Prog.via (R := Two R (Top.Ans E)) (Table.tell (answer s)) (((fun y => (y.1, y.2, Freed.start)) <$>
    (sample (unif (Key × Key × Mat)) >>= fun t => sample (holder E t.1 t.2.2) >>= fun k =>
      (rows k).via (fun x => call (Sum.inl x)) >>= fun r => pure ((⟨t.1, k.T, t.2.1, r.2.1.2, r.2.2.2⟩ : Public E),
        ((⟨t.1, t.2.1, t.2.2, r.2.1.1, r.2.2.1⟩ : Plant E), k, r.1), (Tries.start : Tries E.Block), ()))) >>= fun y =>
          (B y.1).serve (noting C (planted C E) (·.2.1.pk)) y.2 >>= fun y =>
            (planted C E y.2.1.1).forges y.2.1.1.2.1.pk y.1 (read y.2))) (fun _ => none) true = _
  simp only [bind_map_left, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Hop.via_bind, Table.via_sample, Table.via_via,
    Table.via_call, Table.lazy_sample, table, Table.avg_prod, Table.tell, h]
  refine congrArg _ (funext fun rho => congrArg _ (funext fun seed => congrArg _ (funext fun A => congrArg _
    (funext fun k => congrArg _ (funext fun r => ?_)))))
  rw [won, ← run, Hop.via_bind]
theorem key_le {e : ℝ≥0∞} (h : ∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + e) :
    table C E B (rowed E false false) ≤ table C E B (fun _ => (unif GeneratorSeed).bind (Table.beside E)) + e := by
  have := avg_le_of_sets h fun K => table_le_one C E B fun _ => Table.beside E K
  rw [← table_bind, ← table_bind] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) this
  simp only [rowed, Rows.drawn, Bool.false_eq_true, if_false, PMF.bind_const, PMF.bind_map, comp_def, Table.beside]
theorem core_noted (P : Plant E) (x : Sign.Call Top Sign.Batch) (s : Table.State E × Freed) :
    Law.nest (toCore E).host (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk))) x (P, s) =
      (fun y => (y.1, P, y.2)) <$> (noting C (Sign.signing C E) (·.1.pk) x s).via fun z => (route P z).via (swapped E) := by
  have pass (x : Sign.Call Mid Sign.Batch) : (fun r => (r.1.1, r.1.2, r.2)) <$> (Prog.ask (R := Two MidReply (Fixed.Ans E)) (.inl x)
      fun v => .ret (v, P)).serve (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk))) s =
      (fun r => (r.1, P, (s.1.1, r.2), s.2.next s.1.2.1 r.2.1 x)) <$>
        (routed (fun z => call (Sum.inr z)) (coring C E s.1.1)).serve C s.1.1.1.pk x s.1.2 := by
    show _ <$> (second (noting C (coring C E) (·.1.pk) x s) >>= fun r => pure ((r.1, P), r.2)) = _
    rw [second, noting_eq, Hop.via_map, via_code, bind_map_left, _root_.map_bind]
    rfl
  simp only [noting_eq, Hop.via_map, via_code, coring_eq, Functor.map_map]
  rcases x with (z | z) | x | x | x
  · rfl
  · rcases z with z | z | z <;> simp only [Law.nest, toCore, Code.serve, Sign.real, route, Plant.read] <;> split_ifs <;> rfl
  all_goals exact (pass _).trans (by rw [second_eq]; rfl)
theorem core_eq : (core C E).chance ((toCore E).run B) =
    (table C E B fun _ => (unif GeneratorSeed).bind (Table.beside E)).toReal := by
  have run (P : Plant E) (k : Holder × GeneratorSeed) (i : Public E) := congrArg (lazy (laws (Fixed.dist E) Mid.dist) · (fun _ => none))
    (Table.run_via (fun z => (route P z).via (swapped E)) (h := noting C (Sign.signing C E) (·.1.pk))
      (l := fun o s => (Sign.signing C E s.1.1).forges s.1.1.1.pk o (read s))
      (h' := Law.nest (toCore E).host (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk))))
      (l' := fun a s => second ((coring C E s.2.1.1).forges s.2.1.1.1.pk a (read s.2)))
      (fun s : Table.State E × Freed => (P, s)) (core_noted C E P) (fun a s => by rw [second, via_forges, via_forges, coring_eq, second_eq]; rfl) (B i)
      ((k, Tries.start, ()), .start))
  simp only [← Table.via_via, lazy_swapped] at run
  rw [core, comp_on, chance_on]
  show (lazy (laws (Fixed.dist E) Mid.dist) (sample (Two.Sign.holders E) >>= fun k => sample (unif GeneratorSeed) >>= fun K =>
    sample (unif (Key × (E.main.R × E.main.R) × E.sub.R × E.sub.R)) >>= fun x =>
      (B ⟨k.pk.rho, k.T, x.1, x.2.1.2, x.2.2.2⟩).serve
        (Law.nest (toCore E).host (Hop.under (Fixed.Ans E) (noting C (coring C E) (·.1.pk))))
        (⟨k.pk.rho, x.1, k.pk.A, x.2.1.1, x.2.2.1⟩, ((k, K), Tries.start, ()), .start) >>= fun y =>
          second ((coring C E y.2.2.1.1).forges y.2.2.1.1.1.pk y.1 (read y.2.2))) (fun _ => none) true).toReal = _
  simp only [Table.lazy_sample, run, Two.Sign.holders, Table.avg_then, Table.avg_prod (α := Key),
    Table.avg_prod (α := E.main.R × E.main.R), table, Table.beside, avg_map, comp_def]
  refine congrArg _ (congrArg _ (funext fun rho => ?_))
  rw [Table.avg_comm (unif Key)]
  refine congrArg _ (funext fun A => ?_)
  rw [Table.avg_comm (unif Key)]
  refine Eq.trans ?_ (avg_holder E rho A fun rho A k => avg (unif Key) fun seed => avg (unif GeneratorSeed) fun K =>
    avg (unif _) fun r => avg (unif _) fun r' => won C E B rho seed A k (K, r, r'))
  exact congrArg _ (funext fun k => Table.avg_comm ..)
end

open Graupel.Seed
attribute [local irreducible] rowsUnderSk rowsUnderOk
variable (B : Two.Sign.Caller engine)
/-- The reduction to ring-LWE under the opening key is exact. -/
theorem opening_table (b : Bool) :
    (openingLwe b).chance (fun _ => toOpening.run B ()) = (table caps engine B (rowed engine true b)).toReal := by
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
theorem circular_table (b : Bool) : (circular b).chance (fun _ => toCircular.run B ()) =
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
theorem rows : Rows := fun L B P => by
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
end Graupel.Release
