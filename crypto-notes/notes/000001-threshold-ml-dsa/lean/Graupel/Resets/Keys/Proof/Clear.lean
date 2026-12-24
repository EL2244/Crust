import Graupel.Adaptive.Whole.Proof.MirrorOuterRare
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Proof.Clear
/-! # Graupel under copies, after influenced keys: from the test under the opening key to the test in the clear -/
noncomputable section
namespace Graupel.Resets.After.Reading
open Classical Finset Function Common Common.Hop Graupel.Proof
open Common (avg)
open Graupel.Adaptive.After (withParts)
open Graupel.Release (Sound reads_phase)
open Graupel.Tamper.Release (Opens Clear)
open Graupel.Proof.Text (map_then then_assoc pure_then fixed_sample)
open Graupel.Falls.Mirror (leaves_fixed pure_le)
open scoped ENNReal
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
attribute [local irreducible] Tamper.Short

/-- On keys for which the evaluator is right, an attempt that opens under the opening key passes in the clear. -/
theorem clear_of_opens {κ : Keys} (right : E.Right κ) {p : Secrets} (table : p.table = κ.table) {t rid view live}
    (now : Release.Run.Sound p (.told t rid view live : Run E)) {a k} (m : live a = some k) {v} (o : Opens κ p a k v) :
    Clear κ p a k v := fun α block => by
  obtain ⟨⟨-, -, passes⟩, good⟩ := now.2 a k m
  have test := right.test α a.position k.2.2 p.id (block ▸ passes) good
  unfold Opens at o
  rw [table, block] at o
  exact (reads_phase E κ test.1 (test.2 _)).1 o
/-- The evaluator is right after each change that leaves short errors. -/
def Fine (E : Evaluator) (κ : Keys) : Prop := ∀ d : Change, Short (d.moved κ) → E.Right (d.moved κ)
/-- The processes hold blocks that pass, and the evaluator is right for the keys, or will be after a change that passes. -/
structure Agree (s : Play E) : Prop where
  fresh : ∀ i, (s.world.dealt i).run = (fun _ => .idle) ∧ (s.world.dealt i).batch = fun _ => none
  passing : s.world.Passing s.world.dealt
  late : s.changed → s.chosen ∧ (Short s.κ → E.Right s.κ) ∧ ∀ i, (s.world.dealt i).secrets.table = s.κ.table
  middle : s.chosen → ¬ s.changed → Fine E s.κ
  early : ¬ s.chosen → ∀ c, ∀ y ∈ (S.draw c s.κ).support, Fine E (withParts s.κ y)
variable {S}
theorem Agree.step {s : Play E} (h : Agree S s) (g) (x) : ∀ r ∈ (fixed g (answering S F T N C call
    (fun p x (u : Unit) => (·, u) <$> primitives F p.keys x) x (s, ()))).support, Agree S r.2.1 := by
  rcases x with (x | d) | c <;> simp only [answering]
  · refine leaves_fixed g ?_
    split_ifs
    swap; · exact leaves_map _ fun _ => h
    have sound (i) : Sound (s.world.dealt i).secrets (s.world.dealt i) :=
      ⟨rfl, fun _ => by rw [(h.fresh i).1]; trivial, fun _ _ m => by rw [(h.fresh i).2] at m; cases m⟩
    refine Text.leaves_then (hosting_passing sound call _ x (s.world, ()) h.passing) fun r u => ?_
    have e : r.2.1.dealt = s.world.dealt := u.1
    exact ⟨e ▸ h.fresh, e ▸ u, e ▸ h.late, h.middle, h.early⟩
  · refine leaves_fixed g ?_
    show Agree S _
    split_ifs with c
    swap; · exact h
    exact ⟨h.fresh, ⟨rfl, nofun⟩, fun _ => ⟨c.1, h.middle c.1 c.2 d, fun _ => rfl⟩, fun _ u => (u rfl).elim, fun u => (u c.1).elim⟩
  · split_ifs with c'
    · exact leaves_fixed g h
    rw [fixed_map, fixed_sample]
    intro r m
    obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨h.fresh, h.passing, fun u => (c' (h.late u).1).elim, fun _ _ => h.early c' c y m', fun u => (u rfl).elim⟩
theorem Agree.passed {s : Play E} (h : Agree S s) (late : s.changed) (short : Short s.κ) (msg)
    (o : passed F C Opens s.κ s.world msg) : passed F C Clear s.κ s.world msg := by
  obtain ⟨-, right, table⟩ := h.late late
  obtain ⟨q, y, e, some, all⟩ := o
  refine ⟨q, y, e, some, fun j m => ?_⟩
  obtain ⟨p, mp, party, r, ans, e, me, run, input, t, rid, view, live, a, k, l, told, m, value, test, pads⟩ := all j m
  refine ⟨p, mp, party, r, ans, e, me, run, input, t, rid, view, live, a, k, l, told, m, value, ?_, pads⟩
  have own := (h.passing.2 p mp).1.secrets
  exact clear_of_opens (right short) (own ▸ table _) (own ▸ told ▸ (h.passing.2 p mp).2 e me) m test
end Graupel.Resets.After.Reading
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Proof Reading
open Graupel.Proof.Text (map_then then_assoc pure_then fixed_sample)
open Graupel.Falls.Mirror (pure_le)
attribute [local irreducible] Tamper.Short
theorem cleared : Cleared := fun S E F T N C A ε pos right => by
  let bad (κ : Keys) : Prop := ∃ c, ∃ y ∈ (S.draw c κ).support, ∃ d : Change,
    Short (d.moved (withParts κ y)) ∧ ¬ E.Right (d.moved (withParts κ y))
  have few : lazy Oracle.dist ((fun κ => decide (bad κ)) <$> keyGen) (fun _ => none) true ≤ .ofReal ε := by
    refine le_trans (le_of_eq ?_) right
    rw [lazy_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun _ => decide_eq_true_iff)
  rw [forge, forge, game, game, chance_on, chance_on, ← ENNReal.toReal_ofReal pos,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) ?_
  refine (lazy_le _ _ _ ((fun κ => decide (bad κ)) <$> keyGen) 1 0 fun g => ?_).trans
    (by rw [one_mul, add_zero]; exact add_le_add le_rfl few)
  simp only [play, opening, Tamper.dealer, via_self, map_then, then_assoc, pure_then, fixed_bind, fixed_sample, bind_true, one_mul,
    add_zero]
  rw [fixed_map, map_true, ← Hops.Tool.Hyb.avg_add]
  refine avg_le_avg fun κ _ => ?_
  by_cases u : bad κ
  · refine le_add_left ?_
    rw [decide_eq_true u]
    exact (avg_le_avg fun a _ => (avg_le_avg fun K _ => (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const ..).le).trans
      (avg_const ..).le).trans (avg_const ..).le
  refine le_add_right (avg_le_avg fun a _ => avg_le_avg fun K _ => ?_)
  rw [Out.avg_serve, Out.avg_serve]
  refine val_le_rel (fun s t => s = t ∧ Agree S s.1) ?_ ?_ _ _ _ ⟨rfl, fun _ => ⟨rfl, rfl⟩, ⟨rfl, nofun⟩, nofun, nofun,
    fun _ c y m d ok => by_contra fun v => u ⟨c, y, m, d, ok, v⟩⟩
  · rintro f s _ ⟨rfl, h⟩
    simp only [verdict, fixed_map, map_true]
    refine avg_le_avg fun ok _ => ?_
    rw [← avg_pure (decide _) indB, ← avg_pure (decide _) indB, avg_true, avg_true]
    exact pure_le fun v => ⟨v.1, v.2.1, v.2.2.1, fun o => v.2.2.2.1 (h.passed F C v.1 v.2.1 _ o), v.2.2.2.2⟩
  · rintro x s _ G G' ⟨rfl, h⟩ le
    exact avg_le_avg fun r m => le _ _ _ ⟨rfl, h.step F T N C g x r m⟩
end Graupel.Resets.After
