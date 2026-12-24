import Graupel.Turns.Keys.Proof.Tokens.Costs
import Graupel.Turns.Keys.Strong.Proof.LowCounts
import Graupel.Turns.Keys.Strong.Proof.Tokens.Join
open Common.Hop Graupel.Proof
/-! # After key generation, the strong forms with tokens: the counts of the solvers -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays byMark)
open Graupel.Proof.Solver (oracles messages own_messages own_weaker)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Solver (Counted)
open Graupel.Tamper.Solver (below)
open WithTokens (tallied core_stepped core_sends inner_stepped)
variable {E : Evaluator} {F : Whole.Primitives E} {Z : Whole.Sizes} {o : Origin} (C : Finset Party) (r : Sign.Output) {α : Type}
  {P : Layer (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) α (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types)}
  {n : ℕ} (f : Front (S := Whole.scheme F Z) P n)
include f
theorem profile_carried : (carried F Z o C P r).Profile (isOracle o) (onBelow Tamper.ora) fun k => max (max (max k 1) 2) 1 :=
  let ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    (Pass.profile_comp f.profile (WithTokens.tallied_toWide F Z o C).1) a.1) b.1) c.1) d.1) e'.1) e.1
theorem profile_forging : (forging F Z o C P).Profile (isOracle o) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_carried C none f) (core_stepped o).1)
    (inner_stepped o).1.1) (forger_stepped o).1) fun k => by omega
variable {A : Caller F Z o α} {M : ℕ} (sends : Sends (isOracle o) A M)
include sends
theorem counted_carried : Counted (carried F Z o C P r) (isOracle o) (onBelow Tamper.ora) A 2 (10 ^ 7 * (M + 2) + 2 * n) := by
  obtain ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  have p := (((((((f.pays 2 9512408 1).comp
    ((WithTokens.tallied_toWide F Z o C).pays (d := 2) (d' := 2) (g := 84928) (k := 9512408) le_rfl le_rfl (by norm_num))).comp
    (a.pays (d := 2) (d' := 2) (g := 663) (k := 84928) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 266) (k := 663) le_rfl le_rfl (by norm_num))).comp
    (c.pays (d := 1) (d' := 1) (g := 135) (k := 266) le_rfl le_rfl (by norm_num))).comp
    (d.pays (d := 1) (d' := 1) (g := 2) (k := 135) le_rfl le_rfl (by norm_num))).comp
    (e'.pays (d := 1) (d' := 1) (g := 2) (k := 2) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 1) (k := 2) le_rfl le_rfl (by norm_num))
  exact ⟨⟨_, profile_carried C r f, rfl⟩, p.own sends (k := 10 ^ 7) (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_carried : (carried F Z o C P r).Own (isOracle o) (messages (onBelow Tamper.ora)) A (28672 * (M + 2) + 524) := by
  obtain ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  have := own_messages e.1 e.2.2.1 (own_messages e'.1 e'.2.2.1 (own_messages d.1 d.2.2.1 (own_messages c.1 c.2.2.1
    (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1 (own_messages (WithTokens.tallied_toWide F Z o C).1
      (WithTokens.tallied_toWide F Z o C).2.2.1 (f.told sends)))))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_tableless : Counted (tableless F Z o C P r) (isOracle o) Tamper.ora A 2 (10 ^ 7 * (M + 2) + 2 * n) ∧
    (tableless F Z o C P r).Own (isOracle o) (messages Tamper.ora) A (28672 * (M + 2) + 526) := by
  have told := told_carried C r f sends
  have two := below (counted_carried C r f sends) told (core_stepped o) rfl
  have told2 := own_messages (core_stepped o).1 (core_sends o) told
  simp only [zero_mul, add_zero, one_mul] at two told2
  exact ⟨two, told2⟩
theorem counted_fresh : Counted (freshBlocks F Z o C P r) (isOracle o) Tamper.ora A 2 (10 ^ 7 * (M + 2) + 2 * n) ∧
    (freshBlocks F Z o C P r).Own (isOracle o) (messages Tamper.ora) A (28672 * (M + 2) + 528) := by
  obtain ⟨two, told⟩ := counted_tableless C r f sends
  have three := below two told (inner_stepped o).1 rfl
  have told3 := own_messages (inner_stepped o).1.1 (inner_stepped o).2 told
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forging : ∃ k, k + 8 ≤ 2 ^ 24 * (M + 2) + 2 * n ∧ Counted (forging F Z o C P) (isOracle o) (fun _ => true) A 2 k :=
  ⟨_, by omega, below (counted_fresh C none f sends).1 (counted_fresh C none f sends).2 (forger_stepped o) rfl⟩
theorem counted_generating : ∃ k, k ≤ 2 ^ 24 * (M + 2) + 2 * n ∧ Counted (generating F Z o C P) (isOracle o) (fun _ => false) A 2 k :=
  ⟨_, by omega, below (counted_tableless C flag f sends).1 (counted_tableless C flag f sends).2 (blocks_stepped o _) rfl⟩
omit f sends
attribute [local irreducible] Law.Calls
theorem generating_asks (A : Caller F Z o α) : Asks ((generating F Z o C P).run A ()) (2 ^ 64) := by
  rw [run_generating]; exact blocks_asks o _ _
/-- The counts of the three reductions that play the whole game. -/
def Playing : Prop := ∀ (form : Form) (E : Evaluator) (F : Whole.Primitives E) Z o C n (A : Caller F Z o Listed) M,
  Sends (isOracle o) A M → let P := form.first F Z o n; let own := 2 ^ 24 * (M + 2) + 2 * form.calls * n
  (Counted (form.solver F Z o C n) (isOracle o) (fun _ => false) A 1 own ∧ ∀ a, Asks ((form.solver F Z o C n).run A a) 0) ∧
  (Counted (keyed F Z o C P) (isOracle o) (fun _ => false) A 1 own ∧ Asks ((keyed F Z o C P).run A ()) (2 ^ 13 * M)) ∧
  Counted (colliding F Z o C P) (isOracle o) (fun _ => false) A 1 own
variable (playing : Playing)
include playing
theorem costs_of : Costs := fun form E F Z o C A qH M n b => by
  have f := front (F := F) (Z := Z) (o := o) form n
  have sends : Sends (isOracle o) A M := fun x => (b x).2
  obtain ⟨⟨-, u⟩, ⟨-, v⟩, -⟩ := playing form E F Z o C n A M sends
  obtain ⟨k, lk, forger⟩ := counted_forging C f sends
  refine ⟨u, v, run_opening (A := A) ▸ opening_asks o _ _, run_circling (A := A) ▸ circular_asks o _ _, generating_asks C A,
    fun m => run_locking (A := A) m ▸ lock_asks _ m _, Standard.few ⟨k, by rw [mul_assoc]; exact lk, forger⟩
      (profile_forging C f) (fun x => (b x).1) (generating_asks C A), fun x => ?_⟩
  exact Law.calls_mono (calls_layer (k := 2) (profile_forging C f) (by decide) (own_weaker
    (by rintro (_ | _) _ <;> rfl) forger.2) (fun x => (b x).1) x) (by rw [mul_assoc]; omega)
theorem lifted_of : Lifted := fun form E F Z o C B q d h M n caps' sends => by
  have f := front (F := F) (Z := Z) (o := o) form n
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨⟨s, s'⟩, ⟨u, u'⟩, v⟩ := playing form E F Z o C n B.shadow M sends
  have one := counted_carried C flag f sends
  have told := told_carried C flag f sends
  obtain ⟨three, told3⟩ := counted_fresh C flag f sends
  have four := below three told3 (lock_stepped o (· = flag)).1 rfl
  have told4 := own_messages (lock_stepped o (· = flag)).1.1 (lock_stepped o (· = flag)).2 told3
  have a : Counted (opening F Z o C _) _ _ _ _ _ := below one told (opening_stepped o _) rfl
  have b : Counted (circling F Z o C _) _ _ _ _ _ := below one told (circular_stepped o _) rfl
  obtain ⟨_, lg, g⟩ := counted_generating C f sends
  have e (m) : Counted (locking F Z o C _ m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨_, lf, k⟩ := counted_forging C f sends
  intro P own Row
  have twice : own = 2 ^ 24 * (M + 2) + 2 * (form.calls * n) := by rw [← mul_assoc]
  refine ⟨⟨s.row caps' le_rfl s', u.row caps' le_rfl fun _ => u', v.row caps' le_rfl fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) fun _ => generating_asks C _,
    fun m => (e m).row caps' (by omega) ?_, k.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩,
    Standard.solved caps' ⟨_, by omega, k⟩ (profile_forging C f) ⟨_, by omega, g⟩ (generating_asks C _)⟩
  · rw [run_opening (A := B.shadow)]; exact fun _ => opening_asks o _ _
  · rw [run_circling (A := B.shadow)]; exact fun _ => circular_asks o _ _
  · rw [run_locking (A := B.shadow)]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forging C f) caps' (by decide)
end Graupel.Turns.Keys.Strong.Tokens
