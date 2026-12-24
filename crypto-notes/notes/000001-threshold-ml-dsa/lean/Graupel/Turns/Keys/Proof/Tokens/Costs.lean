import Graupel.Turns.Keys.Proof.Tokens.Join
open Common.Hop Graupel.Proof
/-! # After key generation, Graupel with tokens: the counts of the solvers -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Whole (Pays Tallied byMark)
open Graupel.Proof.Solver (oracles messages own_messages own_weaker)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Solver (Counted)
open Graupel.Tamper (Stepped ora)
open Graupel.Tamper.Solver (below)
section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {c : ℕ → ℕ} {w s q m : ℕ} {A : I → Prog Q R α}
theorem under_stepped (h : Stepped L o o' c w) (two : c 2 < 2 * 2) (a : (∀ i, Law.Calls o (A i) q) ∧ Sends o A m) (i) :
    Law.Calls o' (L.run A i) (q + w * (m + 2)) :=
  let ⟨p, _, st⟩ := h
  calls_layer p two (own_weaker (by rintro (_ | _) u; exacts [u, rfl]) ((Pass.owns _ _ _ _ _ _ _ _ L o _ A m a.2).1 _ _ st)) a.1 i
theorem sent_stepped {Inv} (h : Stepped L o o' c w) (st : L.Steps o (messages o') Inv s) (a : Sends o A m) :
    Sends o' (L.run A) (s * (m + 2)) := Pass.sends_layer h.1 ((Pass.owns _ _ _ _ _ _ _ _ L o _ A m a).1 _ _ st)
end
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) (r : Sign.Output)
theorem profile_carried : (carried F Z o C r).Profile (isOracle o) (onBelow ora) fun k => max (max (max k 1) 2) 1 :=
  let ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp
    (tallied_toWide F Z o C).1 a.1) b.1) c.1) d.1) e'.1) e.1
theorem profile_forging : (forging F Z o C).Profile (isOracle o) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_carried F Z o C none) (core_stepped o).1)
    (inner_stepped o).1.1) (forger_stepped o).1) fun k => by omega
variable {A : Forger F Z o} {M : ℕ} (sends : Sends (isOracle o) A M)
include sends
theorem counted_carried : Counted (carried F Z o C r) (isOracle o) (onBelow ora) A 2 (10 ^ 7 * (M + 2)) := by
  obtain ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  have p := (((((((tallied_toWide F Z o C).pays (d := 2) (d' := 2) (g := 84928) (k := 9512408) le_rfl le_rfl (by norm_num)).comp
    (a.pays (d := 2) (d' := 2) (g := 663) (k := 84928) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 266) (k := 663) le_rfl le_rfl (by norm_num))).comp
    (c.pays (d := 1) (d' := 1) (g := 135) (k := 266) le_rfl le_rfl (by norm_num))).comp
    (d.pays (d := 1) (d' := 1) (g := 2) (k := 135) le_rfl le_rfl (by norm_num))).comp
    (e'.pays (d := 1) (d' := 1) (g := 2) (k := 2) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 1) (k := 2) le_rfl le_rfl (by norm_num))
  exact ⟨⟨_, profile_carried F Z o C r, rfl⟩, p.own sends (k := 10 ^ 7) (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_carried : (carried F Z o C r).Own (isOracle o) (messages (onBelow ora)) A (28672 * (M + 2) + 524) := by
  obtain ⟨a, b, c, d, e', e⟩ := tallied F Z o C r
  have := own_messages e.1 e.2.2.1 (own_messages e'.1 e'.2.2.1 (own_messages d.1 d.2.2.1 (own_messages c.1 c.2.2.1
    (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
      ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide F Z o C).2.2.1))))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_tableless : Counted (tableless F Z o C r) (isOracle o) ora A 2 (10 ^ 7 * (M + 2)) ∧
    (tableless F Z o C r).Own (isOracle o) (messages ora) A (28672 * (M + 2) + 526) := by
  have told := told_carried F Z o C r sends
  have two := below (counted_carried F Z o C r sends) told (core_stepped o) rfl
  have told2 := own_messages (core_stepped o).1 (core_sends o) told
  simp only [zero_mul, add_zero, one_mul] at two told2
  exact ⟨two, told2⟩
theorem counted_fresh : Counted (freshBlocks F Z o C r) (isOracle o) ora A 2 (10 ^ 7 * (M + 2)) ∧
    (freshBlocks F Z o C r).Own (isOracle o) (messages ora) A (28672 * (M + 2) + 528) := by
  obtain ⟨two, told⟩ := counted_tableless F Z o C r sends
  have three := below two told (inner_stepped o).1 rfl
  have told3 := own_messages (inner_stepped o).1.1 (inner_stepped o).2 told
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forging : ∃ n, n + 8 ≤ 2 ^ 24 * (M + 2) ∧ Counted (forging F Z o C) (isOracle o) (fun _ => true) A 2 n :=
  ⟨_, by omega, below (counted_fresh F Z o C none sends).1 (counted_fresh F Z o C none sends).2 (forger_stepped o) rfl⟩
theorem counted_generating : ∃ n, n ≤ 2 ^ 24 * (M + 2) ∧ Counted (generating F Z o C) (isOracle o) (fun _ => false) A 2 n :=
  ⟨_, by omega, below (counted_tableless F Z o C flag sends).1 (counted_tableless F Z o C flag sends).2 (blocks_stepped o) rfl⟩
omit sends
attribute [local irreducible] Law.Calls
theorem generating_asks (A : Forger F Z o) : Asks ((generating F Z o C).run A ()) (2 ^ 64) := by
  rw [run_generating]; exact blocks_asks o _
theorem costs : Costs := fun E F Z o C A qH M b => by
  refine ⟨run_opening (A := A) ▸ opening_asks o _, run_circling (A := A) ▸ circular_asks o _, generating_asks F Z o C A,
    fun m => run_locking (A := A) m ▸ lock_asks _ m _, fun x => ?_, Standard.few (counted_forging F Z o C fun x => (b x).2)
      (profile_forging F Z o C) (fun x => (b x).1) (generating_asks F Z o C A)⟩
  have one := Whole.under (counts_toWide F Z o C) (by decide) ⟨fun i => (b i).1, fun i => (b i).2⟩
  have three := (Whole.under (counts_toHanded F Z o C) (by decide) (Whole.under (counts_control F Z o C) (by decide) one)).1
  have five := Whole.under (counts_toSign E Z o C) (by decide) (Whole.under (counts_toHeld E Z o C) (by decide) ⟨three, light F Z o C one.2⟩)
  have six := Whole.under (counts_toTokens o none) (by decide) (Whole.under (counts_ownMasks o) (by decide) five)
  have seven := And.intro (under_stepped (core_stepped o) (by decide) six) (sent_stepped (core_stepped o) (core_sends o) six.2)
  have eight := And.intro (under_stepped (inner_stepped o).1 (by decide) seven)
    (sent_stepped (inner_stepped o).1 (inner_stepped o).2 seven.2)
  rw [run_forging]
  exact Law.calls_mono (under_stepped (forger_stepped o) (by decide) eight x) (by omega)
/-- The counts of the two reductions that play the whole game. -/
def Playing : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C (A : Forger F Z o) M, Sends (isOracle o) A M →
  Counted (toPairPrf F Z o C (Whole.Pass.clean F Z)) (isOracle o) (fun _ => false) A 1 (2 ^ 14 * (M + 2)) ∧
  Asks ((toPairPrf F Z o C (Whole.Pass.clean F Z)).run A ()) (2 ^ 13 * M) ∧
  Counted (toCollision F Z o C) (isOracle o) (fun _ => false) A 1 (2 ^ 15 * (M + 2))
theorem lifted_of (playing : Playing) : Lifted := fun E F Z o C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨u, u', v⟩ := playing E F Z o C B.shadow M sends
  have one := counted_carried F Z o C flag sends
  have told := told_carried F Z o C flag sends
  obtain ⟨three, told3⟩ := counted_fresh F Z o C flag sends
  have four := below three told3 (lock_stepped o).1 rfl
  have told4 := own_messages (lock_stepped o).1.1 (lock_stepped o).2 told3
  have a : Counted (opening F Z o C) _ _ _ _ _ := below one told (opening_stepped o) rfl
  have b : Counted (circling F Z o C) _ _ _ _ _ := below one told (circular_stepped o) rfl
  obtain ⟨_, lg, g⟩ := counted_generating F Z o C sends
  have e (m) : Counted (locking F Z o C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨_, lf, f⟩ := counted_forging F Z o C sends
  refine ⟨⟨u.row caps' (by omega) fun _ => u', v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) fun _ => generating_asks F Z o C _,
    fun m => (e m).row caps' (by omega) ?_, f.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩,
    Standard.solved caps' ⟨_, lf, f⟩ (profile_forging F Z o C) ⟨_, lg, g⟩ (generating_asks F Z o C _)⟩
  · rw [run_opening (A := B.shadow)]; exact fun _ => opening_asks o _
  · rw [run_circling (A := B.shadow)]; exact fun _ => circular_asks o _
  · rw [run_locking (A := B.shadow)]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forging F Z o C) caps' (by decide)
end Graupel.Turns.Keys.WithTokens
