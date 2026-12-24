import Graupel.Adaptive.Quantum.Proof.Strong.All
import Graupel.Adaptive.Quantum.Statement.SeededStandard
/-! # A dealer on seeds under adaptive corruption: standard problems in the bounds -/
noncomputable section
namespace Graupel.Adaptive.Seeds
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof
open Common (Layer Sends)
open Graupel.Adaptive.Steady (small_cell small_place)
open Graupel.Adaptive.Steady.Seeds (counted opened calls_opened)
open Graupel.Solver (Counted)
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls in
theorem ends_of {I Q α : Type} {R : Q → Type} {o : Q → Bool} {B : Quantum.Attacker I (Q ⊕ Expand) (Two R Expand.Ans) α} {q d h n own : ℕ} {f g}
    (caps : B.Caps (Sum.elim o fun _ => true) 1 q d h) (room : n + 8 ≤ own) (p : Layer.Profile f o (fun _ => true) (max · 2))
    (u : Counted f o (fun _ => true) (fun i => opened (B.shadow i)) 2 n) (v : Counted g o (fun _ => false) (fun i => opened (B.shadow i)) 2 n)
    (blocks : Asks (g.run (unseeded B.shadow) ()) (2 ^ 64)) (sf : KeySeed.Small f.V) (sg : KeySeed.Small g.V) : Ends B q d (own + 2 * h) f g :=
  have run := KeySeed.below (privately_run B.shadow) g ()
  ⟨Standard.solved caps ⟨n, room, counted one_le_two u⟩
      (profile_mono (Pass.profile_comp (KeySeed.profile o) p) fun k => by show max (max k 2) 1 ≤ max k 2; omega)
      ⟨n, by omega, counted one_le_two v⟩ ((run.calls_iff _).2 blocks),
    KeySeed.further (fun i => KeySeed.below (privately_run B.shadow) f i) run (small_box.two sf) (small_box.two sg)⟩
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)
theorem rises {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) (A : Adversary F T N) (rel) {ε : ℝ} (e : 0 ≤ ε) (q d h M) :
    Steady.limit F T N A rel ε q d h M ≤ plain x y F T N A rel ε q d h M := by
  obtain ⟨m, k⟩ := Steady.Solver.named E F T N rel A
  have asks : Asks ((Steady.Solver.generator F T N rel).run A ()) (2 ^ 64) := by
    rw [Steady.Solver.run_generator]; exact Signer.asks_blocks rel _
  have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
  unfold Steady.limit plain
  rw [m, k]
  exact Steady.bound_rises (by unfold calls; positivity) e (mul_nonneg c ENNReal.toReal_nonneg)
    (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) c)
attribute [local irreducible] Law.Calls Leaves plain Steady.limit Strong.limit Strong.Solver.replaced in
theorem fromStandard : FromStandard := fun x u y v k => by
  refine ⟨fun E F T N => ?_, fun clear => ?_⟩
  · obtain ⟨rest, starts, all⟩ := Falls.Steady.seeded E F T N
    refine ⟨rest, starts, fun B ε q d h M t l l' e r caps s => ?_⟩
    obtain ⟨a, b⟩ := all B ε q d h M k t l l' e r caps s
    exact ⟨a.trans (raised_mono (rises F T N u v _ _ e ..)), b.trans (raised_mono (rises F T N u v _ _ e ..))⟩
  obtain ⟨a, b, c⟩ := Strong.seeded_of Strong.hops clear k
  have pos {ε : ℝ} (e : 0 ≤ ε) : 0 ≤ if clear then 2 * ε else ε := by split_ifs <;> positivity
  exact ⟨fun E F T N B ε q d h M t l l' e r caps s => (a E F T N B ε q d h M t l l' e r caps s).trans (raised_mono (rises F T N u v _ _ (pos e) ..)),
    fun E F T N B ε q d h M t l l' e r caps s n short => (b E F T N B ε q d h M t l l' e r caps s n short).trans (raised_mono
      (add_le_add le_rfl (Strong.Solver.rises F T N _ _ u v (Strong.More.depth_nonneg ..) (pos e)))),
    fun E F T N B ε q d h M t l l' e r caps s => (c E F T N B ε q d h M t l l' e r caps s).trans (raised_mono
      (add_le_add le_rfl (Strong.Solver.rises F T N _ _ u v (Strong.More.depth_nonneg ..) (pos e))))⟩
theorem smalls : KeySeed.Small (Steady.Solver.tableless F T N).V ∧ KeySeed.Small (Steady.Solver.freshBlocks F T N).V :=
  have c : KeySeed.Small (Steady.Solver.central F T N).V := (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
  ⟨c.comp small_fixed, (c.comp small_fixed).comp small_label⟩
attribute [local irreducible] Law.Calls in
theorem strong {α : Type} {P : Layer (Falls.Given E) (Falls.Moves F T N) α (Falls.Given E) (Falls.Moves F T N) (Forgery types)}
    {k} (f : Strong.Count.Front F T N P k)
    (small : KeySeed.Small P.V) {B : Quantum.Attacker (Falls.Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) α} {q d h M own : ℕ}
    (caps : B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h)
    (s : ∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M) (room : 2 ^ 35 * (M + 1) + 2 * k + 8 ≤ own) :
    Ends B q d (own + 2 * h) (Strong.Solver.forger F T N P) (Strong.Solver.generator F T N P) :=
  have s' : Sends Move.isOracle (fun i => opened (B.shadow i)) M := fun i => calls_opened (s i)
  ends_of caps room (Strong.Solver.profile_forger f) (Strong.Solver.counted_forger f s') (Strong.Solver.counted_generator f s')
    (Strong.Solver.generator_asks F T N P _) (((small.comp (smalls F T N).2).comp small_nothing).comp small_inner)
    ((small.comp (smalls F T N).1).comp (small_inner.two small_label))
attribute [local irreducible] Law.Calls in
theorem solved : Solved := by
  refine ⟨fun E F T N B _ q d h M _ _ _ _ _ caps s rel => ?_, fun E F T N B _ q d h M _ _ _ _ _ caps s n =>
      strong F T N (Strong.Count.front_sorted F T N n) (small_nothing.comp small_nothing) caps s (by unfold Steady.Solver.own; omega),
    fun E F T N B _ q d h M _ _ _ _ _ caps s =>
      strong F T N (Strong.Count.front_alone F T N) (small_nothing.comp small_nothing) caps s (by unfold Steady.Solver.own; omega)⟩
  have s' : Sends Move.isOracle (fun i => opened (B.shadow i)) M := fun i => calls_opened (s i)
  have last : KeySeed.Small (Signer.toForger rel).V := by cases rel <;> exact small_inner
  exact ends_of caps (by unfold Steady.Solver.own; omega) (Steady.Solver.profile_forger F T N rel) (Steady.Solver.counted_forger F T N rel s')
    (Steady.Solver.counted_generator F T N rel s') ((congrFun (Steady.Solver.run_generator F T N rel _) ()).symm ▸ Signer.asks_blocks rel _)
    (((smalls F T N).2.comp small_nothing).comp last) ((smalls F T N).1.comp (small_inner.two small_label))
end Graupel.Adaptive.Seeds
