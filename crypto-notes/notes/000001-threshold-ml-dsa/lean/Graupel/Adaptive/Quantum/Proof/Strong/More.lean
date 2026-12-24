import Graupel.Adaptive.Quantum.Proof.After.Numbers
import Graupel.Adaptive.Quantum.Proof.Seeded
import Graupel.Adaptive.Quantum.Proof.Strong.MoreTied
import Graupel.Adaptive.Quantum.Proof.Strong.Numbers
import Graupel.Adaptive.Quantum.Proof.Strong.Solvers
/-! # The bounds at a release in the clear and on seeds, and quantum programs for the reductions on seeds -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Common Common.Hop Common.Threshold Graupel.Falls Graupel.KeySeed Graupel.Proof Graupel.Adaptive.Strong.Count
open Common (Layer Sends)
open Graupel.Adaptive.Steady (small_query small_cell small_place)
open Graupel.Adaptive.Steady.Seeds (counted opened calls_opened)
open Graupel.Solver (Counted)
namespace More
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {win : List Mark → Goal (scheme F T N) α} {ε : ℝ}
/-- A bound on ciphertexts gives the bound for each test, at 2 ε in the clear. -/
theorem either (clear : Bool) (t : 1 ≤ T) (e : 0 ≤ ε) (r : E.Correct ε) {A} {a D o m c : ℝ} (D0 : 0 ≤ D)
    (u : success F T N win A ≤ a + Steady.bound D ε o m c) :
    (fromKeys F T N clear win).chance A ≤ a + Steady.bound D (if clear then 2 * ε else ε) o m c := by
  obtain ⟨same, near⟩ := (tied E F T N).2 α win A
  cases clear
  · exact same.trans_le u
  · have v := (abs_le.1 (near ε t e r)).2
    have w := After.Steady.doubled (a := o) (b := m) (c := c) D0 e
    show _ ≤ a + Steady.bound D (2 * ε) o m c
    linarith
theorem raised_of (clear : Bool) {B : Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) α} {q d h k : ℕ}
    (caps : B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h) {p : ℝ} (u : (fromKeys F T N clear win).chance (unseeded B.shadow) ≤ p) :
    (fromKeys F T N clear win).seeded k B.shadow ≤ raised q d h k p := by
  refine (quantumTransfer _ _ _ _ _ _ (fromKeys F T N clear win) Move.isOracle B q d h k (fun x s v => ?_) caps).trans (raised_mono u)
  rcases x with z | _ | _ | _ <;> cases v
  exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, by cases clear <;> rfl⟩
theorem passes_on {A : Searcher (Moves F T N) (Given E) α} {M : ℕ}
    (s : ∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (A x) M) : Sends Move.isOracle (unseeded A) M :=
  fun i => Law.calls_map.2 (aside_calls _ _ M _ (s i))
theorem depth_nonneg (d q h M : ℕ) : 0 ≤ (d : ℝ) * q + calls h M := by unfold calls; positivity
end More
open More
theorem inClear_of (H : Hops) : InClear :=
  ⟨fun E F T N B ε q d h M t l l' e r caps sends n short =>
      either true t e r (depth_nonneg ..) (byPoints_of H E F T N B ε q d h M t l l' e r caps sends n short),
    fun E F T N B ε q d h M t l l' e r caps sends => either true t e r (depth_nonneg ..) (byHashes_of H E F T N B ε q d h M t l l' e r caps sends)⟩
theorem seeded_of (H : Hops) : Seeded := fun clear k => by
  refine ⟨fun E F T N B ε q d h M t l l' e r caps sends => raised_of clear caps ?_,
    fun E F T N B ε q d h M t l l' e r caps sends n short => raised_of clear caps (either clear t e r (depth_nonneg ..)
      (points_le H t l l' e r (apart_meets caps).1 (apart_meets caps).2 (passes_on sends) n fun x => leaves_unseeded (short x))),
    fun E F T N B ε q d h M t l l' e r caps sends => raised_of clear caps (either clear t e r (depth_nonneg ..)
      (hashes_le H t l l' e r (apart_meets caps).1 (apart_meets caps).2 (passes_on sends)))⟩
  have main := Falls.Steady.joined Falls.Steady.hops E F T N _ true ε q d h M t l l' e r (apart_meets caps).1 (apart_meets caps).2
    (passes_on sends)
  have same := (((tied E F T N).2 _ (plainGoal F T N) (unseeded B.shadow)).1.symm.trans ((tied E F T N).1 _).1).trans_le main
  exact (either (a := 0) clear t e r (depth_nonneg ..) (same.trans_eq (zero_add _).symm)).trans_eq (zero_add _)

namespace More
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {α : Type} {k k' n M q d h own : ℕ}
  {P : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) (Forgery types)} {U : Layer (Given E) (Moves F T N) α (Given E) (Moves F T N) Many}
theorem counted_msis (f : Front F T N U k) {A} (sends : Sends Move.isOracle A M) (room : 2 ^ 14 * M + k + 7 * n + 3 ≤ own) :
    Counted (U.comp (toMsis F T N n)) Move.isOracle (fun _ => false) A 1 own :=
  ⟨⟨_, Pass.profile_comp f.profile (profile_toMsis F T N n), rfl⟩, ((f.pays 1 (16384 * 1) 1).comp
    (pays_toMsis F T N n (w := fun _ => 0))).own (k := 16384 * 1) sends (fun x hx => (if_neg hx).le)
      (by rintro (_ | _) <;> exact le_rfl) (by omega)⟩
theorem msis_sends (f : Front F T N U k) {A} (sends : Sends Move.isOracle A M) : Sends (fun _ => false) ((U.comp (toMsis F T N n)).run A) 0 :=
  Pass.sends_layer (Pass.profile_comp f.profile (profile_toMsis F T N n)) (((f.pays 0 (16384 * 0) 0).comp
    (pays_toMsis F T N n (w := fun _ => 1))).own (k := 0) (n := 0) sends (fun x hx => (if_neg hx).le)
      (by rintro (_ | _) <;> exact le_rfl) (by omega))
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls in
theorem kept (f : Front F T N P k) (g : Front F T N U k') (small : KeySeed.Small P.V) (small' : KeySeed.Small U.V)
    {B : Quantum.Attacker (Given E) (Move (scheme F T N) ⊕ Expand) (Two Move.Reply Expand.Ans) α}
    (caps' : B.Caps (Sum.elim Move.isOracle fun _ => true) 1 q d h)
    (sends : ∀ x, Law.Calls (Sum.elim (!Move.isOracle ·) fun _ => false) (B.shadow x) M)
    (room : 2 ^ 35 * (M + 1) + 2 * k ≤ own) (room' : 2 ^ 14 * M + k' + 7 * n + 3 ≤ own) :
    Kept F T N P (U.comp (toMsis F T N n)) B q d h own := by
  unfold Kept
  intro W Row
  have run {I Q β : Type} {R : Q → Type} (L : Layer (Given E) (Moves F T N) α I R β) (i) :
      Alike ((W.comp L).run B.shadow i) (L.run (unseeded B.shadow) i) := KeySeed.below (privately_run B.shadow) L i
  have s : Sends Move.isOracle (fun i => opened (B.shadow i)) M := fun i => calls_opened (sends i)
  have central : KeySeed.Small (Steady.Solver.central F T N).V :=
    (small_nothing.comp ((KeySeed.Small.const Key).two small_cell)).comp small_place
  have tableless : KeySeed.Small (Steady.Solver.tableless F T N).V := central.comp small_fixed
  have fresh : KeySeed.Small (Steady.Solver.freshBlocks F T N).V := tableless.comp small_label
  have top := (small_inner.two small_label).two small_fixed
  exact ⟨⟨run _, Coded.none.two (small_box.two (small'.comp small_query)), (counted le_rfl (counted_msis g s room')).row caps' le_rfl
      fun i => ((run _ i).calls_iff _).2 (msis_sends g (passes_on sends) i)⟩,
    ⟨run _, Coded.none.two (small_box.two (small.comp small_query)), (counted le_rfl (Solver.counted_collision f s)).row caps' room
      fun _ => Graupel.Solver.calls_closed _⟩,
    ⟨run _, Coded.none.two (small_box.two ((small.comp central).comp top)), (counted one_le_two (Solver.counted_opening f s)).row caps' room
      fun i => ((run _ i).calls_iff _).2 (Solver.opening_sends F T N P _ i)⟩,
    ⟨run _, Coded.none.two (small_box.two ((small.comp central).comp top)), (counted one_le_two (Solver.counted_circular f s)).row caps' room
      fun i => ((run _ i).calls_iff _).2 (Solver.circular_sends F T N P _ i)⟩,
    ⟨run _, Coded.none.two (small_box.two ((small.comp tableless).comp (small_inner.two small_label))),
      (counted one_le_two (Solver.counted_generator f s)).row caps' room
        fun i => ((run _ i).calls_iff _).2 (Solver.generator_asks F T N P _)⟩,
    fun j => ⟨run _, Coded.none.two (small_box.two (((small.comp fresh).comp small_nothing).comp small_inner)),
      (counted one_le_two (Solver.counted_lock f s j)).row caps' room fun i => ((run _ i).calls_iff _).2 (Solver.lock_sends F T N P _ j i)⟩,
    run _, Coded.two (KeySeed.Small.const Out) (small_box.two (((small.comp fresh).comp small_nothing).comp small_inner)),
      (counted one_le_two (Solver.counted_forger f s)).row caps' room fun _ => calls_none _⟩
end More
theorem seededLifted : SeededLifted :=
  ⟨fun _ F T N _ _ _ _ _ _ _ _ _ _ _ c s n => kept (k' := 4 * n) (front_sorted F T N n)
      ⟨fun _ _ _ => pays_sifting F T N n, profile_ending F T N⟩ (small_nothing.comp small_nothing) small_nothing c s
      (by unfold Steady.Solver.own; omega) (by unfold Steady.Solver.own; omega),
    fun _ F T N _ _ _ _ _ _ _ _ _ _ _ c s => kept (k' := 0) (front_alone F T N) ⟨fun _ _ _ => pays_both F T N, profile_ending F T N⟩
      (small_nothing.comp small_nothing) small_nothing c s (by unfold Steady.Solver.own; omega) (by unfold Steady.Solver.own; omega)⟩
end Graupel.Adaptive.Strong
