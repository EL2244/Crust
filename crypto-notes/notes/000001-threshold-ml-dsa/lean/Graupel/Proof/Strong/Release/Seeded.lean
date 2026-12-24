import Graupel.KeySeed.Quantum
import Graupel.Proof.Strong.Release.Main
import Graupel.Statement.Strong.Release.Seeded
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: the strong forms at a true release, with a dealer on seeds -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Graupel.KeySeed (Keyed transfer quantumTransfer unseeded loss raised raised_mono apart_meets serve_const aside_calls leaves_unseeded)
open Graupel.OneMore (packing packed packs mixed_under)
open Graupel.Top (calls_nonneg)
theorem seeded : Seeded := fun E F T N C α win => by
  have tie (B) : (keyed F T N C win).chance B = success F T N win C B ∧
      (keyedClear F T N C win).chance B = successClear F T N win C B := by
    constructor
    · rw [(inClear E F T N C α win B).1]
      simp only [Keyed.chance, keyed, KeySeed.atRelease, via_self, LawfulMonad.bind_assoc, pure_bind, _root_.map_bind, map_pure]
      rfl
    · simp only [Keyed.chance, keyedClear, KeySeed.atRelease, via_self, successClear, fromKeys, LawfulMonad.bind_assoc, pure_bind,
        _root_.map_bind, map_pure, serve_const fun κ => answer F T N (clearEntries F T N κ), bind_map_left]
      rfl
  exact ⟨tie, fun A qS D hq => ⟨(tie _).1 ▸ (transfer _ _ _ _ _ _ _ A).1 qS D hq, (tie _).2 ▸ (transfer _ _ _ _ _ _ _ A).1 qS D hq⟩⟩
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {win : List Mark → Goal (scheme F T N) α}
  {ε : ℝ} {q d h qH qS M n D : ℕ}
theorem pointwise : Law.Pointwise Move.isOracle (fun _ => true) 1 (keyed F T N C win).answer ∧
    Law.Pointwise Move.isOracle (fun _ => true) 1 (keyedClear F T N C win).answer := by
  refine ⟨fun x s u => ?_, fun x s u => ?_⟩
  all_goals
    rcases x with z | _ | _ | _ <;> cases u
    exact ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem passes {c k} {A : Seeker F T N α} (u : ∀ i, Law.Calls (onBelow c) (A i) k) (i) : Law.Calls c (unseeded A i) k :=
  Law.calls_map.2 (aside_calls _ _ k _ (u i))
theorem key_term {y} (v : y ∈ classicalKeyTerms) (B) : World.rom.nma65 true B ≤ y B := by
  obtain v | ⟨passes, pre, S, least, most, rfl⟩ := v
  exacts [Top.key_term v B, Graupel.Ending.toStock B passes pre S least most]
variable (tn : T ≤ N) (most : N ≤ 128) (few : #C < T) (pos : 0 ≤ ε) (right : E.Correct ε)
section
include few pos right
theorem clear_le (A : Threshold.Adversary (scheme F T N) α) {a b b' : ℝ} (u : success F T N win C A ≤ a + b) (step : b + ε ≤ b') :
    successClear F T N win C A ≤ a + b' := by
  have := (abs_le.1 ((inClear E F T N C α win A).2 ε (by omega) pos right)).2
  linarith
theorem within {A : Seeker F T N α} (hq : ∀ i, Law.Calls Sum.isRight (A i) qS) {a k o m c : ℝ}
    (u : success F T N win C (unseeded A) ≤ a + bound k ε o m c) :
    Within F T N C win A D ε (· + loss qS D) fun ε => a + bound k ε o m c :=
  have v := clear_le few pos right _ u (show _ ≤ bound k (2 * ε) o m c by unfold bound; linarith)
  let ⟨s, t⟩ := (seeded E F T N C α win).2 A qS D hq
  ⟨u, v, s.trans (add_le_add_left u _), t.trans (add_le_add_left v _)⟩
theorem within_raised {A : QuantumSeeker F T N α} (caps : A.Counts q d h M) {a o m c : ℝ} {k : ℕ}
    (u : success F T N win C (unseeded A.shadow) ≤ a + quantumBound (d * q + calls k M) ε o m c) :
    Within F T N C win A.shadow D ε (raised q d h D) fun ε => a + quantumBound (d * q + calls k M) ε o m c :=
  have v := clear_le few pos right _ u (quantum_step _ ε o m c (add_nonneg (by positivity) (calls_nonneg _ M)) pos)
  let ⟨s, t⟩ := (seeded E F T N C α win).1 (unseeded A.shadow)
  ⟨u, v, (quantumTransfer _ _ _ _ _ _ _ _ A q d h D pointwise.1 caps.1).trans (raised_mono (s.trans_le u)),
    (quantumTransfer _ _ _ _ _ _ _ _ A q d h D pointwise.2 caps.1).trans (raised_mono (t.trans_le v))⟩
end
theorem seededByPoints : SeededByPoints := fun _ u _ v E F T N C ε _ qH _ M n _ tn most few pos right c s l =>
  within few pos right (fun i => (c i).2) ((unforgeableWith u (key_term v) E F T N C ε qH M tn most few pos right).2.2 _ n
    fun i => ⟨passes (fun i => (c i).1) i, passes s i, leaves_unseeded (l i)⟩)
theorem seededForms : SeededForms := fun _ u _ v E F T N C ε qH _ M _ tn most few pos right => by
  obtain ⟨more, strong, -⟩ := unforgeableWith u (key_term v) E F T N C ε qH M tn most few pos right
  refine ⟨fun A n c s l => ?_, fun A c s => within few pos right (fun i => (c i).2)
    (strong _ fun i => ⟨passes (fun i => (c i).1) i, passes s i⟩)⟩
  have b := fun i => And.intro (passes (fun i => (c i).1) i) (And.intro (passes s i) (leaves_unseeded (l i)))
  exact ⟨within few pos right (fun i => (c i).2) (more _ n b), within few pos right (fun i => (c i).2)
    (((list_of hops).1 E F T N C ε _ qH M n tn most few pos right b).trans
      (add_le_add le_rfl (rises F T N C _ _ u (key_term v) (calls_nonneg _ M) pos rfl).1))⟩
include tn most few pos right in
set_option exponentiation.threshold 600 in
/-- The packed list of an adversary with two private oracles, below a layer with r calls of its own. -/
theorem private_packed (B : ManyAdversary F T N) {r k : ℕ} (hk : k = h + r + 7 * n)
    (gains : (((Mixed.mixed q d h).under (max · 1) 0).under id r).Bounds Move.isOracle B)
    (parts : Commit.Parts Move.isOracle B (fun j m => Mixed.part q d h (max j 1) (m + j * r + j * 0)) fun _ _ => 0)
    (sends : Sends Move.isOracle B M) : let A := packed F T N n B
    beyond F T N C A ≤ quantumBound (d * q + calls (q + k) M) ε (advPrf F T N C A + advCollision F T N C A)
      (machinery F T N C A) (2 ^ (1.21 : ℝ) * advForgery F T N C A) := by
  intro A
  obtain ⟨sends', pro, own⟩ := packs E F T N n B M sends
  have main := le_gained hops F T N C n B tn most few pos right (pass F T N n B sends _ gains)
    ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ B _ _ _ ⟨⟨0, 0, 0⟩⟩ pro own parts) sends'
    (fun _ _ _ _ _ => by simp only [Gains.under, Mixed.mixed, Gains.quantum]; refine ⟨?_, ?_, ?_, ?_⟩ <;> positivity)
    fun _ _ => ⟨by unfold Mixed.part Mixed.factor; positivity, le_rfl⟩
  have same : Mixed.mixed q d k = ((Mixed.mixed q d h).under id r).under id (7 * n) := by rw [mixed_under, mixed_under, hk]
  generalize e : (((Mixed.mixed q d h).under (max · 1) 0).under id r).under id (7 * n) = v at main
  have wide : atWide v M = atWide (Mixed.mixed q d k) M := by
    simp only [← e, same, atWide, Gains.under, id, max_assoc, max_self, mul_zero, add_zero]
  have sign : atSign v M = atSign (Mixed.mixed q d k) M := by rw [atSign, wide, atSign]
  have once : v.collide 1 = (Mixed.mixed q d k).collide 1 := by
    simp only [← e, same, Gains.under, id, max_self, mul_zero, add_zero]
  have shift : shifted (fun j m => Mixed.part q d h (max j 1) (m + j * (7 * n) + j * r + j * 0)) M =
      shifted (Mixed.part q d k) M := by
    funext j m; simp only [shifted, max_assoc, max_self, hk]; unfold Mixed.part; congr 1; push_cast; ring
  simp only [OneMore.gained, beside, wide, sign, once, id, shift] at main
  obtain ⟨o, r, l, s, c⟩ := signs F T N C A
  exact OneMore.quantum_fold (beyond_le_one F T N C _) o most pos r l s c (Marks.mixed_beside q d _ M) main
theorem quantumSeededByPoints : QuantumSeededByPoints := fun _ u _ v E F T N C ε A q d h M n D tn most few pos right c l => by
  let B : ManyAdversary F T N := unseeded A.shadow
  obtain ⟨gains, parts⟩ := apart_meets c.1
  obtain ⟨sends, own⟩ := sifts F T N n B (passes c.2)
  exact within_raised few pos right c ((Up.point_le F T N C n B fun i => leaves_unseeded (l i)).trans (add_le_add le_rfl
    ((private_packed tn most few pos right _ (by omega)
      ((tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Up.profile_sifting F T N n)).1 ⟨⟨0, 0, 0⟩⟩ B _ _ own gains)
      ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ (sifting F T N n) _ _ B _ _ _ ⟨⟨0, 0, 0⟩⟩ (Up.profile_sifting F T N n) own parts) sends).trans
    (rises F T N C _ B u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) pos (Solver.run_sorted F T N n B)).2)))
theorem quantumSeededForms : QuantumSeededForms := fun _ u _ v E F T N C ε q d h M D tn most few pos right => by
  refine ⟨fun A n c l => ?_, fun A c => ?_⟩
  · let B : ManyAdversary F T N := unseeded A.shadow
    obtain ⟨gains, parts⟩ := apart_meets c.1
    have core := (private_packed (C := C) (n := n) (r := 0) (k := h + 7 * n) tn most few pos right B rfl gains parts (passes c.2)).trans
      (rises F T N C (packing F T N n) B u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) pos rfl).2
    exact ⟨within_raised few pos right c ((Up.splitMore E F T N C n B fun i => leaves_unseeded (l i)).trans (add_le_add le_rfl core)),
      within_raised few pos right c ((Up.hash_le F T N C n B fun i => leaves_unseeded (l i)).trans (add_le_add le_rfl core))⟩
  · let B : StrongAdversary F T N := unseeded A.shadow
    obtain ⟨gains, parts⟩ := apart_meets c.1
    have core := (private_packed (C := C) (n := 1) (r := 0) (k := h + 7) tn most few pos right (single F T N B) rfl
      (run_alone F T N B ▸ (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (Marked.Solver.profile_mapping F T N _)).1 ⟨()⟩ B _ _
        (own_alone F T N _ (passes c.2)) gains)
      (run_alone F T N B ▸ (Commit.parted _ _ _ _ _).2.2 _ _ _ _ (alone F T N) _ _ B _ _ _ ⟨()⟩ (Marked.Solver.profile_mapping F T N _)
        (own_alone F T N _ (passes c.2)) parts) fun i => Law.calls_map.2 (passes c.2 i)).trans
      (rises F T N C _ B u (Top.key_term v) (add_nonneg (by positivity) (calls_nonneg _ M)) pos (Solver.run_alone F T N B)).2
    exact within_raised few pos right c ((Up.splitStrong E F T N C B _ M gains (passes c.2)).trans
      (add_le_add (add_le_add le_rfl (mixed_collide q d h M)) core))
end Graupel.Release.Marks
