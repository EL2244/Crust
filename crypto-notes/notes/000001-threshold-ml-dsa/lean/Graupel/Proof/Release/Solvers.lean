import Graupel.Proof.Release.Counts
open Common.Hop Graupel.Lock Graupel.Proof Graupel.Proof.Sign Graupel.Solver
/-! # Graupel: the counts of the reductions for the count at a true release -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays Tallied byMark costs_map steps_empty)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages lifts Lifts)
open Graupel.Solver (shaped_profile Counted)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
theorem pays_toPrf {d e : ℕ} :
    Pays (toPrf F T N C) (fun _ => e) d (fun x => if x.isOracle then d else 8960 * d + 14504 * e) (d * 3) (d * 4) :=
  have p := Graupel.pays_toPrf F T N .opened C (d := d) (e := e)
  ⟨fun i => costs_map (p.first i), fun x s => costs_map (p.host x s.1), fun f s => costs_map (Whole.costs_via (w := fun _ => d)
    (fun _ => Whole.costs_call _ le_rfl) (Whole.costs_of_calls (c := fun _ => true)
    ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩ fun _ => (mul_one d).ge))⟩
theorem profile_toPrf : (toPrf F T N C).Profile Move.isOracle (fun _ => false) fun _ => 1 :=
  recorded_profile (Graupel.profile_toPrf F T N .opened C) fun x _ _ _ hx => by cases x <;> first | rfl | cases hx
theorem asks_prf (M : ℕ) (sends : Sends Move.isOracle A M) : Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C (d := 0) (e := 1)).own (k := 2 ^ 14) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)) ()
namespace Solver
theorem central_eq : Release.central F T N C A = (central F T N C).run A :=
  ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))).symm
theorem tallied : Tallied (toSign (rosters E T N C) caps 0 Sign.Output) Up.Held.Call.isOra Sign.Call.isOra id 133 1 0 :=
  have d := counts_toSign (rosters E T N C) caps 0 Sign.Output
  ⟨d.profile, d.calls, d.sends, @steps_empty _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))⟩
/-- Each step of the adversary costs at most 5,684,568 calls below and of the layers' own oracles. -/
theorem pays_central : Pays (central F T N C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 16 * 2 + 112 * 50752 + 312 * 1)
    (134 + (265 + (396 + (50752 + (3 * 2 + 50752))))) (0 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied T N C (E := E)
  have w := Graupel.pays_toWide (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 50752) (e := 1)
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 50752 = byMark Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (central F T N C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied T N C (E := E)
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp profile_toWide a.1) b.1) e.1) f.1
theorem run_tableless : (tableless F T N C).run A = Release.tableless F T N C A :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_fresh : (freshBlocks F T N C).run A = Release.freshBlocks F T N C A :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C).run A = toOpening.run (Release.central F T N C A) :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_circular : (circular F T N C).run A = toCircular.run (Release.central F T N C A) :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_generator : (generator F T N C).run A = (toBlocks caps engine).run (Release.tableless F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C m).run A = (reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Release.freshBlocks F T N C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C).run A = (LastMessage.toForger caps engine).run (Release.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem named : Named := fun _ F T N C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem profile_forger : (forger F T N C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile (LastMessage.forger_shaped caps engine))) fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : Graupel.Solver.Counted (central F T N C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F T N C, rfl⟩, (pays_central F T N C).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F T N C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, -⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied T N C (E := E)
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide (F := F) (T := T) (N := N) (C := C)).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Graupel.Solver.Counted (freshBlocks F T N C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F T N C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 266) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  have told := told_central F T N C sends
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have three := ((counted_central F T N C sends).comp told (shaped_profile core.1) rfl core.1.2).comp told2
    (shaped_profile mid.1) rfl mid.1.2
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger :
    Graupel.Solver.Counted (forger F T N C) Move.isOracle (fun _ => true) A 2 (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  (counted_fresh F T N C sends).1.comp (counted_fresh F T N C sends).2 (shaped_profile (LastMessage.forger_shaped caps engine)) rfl
    (LastMessage.forger_shaped caps engine).2
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.Release.costs : Costs := fun _ F T N C A qH M b => by
  refine ⟨asks_prf F T N C A M fun x => (b x).2, opening_asks _, circular_asks _, asks_blocks F T N C A,
    fun m => lock_asks _ m _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := blocks_shaped caps engine
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C sends
  have told := told_central F T N C sends
  have two : Graupel.Solver.Counted (tableless F T N C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Graupel.Solver.Counted (opening F T N C) _ _ _ _ _ := one.comp told (shaped_profile opening_shaped) rfl opening_shaped.2
  have b : Graupel.Solver.Counted (circular F T N C) _ _ _ _ _ := one.comp told (shaped_profile circular_shaped) rfl circular_shaped.2
  have g : Graupel.Solver.Counted (generator F T N C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) : Graupel.Solver.Counted (lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have u : Graupel.Solver.Counted (toPrf F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, profile_toPrf F T N C, rfl⟩, (pays_toPrf F T N C (d := 1) (e := 0)).own (k := 2 ^ 14) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Graupel.Solver.Counted (toCollision F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_toCollision F T N C, rfl⟩, (pays_toCollision F T N C (d := 1)).own (k := 2 ^ 15) sends (fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  refine ⟨u.row caps' (by omega) fun _ => asks_prf F T N C _ M sends, v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C sends).row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · rw [run_opening F T N C B.shadow]; exact fun _ => opening_asks _
  · rw [run_circular F T N C B.shadow]; exact fun _ => circular_asks _
  · rw [run_generator F T N C B.shadow]; exact fun _ => asks_blocks F T N C _
  · rw [run_lock F T N C B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N C) caps' (by decide)
end Solver
end Graupel.Release
