import Graupel.Proof.Release.Solvers
import Graupel.Proof.Release.Upward
import Graupel.Proof.Tamper.Release.SignCounts
import Graupel.Proof.Tamper.Solvers
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the counts of the reductions for the count at a true release -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays Tallied byMark)
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
theorem counts_listing : Up.Counts (listing F T N C) (onBelow Wide.Call.isOra) (onBelow Wide.Op.isOra) id 32 128 :=
  counts_passing (Graupel.Release.counts_control ..) (by decide) (fun _ _ => trivial) fun _ _ => trivial
theorem counts_shares : Up.Counts (shares F T N C) (onBelow Wide.Op.isOra) Commit.Call.isOra id 6 1 :=
  counts_late (Graupel.Release.counts_shares ..) (fun _ _ => trivial) fun _ _ => trivial
variable (E) in
theorem counts_toSign : Up.Counts (toSign E T N C) (onBelow Up.Held.Call.isOra) ora id 133 1 :=
  counts_passing (Graupel.Release.counts_toSign ..) le_rfl (fun _ _ => trivial) fun _ _ => trivial
theorem tallied : Tallied (control F T N C) (onBelow Wide.Call.isOra) (onBelow Wide.Op.isOra) id 32 128 0 ∧
    Tallied (toHanded F T N C) (onBelow Wide.Op.isOra) (onBelow Up.Held.Ask.isOra) (max · 2) 3 1 128 ∧
    Tallied (toHeld E T N C) (onBelow Up.Held.Ask.isOra) (onBelow Up.Held.Call.isOra) id 3 1 128 ∧
    Tallied (toSign E T N C) (onBelow Up.Held.Call.isOra) ora id 133 1 0 :=
  let ⟨a, b, c, _⟩ := Tamper.tallied F T N C
  ⟨a, b, c, tallied_passing (Graupel.Release.Solver.tallied T N C) le_rfl (fun _ _ => trivial) (fun _ _ => trivial) fun _ _ => trivial⟩
attribute [local irreducible] Leaves in
theorem hinted (i) : Leaves Key.Hinted (freshBlocks F T N C A i) := by
  have none : Key.Hinted none := nofun
  have e (i) : Leaves Key.Hinted (central F T N C A i) :=
    leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none (hinted_held F T N C A) i
  have f (i) : Leaves Key.Hinted (tableless F T N C A i) := leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none e i
  exact leaves_kept _ (fun _ _ => rfl) (fun _ _ h => h) none f i
theorem pays_toPrf {d e : ℕ} : Pays (toPrf F T N C) (fun _ => e) d
    (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * e) fun _ => 0) (d * 3) (d * 4) := by
  unfold toPrf
  refine pays_late ⟨fun i => ?_, fun x s => ?_, fun f s => ?_⟩ fun _ _ => trivial
  · exact Whole.costs_map (pays_keeping F T N C (fun z => Whole.costs_call (Sum.inr z) le_rfl) i)
  · exact Whole.costs_map (Whole.costs_map ((Graupel.pays_toPrf F T N .opened C).host x s.1.2))
  · exact (Graupel.Release.pays_toPrf F T N C).last f (s.1.2, s.2)
theorem profile_toPrf : (toPrf F T N C).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := profile_late <| by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem asks_prf (M : ℕ) (sends : Sends (isOracle F T N) A M) : Asks ((toPrf F T N C).run A ()) (2 ^ 14 * (M + 2)) :=
  Hop.Pass.sends_layer (profile_toPrf F T N C) ((pays_toPrf F T N C (d := 0) (e := 1)).own (k := 2 ^ 14) sends
    (by rintro (x | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _]) (by rintro (_ | _) <;> simp) (by omega)) ()
namespace Solver
theorem run_central : (central F T N C).run A = Release.central F T N C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))
theorem run_tableless : (tableless F T N C).run A = Release.tableless F T N C A :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks F T N C).run A = Release.freshBlocks F T N C A :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C).run A = toOpening.run (Release.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_circular : (circular F T N C).run A = toCircular.run (Release.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_generator : (generator F T N C).run A = toBlocks.run (Release.tableless F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C m).run A =
    (Lock.reduction (Sign.setup caps engine) m).run (toLock.run (Release.freshBlocks F T N C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C).run A = toForger.run (Release.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem named : Named := fun _ F T N C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl⟩
theorem profile_central : (central F T N C).Profile (isOracle F T N) ora fun k => max (max k 2) 1 :=
  let ⟨a, b, e, f⟩ := tallied F T N C
  Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (tallied_toWide F T N C).1 a.1) b.1) e.1) f.1
theorem profile_forger : (forger F T N C).Profile (isOracle F T N) (fun _ => true) (max · 2) :=
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C) core_stepped.1.1)
    inner_stepped.1.1) forger_stepped.1) fun k => by omega
/-- Each step of the adversary costs at most 5,684,568 calls below and of the layers' own oracles. -/
theorem pays_central : Pays (central F T N C) (byMark ora 1 1) 1 (byMark (isOracle F T N) 2 5684568)
    (134 + (265 + (396 + (50752 + 5684568)))) (5684568 + 50752 + 396 + 265 + 134) :=
  let ⟨a, b, e, f⟩ := tallied F T N C
  (((((tallied_toWide F T N C).pays (d := 2) (d' := 2) (g := 50752) (k := 5684568) le_rfl le_rfl (by norm_num)).comp
    (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
open Graupel.Tamper.Solver (below)
variable {A} {M : ℕ} (sends : Sends (isOracle F T N) A M)
include sends
theorem counted_central : Counted (central F T N C) (isOracle F T N) ora A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F T N C, rfl⟩, (pays_central F T N C).own sends (k := 6000000) (fun x hx => (if_neg hx).trans_le (by norm_num))
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F T N C).Own (isOracle F T N) (messages ora) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := tallied F T N C
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide F T N C).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Counted (freshBlocks F T N C) (isOracle F T N) ora A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F T N C).Own (isOracle F T N) (messages ora) A (14336 * (M + 2) + 266) := by
  have told := told_central F T N C sends
  have told2 := own_messages core_stepped.1.1 core_stepped.2 told
  have three := below (below (counted_central F T N C sends) told core_stepped.1 rfl) told2 inner_stepped.1 rfl
  have told3 := own_messages inner_stepped.1.1 inner_stepped.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger : Counted (forger F T N C) (isOracle F T N) (fun _ => true) A 2
    (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  below (counted_fresh F T N C sends).1 (counted_fresh F T N C sends).2 forger_stepped rfl
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.Tamper.Release.costs : Costs := fun _ F T N C A qH M b => by
  refine ⟨asks_prf F T N C A M fun x => (b x).2, opening_asks _, circular_asks _, blocks_asks _, fun m => lock_asks _ m _, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C sends
  have told := told_central F T N C sends
  have two : Counted (tableless F T N C) _ _ _ _ _ := below one told core_stepped.1 rfl
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages core_stepped.1.1 core_stepped.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := below three told3 lock_stepped.1 rfl
  have told4 := own_messages lock_stepped.1.1 lock_stepped.2 told3
  have a : Counted (opening F T N C) _ _ _ _ _ := below one told opening_stepped rfl
  have b : Counted (circular F T N C) _ _ _ _ _ := below one told circular_stepped rfl
  have g : Counted (generator F T N C) _ _ _ _ _ := below two told2 blocks_stepped rfl
  have e (m) : Counted (lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have u : Counted (toPrf F T N C) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, profile_toPrf F T N C, rfl⟩, (pays_toPrf F T N C (d := 1) (e := 0)).own (k := 2 ^ 14) sends
      (by rintro (x | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Counted (toCollision F T N C) (isOracle F T N) (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_toCollision F T N C, rfl⟩, (pays_toCollision F T N C (d := 1)).own (k := 2 ^ 15) sends
      (by rintro (x | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _]) (by rintro (_ | _) <;> simp) (by omega)⟩
  refine ⟨u.row caps' (by omega) fun _ => asks_prf F T N C _ M sends, v.row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C sends).row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · rw [run_opening F T N C B.shadow]; exact fun _ => opening_asks _
  · rw [run_circular F T N C B.shadow]; exact fun _ => circular_asks _
  · rw [run_generator F T N C B.shadow]; exact fun _ => blocks_asks _
  · rw [run_lock F T N C B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N C) caps' (by decide)
end Solver
end Graupel.Tamper.Release
