import Graupel.Proof.Resharing.NumCosts
import Graupel.Proof.Resharing.Release.Join
import Graupel.Reshare.Proof.Corollaries
import Graupel.Statement.Resharing.ReleaseCosts
open Common.Hop Graupel.Proof Graupel.Reductions Graupel.Solver
/-! # Graupel across resharing at a true release: the counts of the reductions' calls -/
noncomputable section
namespace Graupel.Reshare.Release.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays Tallied byMark sided steps_empty costs_call costs_map costs_ite costs_via)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages)
open Graupel.Solver (Counted shaped_profile calls_closed)
variable {E : Evaluator} {L : Line} {kem : Kem} {Q β : Type} {R : Q → Type} {b d e p s : ℕ} (F : Prims E L kem.CT) (C : Finset (Seat L))
attribute [local irreducible] rings
theorem pays_noting : Pays (noting F C (verdict F (Apart F))) (·.2.rate b e) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * b) (512 * e + d)) (d * 3) (d * 4) :=
  have h := pays_players F C (fin := fun _ _ => pure false) (b := b) (e := e) (d := d) fun _ _ => trivial
  ⟨fun i => costs_map (h.first i), fun x s => costs_map (h.host x s.1), fun _ _ => costs_via (w := fun _ => d) (fun _ => costs_call _ le_rfl)
    (Whole.costs_of_calls (c := fun _ => true) ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
      fun _ => (mul_one d).ge)⟩
theorem profile_noting {I : Type} (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) Bool I R β) :
    ((noting F C (verdict F (Apart F))).comp B).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  refine Pass.profile_comp (o' := fun _ => false) (c := fun _ => 1) (c' := id) ?_ nofun
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨call (Sum.inr z), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem tallied : Tallied (Graupel.Release.toSign (rosters E C) caps (2 ^ 32) Sign.Output) Up.Held.Call.isOra Sign.Call.isOra id 133 1 0 :=
  have d := Graupel.Release.counts_toSign (rosters E C) caps (2 ^ 32) Sign.Output
  ⟨d.profile, d.calls, d.sends, @steps_empty _ _ _ _ _ _ _ _ _ _ (inferInstanceAs (IsEmpty Empty))⟩
theorem pays_capsules : Pays (capsules F C) (fun _ => p) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * d) (512 * (p + 2 * d) + d)) (0 + d * 3) (d * 4 + 0) :=
  (pays_noting F C).comp (pays_toKem F C)
theorem pays_prf (level) (l : p ≤ s) (l' : d ≤ s) : Pays (prf F C level) (fun _ => p) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * s) (512 * (2 * s) + d)) (0 + d * 3) (d * 4 + 0) :=
  (pays_noting F C).comp (pays_stores F C fun _ _ _ =>
    costs_ite (fun _ => costs_call _ l) (costs_call _ l'))
variable (A : Adversary F)
theorem run_central : (central F C).run A = Release.central F C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))
theorem run_tableless : (tableless F C).run A = Release.tableless F C A :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_fresh : (freshBlocks F C).run A = Release.freshBlocks F C A :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_opening : (opening F C).run A = Graupel.Release.toOpening.run (Release.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_circular : (circular F C).run A = Graupel.Release.toCircular.run (Release.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_generator : (generator F C).run A = (Graupel.Release.toBlocks caps engine).run (Release.tableless F C A) :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_lock (m) : (lock F C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((Graupel.Release.toLock caps engine).run (Release.freshBlocks F C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F C A))))
theorem run_forger : (forger F C).run A = (LastMessage.toForger caps engine).run (Release.freshBlocks F C A) :=
  (composes ..).trans (congrArg _ (run_fresh F C A))
theorem run_capsules : (capsules F C).run A = (toKem F C).run (caller F C A) := composes ..
theorem run_prf (level) : (prf F C level).run A = (toPrf F C level).run (caller F C A) := composes ..
theorem named : Named := fun _ _ _ F C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger, run_capsules, run_prf]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The layers below the game on single attempts -/
theorem pays_central : Pays (central F C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 8960 * 2 + 112 * 50752 + 46928 * 1)
    (134 + (265 + (396 + (50752 + (3 * 2 + 50752))))) (0 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, -⟩ := Graupel.layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied (E := E) C
  have w := pays_toWide (F := F) (C := C) (d := 2) (g := 50752) (s := 1)
  rw [show rateBelow (E := E) (T := L.t 0) (N := L.n 0) (C := bad C 0) 2 50752 = byMark Whole.Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (central F C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, -⟩ := Graupel.layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied (E := E) C
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp profile_toWide a.1) b.1) e.1) f.1
theorem profile_forger : (forger F C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F C) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile (LastMessage.forger_shaped caps engine))) fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : _root_.Graupel.Solver.Counted (central F C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F C, rfl⟩, (pays_central F C).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, -⟩ := Graupel.layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have f := tallied (E := E) C
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide (F := F) (C := C)).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : _root_.Graupel.Solver.Counted (freshBlocks F C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) ∧
    (freshBlocks F C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 266) := by
  obtain ⟨core, mid, -⟩ := Sign.profiles caps engine
  have told := told_central F C sends
  have told2 := own_messages (shaped_profile core.1) core.2 told
  have three := ((counted_central F C sends).comp told (shaped_profile core.1) rfl core.1.2).comp told2
    (shaped_profile mid.1) rfl mid.1.2
  have told3 := own_messages (shaped_profile mid.1) mid.2 told2
  simp only [zero_mul, add_zero, one_mul] at three told3
  exact ⟨three, told3⟩
theorem counted_forger :
    _root_.Graupel.Solver.Counted (forger F C) Move.isOracle (fun _ => true) A 2 (6000000 * (M + 2) + 34 * (14336 * (M + 2) + 266 + 2)) :=
  (counted_fresh F C sends).1.comp (counted_fresh F C sends).2 (shaped_profile (LastMessage.forger_shaped caps engine)) rfl (LastMessage.forger_shaped caps engine).2
theorem asks_capsules (x) : Asks ((capsules F C).run A x) (2 ^ 9 * (M + 2)) :=
  Pass.sends_layer (profile_noting F C _) ((pays_capsules F C (d := 0) (p := 1)).own (k := 2 ^ 9) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) x
theorem asks_prf (level) : Asks ((prf F C level).run A ()) (2 ^ 14 * (M + 2)) :=
  Pass.sends_layer (profile_noting F C _) ((pays_prf F C (d := 0) (p := 1) level le_rfl zero_le_one).own (k := 2 ^ 14)
    sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) ()
omit sends
attribute [local irreducible] Law.Calls
variable (A)
theorem asks_below : Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
    Asks ((generator F C).run A ()) (2 ^ 64) ∧ ∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64) := by
  simp only [run_opening, run_circular, run_generator, run_lock]
  exact ⟨Graupel.Release.opening_asks _, Graupel.Release.circular_asks _, asks_blocks F C A,
    fun m => lock_asks _ m _⟩
theorem costs : Costs := fun _ _ _ F C A qH M b => by
  obtain ⟨u, v, w, y⟩ := asks_below F C A
  refine ⟨asks_capsules F C fun x => (b x).2, asks_prf F C fun x => (b x).2, u, v, w, y, fun x => ?_⟩
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E L kem F C B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pGen := Graupel.Release.blocks_shaped caps engine
  have pLock := Graupel.Release.lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F C sends
  have told := told_central F C sends
  have two : _root_.Graupel.Solver.Counted (tableless F C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : _root_.Graupel.Solver.Counted (opening F C) _ _ _ _ _ := one.comp told (shaped_profile Graupel.Release.opening_shaped) rfl Graupel.Release.opening_shaped.2
  have b : _root_.Graupel.Solver.Counted (circular F C) _ _ _ _ _ := one.comp told (shaped_profile Graupel.Release.circular_shaped) rfl Graupel.Release.circular_shaped.2
  have g : _root_.Graupel.Solver.Counted (generator F C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) : _root_.Graupel.Solver.Counted (lock F C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have t : _root_.Graupel.Solver.Counted (capsules F C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_noting F C _, rfl⟩, (pays_capsules F C (d := 1) (p := 0)).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have u (level) : _root_.Graupel.Solver.Counted (prf F C level) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_noting F C _, rfl⟩, (pays_prf F C (d := 1) (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : _root_.Graupel.Solver.Counted (toCollision F C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_players F C _, rfl⟩, (Reshare.Solver.pays_collision F C (d := 1)).own (k := 2 ^ 15) sends (fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  obtain ⟨a', b', g', e'⟩ := asks_below F C B.shadow
  exact ⟨v.row caps' (by omega) fun _ => calls_closed _, t.row caps' (by omega) (asks_capsules F C sends),
    fun level => (u level).row caps' (by omega) fun _ => asks_prf F C sends level, a.row caps' (by omega) fun _ => a',
    b.row caps' (by omega) fun _ => b', g.row caps' (by omega) fun _ => g', fun m => (e m).row caps' (by omega) fun _ => e' m,
    (counted_forger F C sends).row caps' (by omega) fun _ => calls_none _, fun a n m => by
      simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F C) caps' (by decide)⟩
theorem rises {n ε o b b' f f' : ℝ} (n0 : 0 ≤ n) (e : 0 ≤ ε) (m : 0 ≤ b) (f0 : 0 ≤ f) (lb : b ≤ b') (lf : f ≤ f') :
    bound n ε o b (2 ^ (1.21 : ℝ) * f) ≤ bound n ε o b' (2 ^ (1.21 : ℝ) * f') ∧
      quantumBound n ε o b (2 ^ (1.21 : ℝ) * f) ≤ quantumBound n ε o b' (2 ^ (1.21 : ℝ) * f') :=
  Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ n0 e m (by positivity) le_rfl le_rfl le_rfl lb (mul_le_mul_of_nonneg_left lf (by positivity))
theorem terms {x} (h : x ∈ generatorTerms) : 0 ≤ machinery F C A ∧ machinery F C A = staying F C A + advantage Graupel.generator ((generator F C).run A ()) ∧
    advantage Graupel.generator ((generator F C).run A ()) ≤ x ((generator F C).run A ()) ∧ core F C A = World.rom.nma65 true ((forger F C).run A) :=
  let ⟨_, m, f⟩ := named E L kem F C A; let ⟨_, _, r, l, s, _⟩ := signs F C A
  ⟨s ▸ add_nonneg r l, m.trans (by unfold staying; ring), Top.generator_term h _ (asks_below F C A).2.2.1, f⟩
theorem unforgeableWith {x y} (u : x ∈ generatorTerms) (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y :=
  fun E L kem F C ε A qH M fits e ok b => let ⟨m, s, g, k⟩ := terms F C A u
  (unforgeable E L kem F C ε A qH M fits e ok b).trans (rises (Top.calls_nonneg _ M) e m ENNReal.toReal_nonneg
    (s.trans_le (add_le_add le_rfl g)) (k.trans_le (f _))).1
set_option exponentiation.threshold 600 in
theorem fromStandard : FromStandard := fun _ u =>
  ⟨fun _ v => ⟨unforgeableWith u (Top.key_term v), fun E L kem F C ε B q d h M fits e ok caps b =>
    let ⟨m, s, g, k⟩ := terms F C B.shadow u
    (quantumUnforgeable E L kem F C ε B q d h M fits e ok caps b).trans (rises (add_nonneg (by positivity) (Top.calls_nonneg _ M)) e m
      ENNReal.toReal_nonneg (s.trans_le (add_le_add le_rfl g)) (k.trans_le (Top.key_term v _))).2⟩,
    fun passes pre S low high => unforgeableWith u fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem standardSolvers : StandardSolvers := fun E L kem F C M => by
  obtain ⟨core, -⟩ := Sign.profiles caps engine
  have last := Graupel.Release.blocks_shaped caps engine
  refine ⟨fun A qH b => Standard.few ⟨_, by omega, counted_forger F C fun x => (b x).2⟩ (profile_forger F C) (fun x => (b x).1)
    (asks_below F C A).2.2.1, fun B q d h caps' sends => ?_⟩
  have told := told_central F C sends
  refine ⟨Standard.solved caps' ⟨_, by omega, counted_forger F C sends⟩ (profile_forger F C)
    ⟨_, by omega, ((counted_central F C sends).comp told (shaped_profile core.1) rfl core.1.2).comp
      (own_messages (shaped_profile core.1) core.2 told) (shaped_profile last) rfl last.2⟩ (asks_below F C B.shadow).2.2.1, fun a => ?_⟩
  obtain ⟨-, k, p, -⟩ := lifted E L kem F C B q d h M caps' sends
  have one (real) : Graupel.Solver.Hosted (kems L kem real) := Graupel.Solver.hosted fun z => z.elim
  have yes : Graupel.Solver.Hosted (prfs F true) := Graupel.Solver.hosted fun _ => inferInstanceAs (Countable Key)
  have no : Graupel.Solver.Hosted (prfs F false) := Graupel.Solver.hosted fun z => Top.countable_prf z.2
  refine (named E L kem F C B.shadow).1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (congrArg₂ (· - ·)
    (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm (one _ _ _ _ _ _ _ _ _ _ _ _ _ (k a)).1.symm))) (sum_congr rfl fun l _ => ?_))
  exact congrArg abs (congrArg₂ (· - ·) (yes _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm (no _ _ _ _ _ _ _ _ _ _ _ _ (p l a)).1.symm)
end Graupel.Reshare.Release.Solver
