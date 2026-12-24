import Graupel.Proof.Resharing.NumThrough
import Graupel.Proof.Top.NumSolvers
import Graupel.Statement.Resharing.Costs
open Common.Hop Graupel.Proof Graupel.Reductions Graupel.Solver
/-! # Graupel across resharing: the counts of the reductions' calls -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays byMark sided costs_call costs_map costs_then costs_add costs_ite costs_elim costs_each costs_via costs_serve costs_drawn costs_sample)
open Graupel.Proof.Solver (oracles messages own_oracles own_messages)
open Graupel.Solver (Counted shaped_profile calls_closed)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK Q Z α β : Type} {R : Q → Type} {V : Z → Type} {b d e k p s : ℕ}
attribute [local irreducible] rings

/-! ## The players and the stores -/
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (moment : Moment)
theorem pays_players {fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans β}
    (h : ∀ f g, Law.Calls (fun _ => true) (fin f g) 4) : Pays (players F C fin) (·.2.rate b e) d
      (fun x => if x.isOracle then d else max (8960 * d + 14504 * b) (512 * e + d)) (d * 3) (d * 4) := by
  refine ⟨fun _ => costs_map (costs_via (w := fun _ => d) (fun z => costs_call _ le_rfl)
    (Whole.costs_of_calls (c := fun _ => true) (fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩) fun _ => (mul_one d).ge)), fun x t => ?_,
    fun f g => costs_via (w := fun _ => d) (fun z => costs_call _ le_rfl)
      (Whole.costs_of_calls (h f g) fun _ => (mul_one d).ge)⟩
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_map (costs_serve ?_ (rated_core ..) _)) costs_pure
    rintro (z | (x | x) | x) l
    exacts [costs_map (costs_call _ le_rfl), costs_pure, costs_pure, by
      rcases x with _ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _ <;> exact costs_map (costs_call _ le_rfl)]
  · exact costs_pure
  · exact x.elim
theorem calls_verdict (P f g) : Law.Calls (fun _ => true) (verdict F moment P f g) 4 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem pays_stores {ν : (z : Z) → PMF (V z)} {level strict use} {fin : α → Vault L kem.CT → β} {w : Q → ℕ}
    (h : ∀ n o x, Whole.Costs (sided w d) (use n o x) s) :
    Pays (stores F C (R := R) ν level strict use fin) w d (·.2.rate s (2 * s)) 0 0 :=
  ⟨fun _ => costs_map (costs_closed _), fun x t => costs_map (costs_vault (k := 0) (fun _ => costs_map (costs_sample _))
    (fun _ _ => costs_pure) h (by omega) le_rfl x t.2), fun _ _ => costs_pure⟩
theorem pays_toKem : Pays (toKem F C) (fun _ => p) d (·.2.rate d (p + 2 * d)) 0 0 :=
  ⟨fun _ => costs_map (costs_closed _), fun x t => costs_map (costs_vault (k := p) (fun _ => costs_call _ le_rfl)
    (fun _ _ => costs_call _ le_rfl) (fun _ _ _ => costs_call _ le_rfl) le_rfl le_rfl x t.2), fun _ _ => costs_pure⟩
theorem profile_players {I : Type} {fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans α}
    (B : Layer (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α I R β) :
    ((players F C fin).comp B).Profile Move.isOracle (fun _ => false) fun _ => 1 := by
  refine Pass.profile_comp (o' := fun _ => false) (c := fun _ => 1) (c' := id) ?_ nofun
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨_, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩

namespace Solver
theorem pays_capsules : Pays (capsules F C moment) (fun _ => p) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * d) (512 * (p + 2 * d) + d)) (0 + d * 3) (d * 4 + 0) :=
  (pays_players F C (calls_verdict F moment _)).comp (pays_toKem F C)
theorem pays_prf (level) (l : p ≤ s) (l' : d ≤ s) : Pays (prf F C moment level) (fun _ => p) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * s) (512 * (2 * s) + d)) (0 + d * 3) (d * 4 + 0) :=
  (pays_players F C (calls_verdict F moment _)).comp (pays_stores F C fun _ _ _ =>
    costs_ite (fun _ => costs_call _ l) (costs_call _ l'))
theorem pays_collision : Pays (toCollision F C) (fun _ => 0) d
    (fun x => if x.isOracle then d else max (8960 * d + 14504 * 0) (512 * (2 * 0) + d)) (0 + d * 3) (d * 4 + 0) :=
  (pays_players F C fun _ _ => by exact trivial).comp (pays_stores F C fun _ _ _ => costs_sample _)
variable (A : Adversary F)
theorem run_central : (central F C).run A = Reshare.central F C A :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))
theorem run_tableless : (tableless F C).run A = Reshare.tableless F C A :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_fresh : (freshBlocks F C).run A = Reshare.freshBlocks F C A :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_opening : (opening F C).run A = toOpening.run (Reshare.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_circular : (circular F C).run A = toCircular.run (Reshare.central F C A) :=
  (composes ..).trans (congrArg _ (run_central F C A))
theorem run_generator : (generator F C).run A = (toBlocks caps engine).run (Reshare.tableless F C A) :=
  (composes ..).trans (congrArg _ (run_tableless F C A))
theorem run_lock (m) : (lock F C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Reshare.freshBlocks F C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F C A))))
theorem run_forger : (forger F C).run A = (toForger caps engine).run (Reshare.freshBlocks F C A) :=
  (composes ..).trans (congrArg _ (run_fresh F C A))
theorem run_capsules : (capsules F C moment).run A = (toKem F C).run (caller F C moment A) := composes ..
theorem run_prf (level) : (prf F C moment level).run A = (toPrf F C level).run (caller F C moment A) := composes ..
theorem named : Named := fun _ _ _ F C moment A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger, run_capsules, run_prf]
  exact ⟨rfl, rfl, rfl⟩

/-! ## The layers below the game on single attempts -/
theorem pays_central : Pays (central F C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 8960 * 2 + 112 * 50752 + 46928 * 1)
    (134 + (265 + (396 + (50752 + (3 * 2 + 50752))))) (0 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  have w := pays_toWide (F := F) (C := C) (d := 2) (g := 50752) (s := 1)
  rw [show rateBelow (E := E) (T := L.t 0) (N := L.n 0) (C := bad C 0) 2 50752 = byMark Whole.Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (central F C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp profile_toWide a.1) b.1) e.1) f.1
theorem profile_forger : (forger F C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F C) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile forger_shaped)) fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : _root_.Graupel.Solver.Counted (central F C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F C, rfl⟩, (pays_central F C).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E C) (rosters E C) (links F C) (2 ^ 32) Sign.Output Sign.Output
    fun a _ _ => a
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
    _root_.Graupel.Solver.Counted (forger F C) Move.isOracle (fun _ => true) A 2 (6000000 * (M + 2) + 18 * (14336 * (M + 2) + 266 + 2)) :=
  (counted_fresh F C sends).1.comp (counted_fresh F C sends).2 (shaped_profile forger_shaped) rfl forger_shaped.2
theorem asks_capsules (x) : Asks ((capsules F C moment).run A x) (2 ^ 9 * (M + 2)) :=
  Pass.sends_layer (profile_players F C _) ((pays_capsules F C moment (d := 0) (p := 1)).own (k := 2 ^ 9) sends
    (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) x
theorem asks_prf (level) : Asks ((prf F C moment level).run A ()) (2 ^ 14 * (M + 2)) :=
  Pass.sends_layer (profile_players F C _) ((pays_prf F C moment (d := 0) (p := 1) level le_rfl zero_le_one).own (k := 2 ^ 14)
    sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> exact le_rfl) (by omega)) ()
omit sends
attribute [local irreducible] Law.Calls
variable (A)
theorem asks_below : Asks ((opening F C).run A ()) 1 ∧ Asks ((circular F C).run A ()) 1 ∧
    Asks ((generator F C).run A ()) (2 ^ 64) ∧ ∀ m, Asks ((lock F C m).run A ()) (2 ^ 60 * 768 * 64) := by
  simp only [run_opening, run_circular, run_generator, run_lock]
  exact ⟨opening_asks _, circular_asks _, (Sign.profiles caps engine).2.2.2.2.1.2 (Reshare.tableless F C A) (),
    fun m => lock_asks _ m _⟩
theorem costs : Costs := fun _ _ _ F C moment A qH M b => by
  obtain ⟨u, v, w, y⟩ := asks_below F C A
  refine ⟨asks_capsules F C moment fun x => (b x).2, asks_prf F C moment fun x => (b x).2, u, v, w, y, fun x => ?_⟩
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F C) (by decide) (Proof.Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E L kem F C moment B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, pGen, pLock, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F C sends
  have told := told_central F C sends
  have two : _root_.Graupel.Solver.Counted (tableless F C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2.1 told3
  have a : _root_.Graupel.Solver.Counted (opening F C) _ _ _ _ _ := one.comp told (shaped_profile opening_shaped.1) rfl opening_shaped.1.2
  have b : _root_.Graupel.Solver.Counted (circular F C) _ _ _ _ _ := one.comp told (shaped_profile circular_shaped.1) rfl circular_shaped.1.2
  have g : _root_.Graupel.Solver.Counted (generator F C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen.1) rfl pGen.1.2
  have e (m) : _root_.Graupel.Solver.Counted (lock F C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 pLock.2.2)
  have t : _root_.Graupel.Solver.Counted (capsules F C moment) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_players F C _, rfl⟩, (pays_capsules F C moment (d := 1) (p := 0)).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have u (level) : _root_.Graupel.Solver.Counted (prf F C moment level) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_players F C _, rfl⟩, (pays_prf F C moment (d := 1) (p := 0) level zero_le_one le_rfl).own (k := 2 ^ 15) sends
      (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : _root_.Graupel.Solver.Counted (toCollision F C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_players F C _, rfl⟩, (pays_collision F C (d := 1)).own (k := 2 ^ 15) sends (fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  obtain ⟨a', b', g', e'⟩ := asks_below F C B.shadow
  exact ⟨v.row caps' (by omega) fun _ => calls_closed _, t.row caps' (by omega) (asks_capsules F C moment sends),
    fun level => (u level).row caps' (by omega) fun _ => asks_prf F C moment sends level, a.row caps' (by omega) fun _ => a',
    b.row caps' (by omega) fun _ => b', g.row caps' (by omega) fun _ => g', fun m => (e m).row caps' (by omega) fun _ => e' m,
    (counted_forger F C sends).row caps' (by omega) fun _ => calls_none _, fun a n m => by
      simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F C) caps' (by decide)⟩
end Solver
end Graupel.Reshare
