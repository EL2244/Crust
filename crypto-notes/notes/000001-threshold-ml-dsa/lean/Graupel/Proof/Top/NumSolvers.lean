import Common.Hops.Proof.Mono
import Graupel.Proof.SolverJoin
import Graupel.Proof.Top.NumCosts
import Graupel.Proof.Top.NumCostsPrf
import Graupel.Proof.Top.NumCostsSis
import Graupel.Statement.Solvers
open Common.Hop Graupel.Proof Graupel.Reductions
/-! # Graupel: the counts of the quantum reductions -/
noncomputable section
namespace Graupel.Solver
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages own_oracles own_messages lifts Lifts)
section
variable {I Q α I' Q' α' I'' Q'' α'' X : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {o : Q → Bool}
  {o' : Q' → Bool} {o'' : Q'' → Bool} {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {A : I → Prog Q R α}
  {k n m w : ℕ}
theorem shaped_profile {data : L.σ → X} {c Inv} (h : Sign.Shaped L o o' data c Inv w) : L.Profile o o' c :=
  let ⟨⟨_, r⟩, _⟩ := h; fun x s hx => ⟨_, r.host s x hx, fun k => r.weigh _ x k hx⟩
/-- The weight of a call, and the layer's own calls of oracles. -/
def Counted (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (A : I → Prog Q R α) (k n : ℕ) : Prop :=
  (∃ c, L.Profile o o' c ∧ c 1 = k) ∧ L.Own o (oracles o') A n
theorem Counted.comp {c' Inv} (h : Counted L o o' A k n) (told : L.Own o (messages o') A m) (pr : L'.Profile o' o'' c')
    (one : c' 1 = 1) (st : L'.Steps o' (oracles o'') Inv w) : Counted (L.comp L') o o'' A k (n + w * (m + 2)) :=
  let ⟨⟨c, p, e⟩, mine⟩ := h
  ⟨⟨_, Pass.profile_comp p pr, by rw [one, e]⟩, own_oracles pr one.le st mine told⟩
theorem Counted.row {B : Quantum.Attacker I Q R α} {q d h own : ℕ} (u : Counted L o o' B.shadow k n) (caps : B.Caps o 1 q d h)
    (room : n ≤ own) (sends : Sends o' (L.run B.shadow) m) (a) : Lifts L o' B a k q d (own + k * h) m := by
  obtain ⟨⟨_, p, rfl⟩, mine⟩ := u
  simpa only [one_mul] using lifts p caps mine sends a (Nat.add_le_add_right room _)
theorem calls_closed {R : Empty → Type} {mark : Empty → Bool} (p : Prog Empty R α) : Law.Calls mark p 0 := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b
  | ask x f ih => exact x.elim
end
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (A : Adversary F T N)
theorem run_tableless : (tableless F T N C).run A = Graupel.tableless F T N C A :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_fresh : (freshBlocks F T N C).run A = Graupel.freshBlocks F T N C A :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_opening : (opening F T N C).run A = toOpening.run (Graupel.central F T N C A) :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_circular : (circular F T N C).run A = toCircular.run (Graupel.central F T N C A) :=
  (composes ..).trans (congrArg _ (central_eq F T N C A).symm)
theorem run_generator : (generator F T N C).run A = (toBlocks caps engine).run (Graupel.tableless F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A))
theorem run_lock (m) : (lock F T N C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Graupel.freshBlocks F T N C A)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A))))
theorem run_forger : (forger F T N C).run A = (toForger caps engine).run (Graupel.freshBlocks F T N C A) :=
  (composes ..).trans (congrArg _ (run_fresh F T N C A))
theorem named : Named := fun _ F T N C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem profile_forger : (forger F T N C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  let ⟨core, mid, _⟩ := Sign.profiles caps engine
  profile_mono (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (profile_central F T N C) (shaped_profile core.1))
    (shaped_profile mid.1)) (shaped_profile forger_shaped)) fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_central : Counted (central F T N C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) :=
  ⟨⟨_, profile_central F T N C, rfl⟩, (pays_central F T N C).own sends (k := 6000000) (fun x hx => by simp [hx])
    (by rintro (y | y); exacts [(Bool.toNat_le _).trans (ite_self 1).ge, le_rfl]) (by omega)⟩
theorem told_central : (central F T N C).Own Move.isOracle (messages Sign.Call.isOra) A (14336 * (M + 2) + 262) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have := own_messages f.1 f.2.2.1 (own_messages e.1 e.2.2.1 (own_messages b.1 b.2.2.1 (own_messages a.1 a.2.2.1
    ((Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).1 _ _ (tallied_toWide (F := F) (T := T) (N := N) (C := C)).2.2.1))))
  exact (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.2 _ _ (by omega) this
theorem counted_fresh : Counted (freshBlocks F T N C) Move.isOracle Sign.Call.isOra A 2 (6000000 * (M + 2)) ∧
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
    Counted (forger F T N C) Move.isOracle (fun _ => true) A 2 (6000000 * (M + 2) + 18 * (14336 * (M + 2) + 266 + 2)) :=
  (counted_fresh F T N C sends).1.comp (counted_fresh F T N C sends).2 (shaped_profile forger_shaped) rfl forger_shaped.2
omit sends
attribute [local irreducible] Law.Calls
theorem _root_.Graupel.Top.costs : Costs := fun _ F T N C A qH M b => by
  refine ⟨asks_prf F T N .opened C A M fun x => (b x).2, asks_sub F T N C A, asks_circ F T N C A, asks_blocks F T N C A,
    asks_lock F T N C A, fun x => ?_⟩
  rw [← run_forger]
  exact Law.calls_mono (calls_layer (k := 2) (profile_forger F T N C) (by decide) (Solver.own_weaker
    (by rintro (_ | _) _ <;> rfl) (counted_forger F T N C fun x => (b x).2).2) (fun x => (b x).1) x) (by omega)
theorem lifted : Lifted := fun E F T N C B q d h M caps' sends => by
  obtain ⟨pCore, -, -, -, pGen, pLock, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C sends
  have told := told_central F T N C sends
  have two : Counted (tableless F T N C) _ _ _ _ _ := one.comp told (shaped_profile pCore.1) rfl pCore.1.2
  have told2 : (tableless F T N C).Own _ _ _ _ := own_messages (shaped_profile pCore.1) pCore.2 told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2.1 told3
  have a : Counted (opening F T N C) _ _ _ _ _ := one.comp told (shaped_profile opening_shaped.1) rfl opening_shaped.1.2
  have b : Counted (circular F T N C) _ _ _ _ _ := one.comp told (shaped_profile circular_shaped.1) rfl circular_shaped.1.2
  have g : Counted (generator F T N C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen.1) rfl pGen.1.2
  have e (m) : Counted (lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 pLock.2.2)
  have u : Counted (toPrf F T N .opened C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 14 * (M + 2)) := ⟨⟨_, profile_toPrf F T N .opened C, rfl⟩,
    (pays_toPrf F T N .opened C (d := 1) (e := 0)).own (k := 2 ^ 14) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Counted (toCollision F T N C) Move.isOracle (fun _ => false) B.shadow 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, profile_toCollision F T N C, rfl⟩, (pays_toCollision F T N C (d := 1)).own (k := 2 ^ 15) sends (fun x hx => by simp [hx])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  refine ⟨u.row caps' (by omega) fun _ => asks_prf F T N .opened C _ M sends, v.row caps' (by omega) fun _ => calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    (counted_forger F T N C sends).row caps' (by omega) fun _ => calls_none _, fun a n m => ?_⟩
  · rw [run_opening F T N C B.shadow]; exact fun _ => asks_sub F T N C _
  · rw [run_circular F T N C B.shadow]; exact fun _ => asks_circ F T N C _
  · rw [run_generator F T N C B.shadow]; exact fun _ => asks_blocks F T N C _
  · rw [run_lock F T N C B.shadow]; exact fun _ => asks_lock F T N C _ m
  · simpa only [one_mul] using Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F T N C) caps' (by decide)
end Graupel.Solver
