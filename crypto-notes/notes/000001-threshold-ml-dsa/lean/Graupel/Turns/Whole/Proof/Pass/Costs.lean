import Graupel.Turns.Whole.Proof.CostsWays
import Graupel.Turns.Whole.Proof.Opening.Costs
import Graupel.Turns.Whole.Proof.Pass.Counts
import Graupel.Turns.Whole.Statement.Pass.Costs
/-! # Graupel with tokens, the count at a pass: the counts of the reductions -/
open Common.Hop Graupel.Proof Graupel.Reductions
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Function Common Common.Threshold
open Graupel.Proof.Hops.Tool Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Whole (sided costs_call costs_map costs_via)
open Graupel.Proof.Solver (oracles own_messages)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Proof.Text (map_twice map_then then_map then_assoc)
open Graupel.Solver (shaped_profile Counted)
open Graupel.Release (recorded)

/-! ## A record changes no call of the problem -/
section
variable {I Q α β γ I' Q' α' β' ν : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
/-- The run of the layer up to its last step. -/
def early (A : I → Prog Q R β) (i : I') := (L.first i >>= fun y => (A y.1).serve L.host y.2).serve (keeps L.ν) fun _ => none
theorem run_early (A : I → Prog Q R α) (i) :
    L.run A i = Prod.fst <$> (early L A i >>= fun r => (L.last r.1.1 r.1.2).serve (keeps L.ν) r.2) :=
  congrArg _ ((congrArg (Prog.serve _ · _) (then_assoc ..).symm).trans (Law.serve_bind ..))
theorem early_recorded (start : ν) (next) (last : β → L.σ → ν → Prog (Q' ⊕ L.Z) (Two R' L.V) β') (A : I → Prog Q R γ) (i) :
    early L A i = (fun r => ((r.1.1, r.1.2.1), r.2)) <$> early (recorded L start next last) A i := by
  refine Eq.trans (congrArg (Prog.serve _ · _) ?_) (Proof.Text.serve_map _ _ (fun r : γ × L.σ × ν => (r.1, r.2.1)) _)
  refine Eq.symm ((then_map ..).trans ((map_then ..).trans (congrArg _ (funext fun y => ?_))))
  exact Out.serve_onto (H := (recorded L start next last).host) Prod.fst (fun x s => (map_twice ..).trans (id_map _)) (A y.1) (y.2, start)
theorem only_front {P : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Only P (p >>= f)) : Only P p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_front {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {n} (h : Law.Calls c (p >>= f) n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- A program that calls private oracles alone makes no call below. -/
theorem only_aside {Y : Type} {V : Y → Type} {law : (y : Y) → PMF (V y)} {p : Prog (Q ⊕ Y) (Two R V) α} (h : Only (·.isRight) p) (T) :
    Only (fun _ => False) (p.serve (keeps law) T) := by
  refine Crew.Only.served (J := fun _ => True) h ?_ T trivial
  rintro (x | y) T u -
  · cases u
  · refine ⟨?_, leaves_true _⟩
    cases e : T y <;> simp only [keeps, e]
    exacts [fun _ => trivial, trivial]
end
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))
theorem last_aside (f s T) : Only (fun _ => False) (((toPairPrf F Z C).last f s).serve (keeps Oracle.dist) T) :=
  only_aside (Only.map ((only_true _).via fun _ _ => only_call rfl)) T
theorem early_pairs : early (Whole.toPairPrf F Z C (barred F Z (α := Forgery types))) A () =
    (fun r => ((r.1.1, r.1.2.1), r.2)) <$> early (toPairPrf F Z C) A () :=
  early_recorded (Whole.toPairPrf F Z C (barred F Z (α := Unit))) ..
variable {F Z C A} in
theorem only_pairs {P : PairCall → Prop} (h : Only P ((Whole.toPairPrf F Z C (barred F Z)).run A ())) :
    Only P ((toPairPrf F Z C).run A ()) := by
  have front := (congrArg (Only P) (early_pairs F Z C A)).mp (only_front (only_front ((congrArg (Only P) (run_early _ A ())).mp h)))
  exact (congrArg (Only P) (run_early _ A ())).mpr
    (Only.map ((only_front front).bind fun r => (last_aside F Z C ..).mono fun _ u => u.elim))
variable {A} in
theorem asks_pairs {M} (b : Sends Move.isOracle A M) : Asks ((toPairPrf F Z C).run A ()) (2 ^ 13 * M) := by
  have front := (congrArg (Asks · _) (early_pairs F Z C A)).mp (calls_front (calls_front
    ((congrArg (Asks · _) (run_early _ A ())).mp (Priced.asks_pairs (C := C) (barred F Z) b))))
  refine (congrArg (Asks · _) (run_early _ A ())).mpr (Law.calls_map.2 (calls_add (m := 0) (calls_front front) fun r => ?_))
  exact @Ways.calls_only _ _ _ _ (fun _ => isTrue id) _ (last_aside F Z C r.1.1 r.1.2 r.2)
theorem asks_blocks : Asks ((toBlocks caps engine).run (Opening.tableless F Z C A flag) ()) (2 ^ 64) := blocks_sends caps engine _ ()
attribute [local irreducible] Law.Calls in
theorem costs : Costs := fun E F Z C A qH M b => by
  refine ⟨asks_pairs F Z C fun i => (b i).2, Ways.calls_only (only_pairs (Ways.named_pairs _ A)), opening_asks _, circular_asks _,
    asks_blocks F Z C A, fun m => lock_asks _ m _, fun x => ?_⟩
  have one := under (counts_toWide (C := C)) (by decide) ⟨fun i => (b i).1, fun i => (b i).2⟩
  exact Law.calls_mono (under_shaped (LastMessage.forger_shaped caps engine) (by decide) (fresh_limits none one) x) (by omega)

namespace Solver
open Whole.Solver (counted_carried told_carried counted_tableless counted_fresh profile_fresh counted_collision)
open Opening.Solver (carried_eq tableless_eq fit_toWide)
theorem run_opening : (opening F Z C).run A = toOpening.run (Opening.carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_circular : (circular F Z C).run A = toCircular.run (Opening.carried F Z C A flag) :=
  (composes ..).trans (congrArg _ (carried_eq F Z C A flag))
theorem run_generator : (generator F Z C).run A = (toBlocks caps engine).run (Opening.tableless F Z C A flag) :=
  (composes ..).trans (congrArg _ (tableless_eq F Z C A flag))
theorem run_lock (m) : (lock F Z C m).run A = (Lock.reduction (Sign.setup caps engine) m).run
    ((toLock caps engine).run (Opening.freshBlocks F Z C A flag)) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (Opening.Solver.fresh_eq F Z C A flag))))
theorem run_forger : (forger F Z C).run A = (LastMessage.toForger caps engine).run (Opening.freshBlocks F Z C A none) :=
  (composes ..).trans (congrArg _ (Opening.Solver.fresh_eq F Z C A none))
theorem named : Named := fun _ F Z C A => by
  simp only [run_opening, run_circular, run_generator, run_lock, run_forger]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem calls_last (l f) (g : Conf F Z) : Law.Calls (fun _ => true) (clean F Z l f g) (4 + 2 * g.log.events.length) := by
  have all {γ δ : Type} (p : γ → Prog Oracle Oracle.Ans δ) (two : ∀ m, Law.Calls (fun _ => true) (p m) 2) (l : List γ) :
      Law.Calls (fun _ => true) (l.mapM p) (2 * l.length) := by
    induction l with
    | nil => trivial
    | cons m l ih => rw [List.mapM_cons]; exact calls_le (two m) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
  refine calls_add (Law.calls_map.2 ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩)
    fun _ => Law.calls_map.2 (calls_le (m := 0) (all _ (fun _ => ?_) _) (fun _ => trivial) ?_)
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  · exact (Nat.add_zero _).trans_le (Nat.mul_le_mul_left _ (List.length_filterMap_le ..))
theorem profile_forger : (forger F Z C).Profile Move.isOracle (fun _ => true) (max · 2) :=
  profile_mono (Hop.Pass.profile_comp (profile_fresh none fit_toWide) (shaped_profile (LastMessage.forger_shaped caps engine)))
    fun k => by omega
variable {A} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_pairs : Counted (toPairPrf F Z C) Move.isOracle (fun _ => false) A 1 (2 ^ 14 * (M + 2)) := by
  have side (z : Oracle) : Proof.Whole.Costs (sided (fun _ : PairCall => 0) 1)
    (call (Sum.inr z) : Prog _ (Two PairCall.Ans Oracle.Ans) _) 1 := costs_call _ le_rfl
  have mark : ∀ y : PairCall ⊕ Oracle, (oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by rintro (_ | _) <;> simp
  refine ⟨⟨fun _ => 1, Release.recorded_profile ?_ fun x _ _ _ hx => (by cases x <;> first | rfl | cases hx), rfl⟩,
    (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.1
    (fun (s : (Conf F Z × Unit) × List Entry) m => 8962 * m + 2 * s.1.1.log.events.length + 4) _
    ⟨fun _ => Law.spends_map.2 ?_, fun x s m hx => Law.spends_map.2 ?_, fun a s m => ?_⟩⟩
  · rintro (z | _ | _ | _) ⟨g, u⟩ hx <;> try cases hx
    exact ⟨_, Functor.map_map .., fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · refine Hop.Pass.spends_up (spends_of (n := 1 * 3) (P := fun y => y.2.1.log.events.length ≤ 128)
      ((costs_map (Priced.costs_opening fun z => side (.inl z))).calls mark) ?_) (by omega) fun y _ j u l => by dsimp only; omega
    refine Proof.Text.leaves_then (leaves_opening F Z C _) fun y u => ?_
    simpa [u.1.1] using Finset.card_le_univ C
  · refine Hop.Pass.spends_up (spends_of (n := 8960) (P := fun y => y.2.1.log.events.length ≤ s.1.1.log.events.length + 1)
      (Proof.Whole.Costs.calls ?_ mark) ?_) (by omega) fun y _ j u l => by dsimp only; omega
    · dsimp only [Whole.toPairPrf, playing]
      refine (Priced.costs_hosting (d := 1) (n := 8960) (fun z _ _ => costs_map (side z)) (fun _ _ _ _ _ => costs_map ?_) x s.1).mono
        (if_neg hx).le
      refine (costs_via (Priced.costs_routed (d := 1) (e := 0) (a := 0) _ side ?_ ?_) (Priced.rate_step ..)).mono (by omega)
      exacts [fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact (hx rfl).elim
    · dsimp only [Whole.toPairPrf, playing]
      rw [show s.1 = (s.1.1, s.1.2) from rfl, hosting_step]
      split_ifs
      exacts [leaves_map _ fun _ => le_rfl, Nat.le_succ _]
    · exact Nat.le_succ _
    · exact x.elim
  · exact Law.calls_map.2 (Law.calls_mono (n := 1 * (4 + 2 * s.1.1.log.events.length))
      (calls_via (calls_last F Z s.2 a s.1.1) fun _ => calls_one _) (by omega))
theorem counted_forger : ∃ n, n + 8 ≤ 2 ^ 24 * (M + 2) ∧ Counted (forger F Z C) Move.isOracle (fun _ => true) A 2 n :=
  have p := LastMessage.forger_shaped caps engine
  ⟨_, by omega, (counted_fresh none fit_toWide sends).1.comp (counted_fresh none fit_toWide sends).2 (shaped_profile p) rfl p.2⟩
theorem counted_generator : ∃ n, n ≤ 2 ^ 24 * (M + 2) ∧ Counted (generator F Z C) Move.isOracle (fun _ => false) A 2 n :=
  have p := blocks_shaped caps engine
  ⟨_, by omega, (counted_tableless flag fit_toWide sends).1.comp (counted_tableless flag fit_toWide sends).2
    (shaped_profile p) rfl p.2⟩
omit sends
attribute [local irreducible] Law.Calls
theorem lifted : Lifted := fun E F Z C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pLock := lock_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have fit := fit_toWide (F := F) (Z := Z) (C := C)
  have one := counted_carried flag fit sends
  have told := told_carried flag fit sends
  obtain ⟨three, told3⟩ := counted_fresh flag fit sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Counted (opening F Z C) _ _ _ _ _ := one.comp told (shaped_profile opening_shaped) rfl opening_shaped.2
  have b : Counted (circular F Z C) _ _ _ _ _ := one.comp told (shaped_profile circular_shaped) rfl circular_shaped.2
  obtain ⟨_, lg, g⟩ := counted_generator F Z C sends
  have e (m) : Counted (lock F Z C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨_, lf, f⟩ := counted_forger F Z C sends
  refine ⟨(counted_pairs F Z C sends).row caps' (by omega) fun _ => asks_pairs F Z C sends,
    (counted_collision F Z C sends).row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    f.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · rw [run_opening F Z C B.shadow]; exact fun _ => opening_asks _
  · rw [run_circular F Z C B.shadow]; exact fun _ => circular_asks _
  · rw [run_generator F Z C B.shadow]; exact fun _ => asks_blocks F Z C _
  · rw [run_lock F Z C B.shadow]; exact fun _ => lock_asks _ m _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a (profile_forger F Z C) caps' (by decide)
end Solver
end Graupel.Turns.Whole.Pass
