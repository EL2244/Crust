import Graupel.Turns.Whole.Proof.CostsLayers
/-! # Graupel with tokens: the counts of the quantum reductions -/
open Common.Hop Graupel.Proof
noncomputable section
namespace Graupel.Turns.Whole.Solver
open Classical Function Common Common.Threshold
open Common (Layer Sends onBelow)
open Graupel.Proof.Hops.Tool Graupel.Proof.Two
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_via costs_serve)
open Graupel.Proof.Solver (oracles own_messages)
open Graupel.Proof.Sign.Tokens (flag)
open Graupel.Solver (shaped_profile Counted)
open Priced
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The goal reads four values of the hash for the signature, and two for each message that a command named. -/
theorem calls_clean (f) (g : Conf F Z) : Law.Calls (fun _ => true) (clean F Z f g) (4 + 2 * g.log.events.length) := by
  have all {γ δ : Type} (p : γ → Prog Oracle Oracle.Ans δ) (two : ∀ m, Law.Calls (fun _ => true) (p m) 2) (l : List γ) :
      Law.Calls (fun _ => true) (l.mapM p) (2 * l.length) := by
    induction l with
    | nil => trivial
    | cons m l ih => rw [List.mapM_cons]; exact calls_le (two m) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
  refine calls_add (Law.calls_map.2 ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩)
    fun _ => Law.calls_map.2 (calls_le (m := 0) (all _ (fun _ => ?_) _) (fun _ => trivial) ?_)
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩
  · exact (Nat.add_zero _).trans_le (Nat.mul_le_mul_left _ (List.length_filterMap_le ..))
variable {A : Adversary F Z (Forgery types)} {M : ℕ} (sends : Sends Move.isOracle A M)
include sends
theorem counted_pairs {win : Goal (scheme F Z) (Forgery types)}
    (few : ∀ f g, Law.Calls (fun _ => true) (win f g) (4 + 2 * g.log.events.length)) : Counted (toPairPrf F Z C win) Move.isOracle (fun _ => false) A 1 (2 ^ 14 * (M + 2)) := by
  have side (z : Oracle) : Proof.Whole.Costs (sided (fun _ : PairCall => 0) 1)
    (call (Sum.inr z) : Prog _ (Two PairCall.Ans Oracle.Ans) _) 1 := costs_call _ le_rfl
  have mark : ∀ y : PairCall ⊕ Oracle, (oracles (fun _ => false) y).toNat ≤ sided (fun _ => 0) 1 y := by rintro (_ | _) <;> simp
  refine ⟨⟨fun _ => 1, ?_, rfl⟩, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ A M sends).2.1
    (fun (s : Conf F Z × Unit) m => 8962 * m + 2 * s.1.log.events.length + 4) _ ⟨fun _ => ?_, fun x s m hx => ?_, fun a s m => ?_⟩⟩
  · rintro (z | _ | _ | _) ⟨g, u⟩ hx <;> try cases hx
    exact ⟨_, Functor.map_map .., fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · refine Pass.spends_up (spends_of (n := 1 * 3) (P := fun y => y.2.1.log.events.length ≤ 128)
      ((costs_map (Priced.costs_opening fun z => side (.inl z))).calls mark) ?_) (by omega) fun y _ j u l => by omega
    refine Proof.Text.leaves_then (leaves_opening F Z C _) fun y u => ?_
    simpa [u.1.1] using Finset.card_le_univ C
  · refine Pass.spends_up (spends_of (n := 8960) (P := fun y => y.2.1.log.events.length ≤ s.1.log.events.length + 1)
      (Proof.Whole.Costs.calls ?_ mark) ?_) (by omega) fun y _ j u l => by omega
    · dsimp only [toPairPrf, playing]
      refine (Priced.costs_hosting (d := 1) (n := 8960) (fun z _ _ => costs_map (side z)) (fun _ _ _ _ _ => costs_map ?_) x s).mono
        (if_neg hx).le
      refine (costs_via (costs_routed (d := 1) (e := 0) (a := 0) _ side ?_ ?_) (rate_step ..)).mono (by omega)
      exacts [fun _ _ _ => costs_call _ le_rfl, fun _ _ _ => costs_map (costs_call _ le_rfl)]
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact (hx rfl).elim
    · dsimp only [toPairPrf, playing]
      rw [show s = (s.1, s.2) from rfl, hosting_step]
      split_ifs
      exacts [leaves_map _ fun _ => le_rfl, Nat.le_succ _]
    · exact Nat.le_succ _
    · exact x.elim
  · exact Law.calls_map.2 (Law.calls_mono (n := 1 * (4 + 2 * s.1.log.events.length))
      (calls_via (few a s.1) fun _ => calls_one _) (by omega))
theorem counted_collision : Counted (toCollision F Z C) Move.isOracle (fun _ => false) A 1 (2 ^ 15 * (M + 2)) := by
  have side (z : Cell) : Proof.Whole.Costs (sided (fun _ : Empty => 0) 1)
    (call (Sum.inr z) : Prog _ (Two Nothing Cell.Ans) _) 1 := costs_call _ le_rfl
  have pays : Pays (toCollision (α := Forgery types) F Z C) (fun _ => 0) 1 (fun x => if x.isOracle then 1 else 16424) (1 * 3) 0 := by
    refine ⟨fun _ => costs_map (Priced.costs_opening fun z => side (.inl (.inl z))), fun x s => ?_, fun _ _ => trivial⟩
    dsimp only [toCollision]
    refine Priced.costs_hosting (fun z _ _ => costs_map (side (.inl z))) (fun _ _ _ _ _ => ?_) x s
    refine costs_serve (w := rate 1 1 1) (fun x _ => costs_map (costs_routed _ (fun z => side (.inl z)) ?_ ?_ x)) (rate_step ..) _
    exacts [fun _ _ _ => side _, fun _ _ _ => costs_map (side _)]
  refine ⟨⟨fun _ => 1, ?_, rfl⟩, pays.own (k := 2 ^ 15) sends (fun x hx => by simp [hx]) (by rintro (_ | _) <;> simp) (by omega)⟩
  rintro (z | _ | _ | _) ⟨g, u⟩ hx <;> try cases hx
  exact ⟨_, Functor.map_map .., fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
omit sends
attribute [local irreducible] Law.Calls
theorem lifted : Lifted := fun E F Z C B q d h M caps' sends => by
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  have pLock := Sign.Tokens.lock_shaped caps engine
  have pGen := (Sign.Tokens.blocks_shaped caps engine).1
  have pForger := LastMessage.forger_shaped caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have fit := fit_watching (F := F) (Z := Z) (C := C)
  have one := counted_carried flag fit sends
  have told := told_carried flag fit sends
  obtain ⟨two, told2⟩ := counted_tableless flag fit sends
  obtain ⟨three, told3⟩ := counted_fresh flag fit sends
  have four := three.comp told3 (shaped_profile pLock.1) rfl pLock.1.2
  have told4 := own_messages (shaped_profile pLock.1) pLock.2 told3
  have a : Counted (opening F Z C) _ _ _ _ _ := one.comp told (shaped_profile Sign.Tokens.opening_shaped.1) rfl Sign.Tokens.opening_shaped.1.2
  have b : Counted (circular F Z C) _ _ _ _ _ := one.comp told (shaped_profile Sign.Tokens.circular_shaped.1) rfl Sign.Tokens.circular_shaped.1.2
  have g : Counted (generator F Z C) _ _ _ _ _ := two.comp told2 (shaped_profile pGen) rfl pGen.2
  have e (m) : Counted (lock F Z C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have f : Counted (forger F Z C) _ _ _ _ _ := (counted_fresh none fit sends).1.comp (counted_fresh none fit sends).2
    (shaped_profile pForger) rfl pForger.2
  have p : (forger F Z C).Profile Move.isOracle (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp (profile_fresh none fit) (shaped_profile pForger)) fun k => by omega
  refine ⟨(counted_pairs F Z C sends (calls_clean F Z)).row caps' (by omega) fun _ => ?_,
    (counted_collision F Z C sends).row caps' (by omega) fun _ => Graupel.Solver.calls_closed _,
    a.row caps' (by omega) ?_, b.row caps' (by omega) ?_, g.row caps' (by omega) ?_, fun m => (e m).row caps' (by omega) ?_,
    f.row caps' (by omega) fun _ => _root_.Common.calls_none _, fun a n m => ?_⟩
  · exact Priced.asks_pairs _ sends
  · rw [run_opening F Z C B.shadow]; exact fun _ => Sign.Tokens.opening_asks _
  · rw [run_circular F Z C B.shadow]; exact fun _ => Sign.Tokens.circular_asks _
  · rw [run_generator F Z C B.shadow]; exact fun _ => asks_blocks F Z C _
  · rw [run_lock F Z C B.shadow]; exact fun _ => asks_lock F Z C _ m
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ B 1 q d h 2 1 n m a p caps' (by decide)
end Graupel.Turns.Whole.Solver
