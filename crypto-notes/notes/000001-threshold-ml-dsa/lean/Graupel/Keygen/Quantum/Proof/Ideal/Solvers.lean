import Graupel.Keygen.Quantum.Proof.Ideal.Front
import Graupel.Keygen.Quantum.Proof.Ideal.Behind
import Graupel.Proof.IdealKeygen.Corollaries
/-! # The solvers of the signing bound, behind the reduction for key generation -/
noncomputable section
namespace Graupel.Keygen.Quantum.Ideal
open Classical Common Common.Threshold Common.Hop Whole
open Whole.Counting
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages own_messages)
variable (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)

theorem sends_tied {A : Whole.Adversary T N C loads F} {M : ℕ} (u : Sends (isOracle T N F) A M) :
    Sends (IdealKeygen.isOracle F T N) (tied T N C loads F A) (M + 1) := fun y => by
  refine calls_aside _ (calls_le (first_calls T N C loads F (j := 1) (fun _ => le_rfl) y) (fun _ => calls_add (m := 0)
    (serve_one (fun x s => ?_) (u _) _) fun _ => by trivial) (by omega))
  refine Law.calls_mono (host_calls T N C loads F (c := (!IdealKeygen.isOracle F T N ·)) (k := 0) (k' := 1) (j := 1) (fun _ => le_rfl)
    (fun _ => le_rfl) le_rfl (fun x => by cases x <;> simp [Move.isOracle]) x s) ?_
  cases isOracle T N F x <;> exact le_rfl
theorem sends_untied {A : Whole.Adversary T N C loads F} {M : ℕ} (u : Sends (isOracle T N F) A M) :
    Sends (IdealKeygen.isOracle F T N) (untied T N C loads F A) (M + 1) :=
  reseeded_calls T N F _ (fun s t x b => (IdealKeygen.Tied.exchange_calls F T N s t x b).2) (sends_tied T N C loads F u)

open IdealKeygen IdealKeygen.Solver in
attribute [local irreducible] Layer.Own Law.Calls in
/-- The counts of the seven solvers around any program with M messages. -/
theorem rows {B : IdealKeygen.Adversary F T N} {M : ℕ} (sends : Sends (IdealKeygen.isOracle F T N) B M) :
    let Row {I Q α : Type} {R : Q → Type} (L : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) I R α) (o : Bool) (k : ℕ) : Prop :=
      Graupel.Solver.Counted L (IdealKeygen.isOracle F T N) (fun _ => o) B k (7000000 * (M + 2))
    Row (IdealKeygen.toPrf F T N C) false 1 ∧ Row (IdealKeygen.toCollision F T N C) false 1 ∧ Row (IdealKeygen.Solver.opening F T N C) false 2 ∧
    Row (IdealKeygen.Solver.circular F T N C) false 2 ∧ Row (IdealKeygen.Solver.generator F T N C) false 2 ∧ (∀ m, Row (IdealKeygen.Solver.lock F T N C m) false 2) ∧
    Row (IdealKeygen.Solver.forger F T N C) true 2 := by
  have up {I Q α : Type} {R : Q → Type} {L : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) I R α} {o k n}
      (h : Graupel.Solver.Counted L (IdealKeygen.isOracle F T N) o B k n) (l : n ≤ 7000000 * (M + 2)) :
      Graupel.Solver.Counted L (IdealKeygen.isOracle F T N) o B k (7000000 * (M + 2)) :=
    ⟨h.1, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B M sends).2.2 _ _ l h.2⟩
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  have one := counted_central F T N C sends
  have told := told_central F T N C sends
  have two : Graupel.Solver.Counted (IdealKeygen.Solver.tableless F T N C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.core_stepped rfl
  have told2 : (IdealKeygen.Solver.tableless F T N C).Own _ _ _ _ := own_messages IdealKeygen.core_stepped.1 IdealKeygen.core_sends told
  obtain ⟨three, told3⟩ := counted_fresh F T N C sends
  have four := Tamper.Solver.below three told3 IdealKeygen.lock_stepped.1 rfl
  have told4 := own_messages IdealKeygen.lock_stepped.1.1 IdealKeygen.lock_stepped.2 told3
  have a : Graupel.Solver.Counted (IdealKeygen.Solver.opening F T N C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.opening_stepped rfl
  have b : Graupel.Solver.Counted (IdealKeygen.Solver.circular F T N C) _ _ _ _ _ := Tamper.Solver.below one told IdealKeygen.circular_stepped rfl
  have g : Graupel.Solver.Counted (IdealKeygen.Solver.generator F T N C) _ _ _ _ _ := Tamper.Solver.below two told2 IdealKeygen.blocks_stepped rfl
  have e (m) : Graupel.Solver.Counted (IdealKeygen.Solver.lock F T N C m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  have u : Graupel.Solver.Counted (IdealKeygen.toPrf F T N C) (IdealKeygen.isOracle F T N) (fun _ => false) B 1 (2 ^ 14 * (M + 2)) :=
    ⟨⟨_, IdealKeygen.profile_toPrf F T N C, rfl⟩, (IdealKeygen.pays_toPrf F T N C (d := 1) (e := 0)).own (k := 2 ^ 14) sends
      (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  have v : Graupel.Solver.Counted (IdealKeygen.toCollision F T N C) (IdealKeygen.isOracle F T N) (fun _ => false) B 1 (2 ^ 15 * (M + 2)) :=
    ⟨⟨_, IdealKeygen.profile_toCollision F T N C, rfl⟩, (IdealKeygen.pays_toCollision F T N C (d := 1)).own (k := 2 ^ 15) sends
      (by rintro ((x | _) | _) hx; exacts [(if_neg hx).trans_le (by norm_num), Nat.zero_le _, Nat.zero_le _])
      (by rintro (_ | _) <;> simp) (by omega)⟩
  exact ⟨up u (by omega), up v (by omega), up a (by omega), up b (by omega), up g (by omega), fun m => up (e m) (by omega),
    up (counted_forger F T N C sends) (by omega)⟩

open IdealKeygen IdealKeygen.Solver in
attribute [local irreducible] Layer.Own Law.Calls Graupel.Solver.Counted Proof.Solver.Lifts in
/-- The rows behind a layer D whose run is that of untied around a program with M' messages. -/
theorem lifted_rows {I Q α : Type} {R : Q → Type} {D : Layer I R α (Given E) (IdealKeygen.Reply F T N) (Forgery types)} {o j k w m}
    {𝒜 : _root_.Quantum.Attacker I Q R α} {q d h M M' n : ℕ} (pass : Passes D o (IdealKeygen.isOracle F T N) k w m)
    (pr : D.Profile o (IdealKeygen.isOracle F T N) (max · j)) (low : 1 ≤ j) (high : j ≤ 2) (u : Program.Quantum.Counts 𝒜 o q d h M)
    (sends : Sends (IdealKeygen.isOracle F T N) (D.run 𝒜.shadow) M') (room : 2 * (w * (M + 2)) + 7000000 * (m * (M + 2) + 2) + 8 ≤ n) :
    Rows C F D 𝒜 j q d h n (2 ^ 14 * (M' + 2)) := by
  obtain ⟨-, ⟨_, calls⟩, _, sent⟩ := pass
  have own := Pass.owns _ _ _ _ _ _ _ _ D o
  have count {I Q α : Type} {R : Q → Type} {L : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) I R α} {b : Bool} {i k : ℕ}
      (one : 1 ≤ i) (two : i ≤ 2) (same : max i j = k) (e : ∀ B, Sends (IdealKeygen.isOracle F T N) B (m * (M + 2)) →
        Graupel.Solver.Counted L (IdealKeygen.isOracle F T N) (fun _ => b) B i (7000000 * (m * (M + 2) + 2))) :
      ∃ c, c + 8 ≤ n ∧ Graupel.Solver.Counted (D.comp L) o (fun _ => b) 𝒜.shadow k c :=
    ⟨_, (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ two) _) _).trans room,
      same ▸ counted_behind pr one ((own _ _ M u.2).1 _ _ calls) ((own _ _ M u.2).1 _ _ sent) e⟩
  have row {I Q α : Type} {R : Q → Type} {L : Layer (Given E) (IdealKeygen.Reply F T N) (Forgery types) I R α} {b : Bool} {k c : ℕ}
      (e : ∃ c, c + 8 ≤ n ∧ Graupel.Solver.Counted (D.comp L) o (fun _ => b) 𝒜.shadow k c)
      (s : Sends (fun _ => b) (L.run (D.run 𝒜.shadow)) c) (a) :
      Proof.Solver.Lifts (D.comp L) (fun _ => b) 𝒜 a k q d (n + k * h) c := by
    obtain ⟨_, l, e⟩ := e
    refine e.row u.1 (by omega) ?_ a
    rwa [composes]
  have one := max_eq_right low
  have two := max_eq_left high
  have blocks := count one_le_two le_rfl two fun _ s => (rows T N C F s).2.2.2.2.1
  have forges := count one_le_two le_rfl two fun _ s => (rows T N C F s).2.2.2.2.2.2
  have profile : (D.comp (IdealKeygen.Solver.forger F T N C)).Profile o (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp pr (profile_forger F T N C)) fun k => by omega
  refine ⟨row (count le_rfl one_le_two one fun _ s => (rows T N C F s).1) fun _ => IdealKeygen.asks_prf F T N C _ _ sends,
    row (count le_rfl one_le_two one fun _ s => (rows T N C F s).2.1) fun _ => Graupel.Solver.calls_closed _,
    row (count one_le_two le_rfl two fun _ s => (rows T N C F s).2.2.1) ?_,
    row (count one_le_two le_rfl two fun _ s => (rows T N C F s).2.2.2.1) ?_, row blocks fun _ => IdealKeygen.telling_asks F T N C _,
    fun i => row (count one_le_two le_rfl two fun _ s => (rows T N C F s).2.2.2.2.2.1 i) ?_,
    row forges fun _ => _root_.Common.calls_none _, fun a n m => ?_,
    Standard.solved u.1 forges profile (blocks.imp fun _ e => ⟨by omega, e.2⟩) ?_⟩
  · rw [run_opening]; exact fun _ => IdealKeygen.opening_asks _
  · rw [run_circular]; exact fun _ => IdealKeygen.circular_asks _
  · rw [run_lock]; exact fun _ => lock_asks _ i _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ 𝒜 1 q d h 2 1 n m a profile u.1 (by decide)
  · erw [composes]; exact IdealKeygen.telling_asks F T N C _
attribute [local irreducible] Rows
theorem solvers : Solvers := fun T N C loads E F 𝒜 q d h M u => by
  obtain ⟨same, pass⟩ := named T N C loads E F
  exact lifted_rows T N C F pass (profile_front T N C loads F) le_rfl one_le_two u (same _ ▸ sends_untied T N C loads F u.2) (by omega)
theorem behind : Behind := fun T N C loads E F _ _ _ _ D o k w m 𝒜 q d h M M' p pr u s => by
  obtain ⟨same, pass⟩ := named T N C loads E F
  refine lifted_rows T N C F (p.comp pass) (profile_mono (Pass.profile_comp pr (profile_front T N C loads F)) fun k => by omega) one_le_two le_rfl u ?_
    (by nlinarith [Nat.zero_le (m * M)])
  rw [composes, same]
  exact sends_untied T N C loads F s
end Graupel.Keygen.Quantum.Ideal
