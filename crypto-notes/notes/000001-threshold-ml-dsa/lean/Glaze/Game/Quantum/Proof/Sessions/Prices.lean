import Glaze.Game.Quantum.Proof.Sessions.Funds
import Glaze.Game.Quantum.Statement.Sessions
import Glaze.Game.Proof.Sessions.CountsStage
import JointTest.Quantum.Proof.Lifts
/-! # Sessions against quantum calls: the four layers of a solver, with their profiles and prices -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Paid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Function Classical JointTest
open Finset hiding image
open Sess
variable {Γ : Setting}

/-! ## The translator -/
section Translator
variable {h o b p : ℕ} {s : Notes Γ}
theorem costs_down (x : Move (scheme Γ)) : Costs (price (moveWeight h o b) p) (down x) (moveWeight h o b x) := Costs.call le_rfl
theorem costs_mine (z : Mine Γ) : Costs (price (moveWeight h o b) p) (mine z) p := Costs.call le_rfl
theorem costs_theirs (z : Ora Γ) : Costs (price (moveWeight h o b) p) (theirs z) o := Costs.call le_rfl
theorem costs_ideal (a) (x : Ask Γ) : Costs (price (moveWeight h o b) p) (down (.ideal a x)) 0 := Costs.call le_rfl
theorem costs_fetch (id : B32) (k : ℕ) (i : Party Γ.ρ) (sd : B32) : Costs (price (moveWeight h o b) p) (fetch id k i sd) (o + Γ.ρ.K * o) :=
  Costs.bind (costs_theirs _) fun _ => Costs.bind_free (Costs.each fun _ => costs_theirs _) fun _ => Costs.pure
theorem costs_read (z : Ora Γ) : Costs (price (moveWeight h o b) p) (s.read z) (p + p) := by
  cases z
  · exact Costs.elim ((costs_mine _).mono (by omega)) fun _ => Costs.pure
  · exact Costs.elim ((costs_mine _).bind fun _ => (costs_mine _).map) fun _ => Costs.pure
  all_goals exact (costs_mine _).mono (by omega)
theorem costs_echo (y : Said Γ) (x : Op Γ) :
    Costs (price (moveWeight h o b) p) (s.echo y x) ((⟨h, p + p, 0, 0, 0, 0, 0⟩ : Weights).at x) := by
  cases x
  · exact costs_down _
  · exact costs_read _
  · exact Costs.pure
  · exact (costs_ideal ..).map
  all_goals exact Costs.pure
variable (U : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (run : ℕ)
theorem costs_before (x : In Γ) : Costs (price (moveWeight h o b) p) (s.before U i run x) (Γ.ρ.N * (o + Γ.ρ.K * o + (p + p))) := by
  cases x <;> simp only [Notes.before] <;> try exact Costs.pure
  · split
    · refine Costs.ite (Costs.map ((Costs.foldlM (a := o + Γ.ρ.K * o + (p + p)) (fun r l => ?_) _).mono (by simp))) Costs.pure
      exact Costs.ite (Costs.bind (Costs.elim (costs_fetch ..).map fun _ => Costs.pure) fun _ =>
        ((costs_mine _).mono (by omega)).bind_free fun _ => Costs.pure) Costs.pure
    · exact Costs.pure
  · split
    · exact Costs.mono (Costs.bind_free (Costs.forMembers fun _ => costs_read _) fun _ => Costs.pure) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))
    · exact Costs.pure
  · split
    · exact Costs.free_bind (Costs.forMembers (a := 0) fun _ => Costs.elim Costs.pure fun _ => costs_ideal ..) fun _ => Costs.pure
    · exact Costs.pure
theorem costs_after (x x' : In Γ) (y : Said Γ) : Costs (price (moveWeight h o b) p) (s.after U i run x x' y)
    (o + Γ.ρ.K * o + (2 * h + (p + o)) + (Γ.ρ.N * o + Γ.ρ.N * p)) := by
  unfold Notes.after
  split
  · exact Costs.pure
  · split
    · exact Costs.mono (Costs.bind (costs_fetch ..) fun _ => Costs.bind (Costs.digest (a := h) (fun _ => costs_down _) ..) fun _ =>
        Costs.bind (costs_mine _) fun _ => Costs.bind_free (costs_theirs _) fun _ => Costs.pure) (Nat.le_add_right ..)
    · exact Costs.pure
  · exact Costs.pure
  · split
    · exact Costs.mono (Costs.bind (Costs.masks fun _ => costs_theirs _) fun _ =>
        Costs.bind_free (Costs.masks fun _ => costs_mine _) fun _ => Costs.pure) (Nat.le_add_left ..)
    · exact Costs.pure
  · exact Costs.pure
theorem costs_follow {f : ℕ} (hf : Weights.Under ⟨h, p + p, 0, 0, 0, 0, 0⟩ Γ.ρ f) (x) (y : Said Γ) :
    Costs (price (moveWeight h o b) p) (s.follow i run x y) f := ((costs_control hf ..).via (costs_echo y)).map
/-- A step costs the step below, the work before and after it, and the run of the control part. -/
theorem flat_translator {f b' : ℕ} (α : Type) (hf : Weights.Under ⟨h, p + p, 0, 0, 0, 0, 0⟩ Γ.ρ f)
    (hb : Γ.ρ.N * (o + Γ.ρ.K * o + (p + p)) + (b + (o + Γ.ρ.K * o + (2 * h + (p + o)) + (Γ.ρ.N * o + Γ.ρ.N * p) + f)) ≤ b') :
    Flat (translator U α) (moveWeight h o b) p (moveWeight h (p + p) b') o := by
  refine ⟨fun _ => (costs_theirs _).map, fun x s => ?_, fun _ _ => Costs.pure⟩
  rcases x with (x | z) | ⟨i, run, t | x⟩ | i | ⟨a, x⟩
  · exact (costs_down _).map
  · exact (costs_read _).map
  · refine Costs.bind_le (b := f) (costs_down _) (fun y => ?_) (show b + f ≤ b' by omega)
    cases y; exacts [Costs.pure, (costs_follow _ _ hf ..).map]
  · refine Costs.bind_le (costs_before ..) (fun ⟨x', s⟩ => ?_) hb
    cases x'; · exact Costs.pure
    refine Costs.bind (costs_down _) fun y => ?_
    cases y; exacts [Costs.pure, (costs_after ..).bind fun _ => (costs_follow _ _ hf ..).map]
  · exact (costs_down _).map
  · cases a <;> cases x <;> first
      | exact Costs.map (costs_ideal ..)
      | exact Costs.map (n := 0) (Costs.elim (Costs.map (costs_ideal ..)) fun _ => costs_ideal ..)
/-- Marks the calls of `H`. -/
def isHash : Move (scheme Γ) → Bool | .oracle (.inl _) => true | _ => false
theorem weigh_read (z : Ora Γ) (k : ℕ) : Weigh isHash k (s.read z) 2 := by
  cases z
  · simp only [Notes.read]; cases (s.opened _).filter _; exacts [⟨one_le_two, fun _ => trivial⟩, trivial]
  · simp only [Notes.read]; cases (s.opened _).filter _; exacts [⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, trivial]
  all_goals exact ⟨one_le_two, fun _ => trivial⟩
theorem profile_translator (α : Type) : (translator U α).Profile Move.isOracle isHash (max · 2) := by
  rintro ((x | z) | _ | _ | _) s hx
  · exact ⟨down (.oracle (.inl x)), rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · exact ⟨Notes.read s z, rfl, fun k => Pass.weigh_mono (weigh_read z k) (le_max_right ..)⟩
  all_goals cases hx
end Translator

/-! ## The other layers -/
variable (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) {α J β : Type}
theorem run_filler (A : Adversary (scheme Γ) α) : (plain (filler n C)).run A = fill (model Γ n.Qa n.Qs) C A :=
  (JointTest.Quantum.Proof.plain_run _ A).trans (funext fun ⟨_, _⟩ => by
    simp only [_root_.Quantum.Code.run, filler, fill, pure_bind, map_eq_pure_bind])
theorem run_simulator (B) : (plain (simulator n U j)).run B = simulate U n.Z j n.Qa n.Qs B := by
  refine (JointTest.Quantum.Proof.plain_run _ B).trans (funext fun o => ?_)
  refine congrArg (Prog.ask _) (funext fun k => congrArg (Prog.draw _) (funext fun K => ?_))
  exact (_root_.Quantum.Lifting.carried (fun u : Public × Deal Γ.ρ × Sess.Keys Γ => simulating U n.Z j n.Qa n.Qs u.1 u.2.1 u.2.2) (k, o, K) _ _
    fun (f : Forgery (types Γ)) _ => pure (f.msg, f.sig)).symm
theorem run_ending {T : JointTest.Test} (N : JointTest.Test.Counts) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) (B) :
    (plain (ending N pre last)).run B = JointTest.Quantum.solver N pre last B := by
  refine (JointTest.Quantum.Proof.plain_run _ B).trans (funext fun i => congrArg (Prog.draw _) (funext fun y => ?_))
  refine .trans ?_ (Law.map_bind Prod.fst _ _).symm
  exact (_root_.Quantum.Lifting.carried (K := T.Open × Public) (R := Two (fun _ : Bytes => Out) T.Reply)
    (σ := ((ℕ → Option T.Plan) × ℕ) × List Bytes × KeyOnly.Table) (fun u => simHost (T.bare u.1 N) u.2) y _ _ fun r s => last r s.1.2).symm
theorem profile_filler : (plain (filler (α := α) n C)).Profile Move.isOracle Move.isOracle id := JointTest.Quantum.Proof.profile_plain <| by
  rintro (x | _ | _ | _) s hx
  · exact .inr ⟨.oracle x, id, rfl, rfl⟩
  all_goals cases hx
theorem profile_simulator : (plain (simulator n U j)).Profile isHash Sum.isLeft id := JointTest.Quantum.Proof.profile_plain <| by
  rintro ((x | _) | _ | _ | _) s hx
  · exact .inr ⟨.inl x, id, rfl, rfl⟩
  all_goals cases hx
theorem profile_ending {T : JointTest.Test} (N : JointTest.Test.Counts) (pre : J → PMF (T.Open × Public)) (last : Bytes × Sig → Public → P β) :
    (plain (ending N pre last)).Profile Sum.isLeft (fun _ => true) id := JointTest.Quantum.Proof.profile_plain <| by
  rintro (x | x) s hx
  · cases e : s.2.2.2 x with
    | none => exact .inr ⟨x, id, rfl, by simp only [ending, simHost, KeyOnly.read, e]; rfl⟩
    | some z => exact .inl ⟨z, by simp only [ending, simHost, KeyOnly.read, e]; rfl⟩
  · cases hx
theorem costs_filling {h o b : ℕ} (hb : (honest Γ.ρ h o).Under Γ.ρ b) (M : Model (scheme Γ)) (x g) :
    Costs (moveWeight h o b) (filling M C x g) (moveWeight h o b x) := by
  rcases x with x | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.bind_free (Costs.elim (Costs.map (Costs.call le_rfl)) fun s => Costs.sample_bind fun _ => Costs.map
      (costs_obey i (Costs.map (Costs.serve (costs_operate h o _ i) (costs_control hb ..) _)))) fun _ => Costs.pure) Costs.pure
  · exact Costs.pure
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) Costs.pure
theorem flat_filler {h o b p : ℕ} (hb : (honest Γ.ρ h o).Under Γ.ρ b) :
    Flat (plain (filler (α := α) n C)) (moveWeight h o b) p (moveWeight h o b) 0 :=
  ⟨fun _ => Costs.pure, fun x s => costs_via (costs_filling C hb _ x s), fun _ _ => Costs.pure⟩
theorem flat_simulator {b p : ℕ} (hb : (veiled Γ.ρ 1 0).Under Γ.ρ b) :
    Flat (plain (simulator n U j)) (coreWeight U n.Z 1 0 0) p (moveWeight 1 0 b) 0 :=
  ⟨fun _ => ⟨le_rfl, fun _ _ _ => trivial⟩, fun x s => costs_via (costs_simulating U n.Z j 1 0 hb _ _ _ _ _ x s.2).map, fun _ _ => Costs.pure⟩
open JointTest.Proof in
/-- The simulator of attempts pays from the debt of the attempts. -/
theorem fund_ending (pre : J → PMF (Deal Γ.ρ × Public)) {last : Bytes × Sig → Public → P β} {e : ℕ}
    (he : ∀ r k, Law.Calls (fun _ => true) (last r k) e) (p : ℕ) :
    Fund (plain (ending (T := Γ.test U n.Z) n.counts pre last)) (fun _ => 1) p (coreWeight U n.Z 1 0 0)
      (fun s m => Capped n.counts s.2.1.1 ∧ debt n.counts s.2.1.1 + e ≤ m) ((64 * (n.L + 1) + 2) * n.Qa + e) := by
  refine ⟨fun i y _ => ⟨fun _ _ => rfl, ?_⟩, ⟨fun s m m' h l => ⟨h.1, h.2.trans l⟩, fun x s m h => pays_via (Pays.map ?_)⟩,
    fun r s m h => costs_via ((Costs.of_marked (he ..) 1).mono (by omega))⟩
  · simp [debt, JointTest.Proof.owed, Numbers.counts, mul_comm]
  · rcases x with x | x
    · have c : Costs (fun _ => 1) (KeyOnly.read s.2.2.2 x) 1 := Costs.elim (Costs.call le_rfl) fun _ => Costs.pure
      exact Pays.map ((Pays.of_costs (b := m) c le_rfl).imp fun _ _ l => ⟨h.1, h.2.trans l⟩)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.2
      have z : coreWeight U n.Z 1 0 0 (.inr x) = 0 := by rcases x with _ | ⟨_, x⟩; rfl; cases x <;> rfl
      rw [z, Nat.zero_add, Nat.add_assoc]
      exact (pays_of_spends (JointTest.Quantum.Proof.spends_host n.counts s.1.1 s.1.2 x s.2 h.1 (e + d))).imp fun r m l =>
        ⟨l.1, (Nat.add_le_add_left (Nat.le_add_right ..) _).trans l.2⟩
end Glaze.Game.Quantum.Sessions.Paid
