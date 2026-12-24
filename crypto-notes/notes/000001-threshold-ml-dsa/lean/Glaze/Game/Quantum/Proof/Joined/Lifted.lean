import Glaze.Game.Quantum.Proof.Joined.Layers
/-! # The join with the engine: the adversary over ideal coins, the game and the solvers -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine
open Moulin.Engine (Setup Face After Crs Top Mid)
open MoulinUnaided.EngineWire (Suite naming)
open MoulinUnaided.EngineWire.Join (netMark calls_wire calls_compiling)
open MoulinUnaided.Joined (via_calls Cnt cnt_crs)
open MoulinUnaided.JoinedReal (cnt_trapdoors cnt_shared)
open OnWire (limits)
open Sess (Costs)
open Sessions (Paid.Flat Paid.Fund Paid.price)

theorem flat_compiler {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (b : F.Q → Bool) (t : Bool) (p : ℕ) :
    Paid.Flat (plain (compiler (α := α) Φ)) (fun y => (netMark b t y).toNat) p (MoulinUnaided.EngineWire.Join.weight b t) 0 :=
  flat_plain (fun _ => trivial) (fun x _ => Costs.map (Costs.serve
    (fun y z => costs_of_calls' ((calls_compiling limits _ y z).mono (one_mul _).le).law) (costs_of_calls' (calls_wire limits _ x _).law) _)) fun _ _ => trivial
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
section
variable (c : Move P.scheme → Bool) (t : Bool) (p : ℕ)
attribute [local irreducible] Moulin.Engine.crs MoulinUnaided.Engine.Shared.trapdoors MoulinUnaided.Engine.Shared.answer in
theorem flat_simulator : let d : (rest C R M).Call → Bool := Sum.elim c fun _ => t
    Paid.Flat (MoulinUnaided.Engine.Shared.simulator (α := Forgery (types Γ)) (F := (rest C R M).face) (naming limits _) (rules r))
      (fun y => (d y).toNat) p (fun y => (netMark (F := (rest C R M).face) d t y).toNat) 0 := by
  intro d
  let e : Top (rest C R M).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {u : Mid (rest C R M).face β} {m} (h : Cnt e u m) : Costs (Paid.price (fun y => (d y).toNat) p) (Moulin.Engine.inIdeal u) m :=
    (costs_of_calls' (o := onBelow d) (via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h)).of_le
      fun | .inl _ => le_rfl | .inr z => z.elim
  exact ⟨fun _ => ideal (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoors (fun _ _ => rfl) _).bind (m := 0) fun _ => trivial),
    fun x _ => ideal (.map _ (cnt_shared (F := (rest C R M).face) (e := e) (b := d) (t := t) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun v y => ⟨le_rfl, fun _ => trivial⟩) _ _ _ _ _ _ x _)), fun _ _ => trivial⟩
attribute [local irreducible] layout named in
theorem flat_translation (h : ∀ z, c (.ideal none z) = t) : Paid.Flat (plain (translation M C R)) (fun y => (c y).toNat) p
    (fun y => (Sum.elim c (fun _ => t) y).toNat) 0 := by
  refine flat_plain (fun _ => trivial) (fun x w => ?_) fun _ _ => trivial
  rcases x with x | ⟨_ | v, _ | _⟩
  · cases x
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · simp only [translation, OnEngine.translator]; split_ifs; exacts [fun _ _ => trivial, trivial]
  · trivial
  · trivial
  · simp only [translation, OnEngine.translator]; split_ifs; exacts [⟨(h _).symm ▸ le_rfl, fun _ => trivial⟩, trivial]
theorem fund_overCoins (h : ∀ z, c (.ideal none z) = t) : Paid.Fund (overCoins M Φ r) (fun y => (c y).toNat) p
    (MoulinUnaided.EngineWire.Join.weight (F := (rest C R M).face) (Sum.elim c fun _ => t) t) (fun _ _ => True) 0 :=
  (flat_compiler Φ _ t p).comp ((flat_simulator c t p).comp (flat_translation c t p h).fund)
end

variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l : ℕ} (u : 𝒜.Counts q d h l)
section
variable {ι G β : Type} {RG : G → Type} {L : Surround M Φ ι RG β} {a : G → Bool} {c : ℕ → ℕ} (pr : L.Profile OnWire.isOracle a c) (one : c 1 ≤ 1)
include pr one
theorem pointwise_held : Law.Pointwise (Sum.elim OnWire.isOracle fun _ => true) (Sum.elim a fun _ => true) 1 ((holding' ν).comp L).host :=
  pointwise_of (Pass.profile_comp (profile_holding ν) pr) (max_le one le_rfl)
include u
theorem runs : 𝒜.Runs ν L a q d := by
  refine ⟨fun i => ?_, through_meets (pointwise_held ν pr one) u.1⟩
  have := through_same (pointwise_held ν pr one) u.1 i
  rwa [composes, holding_run] at this
end
include u
attribute [local irreducible] unfolded Law.Calls Sess.Costs in
theorem lifted_counts : (𝒜.lifted ν r).Counts q d h (2 * l) := by
  refine ⟨through_caps (pointwise_held ν (profile_overCoins (M := M) (Φ := Φ) (r := r)) le_rfl) u.1 fun j => Costs.calls ?_, fun j => Costs.calls ?_⟩
  · have := costs_unfolded ((flat_holding ν _ 1).comp (fund_overCoins (M := M) (Φ := Φ) (r := r) Move.isOracle false 1 fun _ => rfl))
      (fun i => (costs_of_calls' (u.1.2 i).skel).of_le fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) j
    rw [Nat.zero_add] at this
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
  · have := costs_unfolded ((flat_holding ν _ 0).comp (fund_overCoins (M := M) (Φ := Φ) (r := r) (!Move.isOracle ·) true 0 fun _ => rfl))
      (fun i => (Costs.of_marked (u.2 i) 2).of_le fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _) j
    rw [Nat.zero_add] at this
    rw [Networked.lifted, through_skel]
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
theorem lifted_same (x) : Same (OnWire.reduce r (𝒜.plays ν) x) ((𝒜.lifted ν r).plays (liftedLaw (M := M) (Φ := Φ) ν r) x) :=
  run_overCoins (M := M) (Φ := Φ) (r := r) ▸ (runs ν u profile_overCoins le_rfl).1 x
omit u
theorem lifted : Lifted := by
  refine ⟨fun Γ P M C R Φ r => ⟨run_overCoins, ?_⟩, fun _ _ _ _ _ _ _ _ _ ν _ _ _ _ _ u => ⟨lifted_counts ν u, lifted_same ν u⟩⟩
  convert pointwise_of (profile_overCoins (M := M) (Φ := Φ) (r := r)) le_rfl using 1
  funext y
  rcases y with _ | z | z | z
  exacts [rfl, z.elim, z.elim, z.elim]
theorem advantage_same {A B : Adversary P.scheme (Forgery (types Γ))} (e : ∀ x, Same (A x) (B x)) : OnEngine.advantage M C A = OnEngine.advantage M C B := by
  refine Prog.Same.pr (.left (.right _ fun y => Prog.Same.serve (e _) _ _) _) _
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery OnEngine.advantage in
theorem toCoins_of (h : OnWire.ToCoins) : ToCoins := fun Γ P M C R Φ r _ _ ν _ _ _ _ _ u m g row few b =>
  advantage_same (lifted_same ν u) ▸ (h Γ P M C R Φ r _ m g row few b).1
attribute [local irreducible] Layer.run Env.law OnWire.chance in
theorem wirePlayed : WirePlayed := by
  intro Γ P M C R Φ r Z V ν 𝒜 q d h l u L L'
  have run := runs ν u (L := L) (Pass.profile_comp (Pass.profile_comp profile_opened (profile_hashing Φ _)) (profile_keying Φ _)) le_rfl
  refine ⟨fun A => (run_game ..).symm, run, tabled_random _ _, fun T => ?_⟩
  exact (run_game Φ (rules r) ((rest C R M).after layout) (𝒜.plays ν)).symm.trans (pr_born P.ν (run.1 ()) run.2 T)
theorem wireCovers : WireCovers := fun Γ P M C R Φ A h l c => by
  let 𝒜 : Networked M Φ Nothing := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1,
    fun i => _root_.Quantum.after (JointTest.Quantum.Proof.up (A i)) .ret⟩
  have up {o o'} (e : ∀ x, o' (.inl x) = o x) {i k} (h : Law.Calls o (A i) k) : Law.Calls o' (JointTest.Quantum.Proof.up (A i)) k :=
    via_calls (c := o) (c' := o') (h := fun y => call (R := Two _ Nothing) (.inl y)) (fun x => And.intro (congrArg Bool.toNat (e x)).le fun _ => trivial) h
  refine ⟨𝒜, funext fun i => ?_, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (up (fun _ => rfl) (c i).1) le_rfl
    fun _ _ _ => trivial)⟩, fun i => ?_⟩
  · exact (congrArg (aside _) ((shadow_after ..).trans (bind_ret _))).trans (JointTest.Quantum.Proof.aside_up ..)
  · have := up (o' := Sum.elim OnWire.isMove fun _ => false) (fun _ => rfl) (c i).2
    rw [Nat.mul_div_cancel_left _ two_pos] at this
    exact (congrArg (Law.Calls _ · l) ((skel_after ..).trans (bind_ret _))).mpr this
theorem engineSolvers : EngineSolvers := by
  refine ⟨fun G F Φ α ρ K A => ⟨fun ι L => by rw [composes, run_compiler], run_prf .., run_hash ..⟩, fun Γ P M C R Φ r Z V ν 𝒜 q d h l u => ?_⟩
  have lattice {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept) := runs ν u (Pass.profile_comp profile_compiler (profile_under (r := r) pre post accept)) le_rfl
  exact ⟨fun _ => lattice .., fun _ _ => ⟨lattice .., fun _ => lattice .., lattice .., lattice ..⟩,
    runs ν u (Pass.profile_comp profile_opened (profile_hashing Φ _)) le_rfl, runs ν u (Pass.profile_comp profile_opened (profile_finding Φ _)) le_rfl⟩
end Glaze.Game.Quantum.Joining
