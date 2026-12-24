import Glaze.Game.Quantum.Statement.OnNetwork
import Glaze.Game.Quantum.Proof.Joined.Lifted
/-! # The join on the engine's network: the layer, the game and the solvers -/
noncomputable section
namespace Glaze.Game.Quantum.Netting
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine Joining
open Moulin.Engine (Setup Face After Crs Top Mid)
open MoulinUnaided.Joined (via_calls Cnt cnt_crs cnt_trapdoor cnt_answer)
open JointTest.Quantum.Proof (plain_run profile_plain)
open Sess (Costs)
open Sessions (Paid.Flat Paid.Fund Paid.price)

theorem all_true {G Z : Type} : (Sum.elim (fun _ => true) fun _ => true : G ⊕ Z → Bool) = fun _ => true := funext fun y => by cases y <;> rfl
theorem run_unveiled {I Q α : Type} {R : Q → Type} (G : Common.Game I R α) (A) : (plain (unveiled G)).run A () = (· = true) <$> G.play A := by
  refine (congrFun (plain_run (unveiled G) A) ()).trans ?_
  simp only [_root_.Quantum.Code.run, unveiled, Game.play, Hop.play, _root_.map_bind]
theorem pr_unveiled {I Q α : Type} {R : Q → Type} (G : Common.Game I R α) (A) : G.chance A = (Env.random G.ν).Pr ((plain (unveiled G)).run A ()) := by
  have map (p : Prog G.Z G.V Bool) : ∀ T, lazy G.ν ((· = true) <$> p) T = (lazy G.ν p T).map (· = true) := by
    induction p with
    | ret a => exact fun _ => (PMF.pure_map (· = true) a).symm
    | draw l k ih => exact fun T => (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
    | ask z k ih =>
      intro T
      show lazy G.ν (.ask z fun v => (· = true) <$> k v) T = _
      simp only [lazy]
      split
      exacts [ih .., (congrArg _ (funext fun v => ih v _)).trans (PMF.map_bind ..).symm]
  rw [run_unveiled, Hop.plays.2, Env.Pr, law_random, map, PMF.map_apply, tsum_bool]
  simp

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R r : ℕ}
theorem run_layer : (netLayer C R M r).run = OnEngine.reduce r := funext fun A => by
  rw [netLayer, composes, run_translation]; rfl
theorem profile_simulator : (Moulin.Engine.simulator (α := Forgery (types Γ)) (F := (rest C R M).face) (rules r)).Profile OnEngine.isOracle asks id := by
  intro x s hx
  obtain ⟨z, rfl⟩ := net_oracle hx
  refine ⟨.ask (.inl (.inl (.oracle z))) fun v => .ret (some v), ?_, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  simp only [Moulin.Engine.simulator]; erw [answer_oracle]; rfl
theorem profile_layer : (netLayer C R M r).Profile OnEngine.isOracle Move.isOracle id := Pass.profile_comp profile_simulator profile_translation
theorem profile_under {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept) :
    (((draw (C := C) (R := R) (M := M)).after layout).under (rules r) pre post accept).Profile OnEngine.isOracle (fun _ => true) fun _ => 1 := by
  intro x s hx
  obtain ⟨z, rfl⟩ := net_oracle hx
  refine ⟨.ask (.inr z) fun v => .ret (some v), ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  simp only [After.under]; erw [answer_oracle]; rfl
theorem game_oracle (z : P.O) (s) : (netGame C R M r).host (.base (.inl (.oracle z))) s = .ask (.inl z) fun v : P.RO z => .ret (some v, s) := by
  simp only [netGame, plain, unveiled, After.real, After.under]; erw [answer_oracle]; rfl
theorem profile_game : (netGame C R M r).Profile OnEngine.isOracle (fun _ => true) id := by
  intro x s hx
  obtain ⟨z, rfl⟩ := net_oracle hx
  exact ⟨.ask (.inl z) fun v : P.RO z => .ret (some v), game_oracle z s, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩

section
variable (c : Move P.scheme → Bool) (t : Bool) (p : ℕ)
/-- The mark `c` on the moves of the protocol, and `t` on all others. -/
def marked : Moulin.Engine.Move (rest C R M).face → Bool | .base (.inl y) => c y | _ => t
attribute [local irreducible] Moulin.Engine.crs Moulin.Engine.trapdoor Moulin.Engine.answer in
theorem flat_simulator : let d : (rest C R M).Call → Bool := Sum.elim c fun _ => t
    Paid.Flat (Moulin.Engine.simulator (α := Forgery (types Γ)) (F := (rest C R M).face) (rules r)) (fun y => (d y).toNat) p (fun y => (marked c t y).toNat) 0 := by
  intro d
  let e : Top (rest C R M).face → Bool | .base y => d y | _ => false
  have ideal {β : Type} {u : Mid (rest C R M).face β} {m} (h : Cnt e u m) : Costs (Paid.price (fun y => (d y).toNat) p) (Moulin.Engine.inIdeal u) m :=
    (costs_of_calls' (o := onBelow d) (via_calls (fun | .base _ => ⟨le_rfl, fun _ => trivial⟩ | .draw .. => fun _ _ => trivial | .enter .. => trivial) h)).of_le
      fun | .inl _ => le_rfl | .inr z => z.elim
  refine ⟨fun _ => ideal (cnt_crs.bind (m := 0) fun _ => (cnt_trapdoor fun _ _ => rfl).bind (m := 0) fun _ => trivial), fun x _ => ideal (.map _ ?_), fun _ _ => trivial⟩
  by_cases hx : ∃ z, x = .base (.inl z)
  · obtain ⟨z, rfl⟩ := hx
    simp only [Moulin.Engine.answer]
    exact .ite (.map _ (.call le_rfl)) trivial
  · have m : marked c t x = t := by rcases x with (z | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | exact absurd ⟨z, rfl⟩ hx
    rw [m]
    refine cnt_answer (F := (rest C R M).face) (e := e) (fun _ _ => rfl) (fun v y => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => rfl) _ _ _ _ _ _ x (fun y e => ?_) _
    rcases y with z | y
    exacts [absurd ⟨z, e⟩ hx, le_rfl]
theorem fund_layer (h : ∀ z, c (.ideal none z) = t) : Paid.Fund (netLayer C R M r) (fun y => (c y).toNat) p (fun y => (marked c t y).toNat) (fun _ _ => True) 0 :=
  (flat_simulator c t p).comp (flat_translation c t p h).fund
end

variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Netted C R M V} {q d h l : ℕ} (u : 𝒜.Counts q d h l)
section
variable {ι G β : Type} {RG : G → Type} {L : NetSurround C R M ι RG β} {a : G → Bool} {c : ℕ → ℕ} (pr : L.Profile OnEngine.isOracle a c) (one : c 1 ≤ 1)
include pr one
theorem pointwise_held : Law.Pointwise (Sum.elim OnEngine.isOracle fun _ => true) (Sum.elim a fun _ => true) 1 ((holding' ν).comp L).host :=
  pointwise_of (Pass.profile_comp (profile_holding ν) pr) (max_le one le_rfl)
include u
theorem same_through (i) : Same (L.run (𝒜.plays ν) i) (aside ((holding' ν).comp L).ν ((𝒜.through ((holding' ν).comp L)).shadow i)) := by
  have := through_same (pointwise_held ν pr one) u.1 i
  rwa [composes, holding_run] at this
end
include u
theorem runs {ι G β : Type} {RG : G → Type} {L : NetSurround C R M ι RG β} {c : ℕ → ℕ} (pr : L.Profile OnEngine.isOracle (fun _ => true) c) (one : c 1 ≤ 1) :
    𝒜.Runs ν L q d := ⟨same_through ν u pr one, all_true ▸ through_meets (pointwise_held ν pr one) u.1⟩
attribute [local irreducible] unfolded Law.Calls Sess.Costs in
theorem lifted_counts : (𝒜.lifted r ν).Counts q d h l := by
  refine ⟨through_caps (pointwise_held ν (profile_layer (M := M) (C := C) (R := R) (r := r)) le_rfl) u.1 fun j => Costs.calls ?_, fun j => Costs.calls ?_⟩
  · have := costs_unfolded ((flat_holding ν _ 1).comp (fund_layer (M := M) (C := C) (R := R) (r := r) Move.isOracle false 1 fun _ => rfl))
      (fun i => (costs_of_calls' (u.1.2 i).skel).of_le fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) j
    rw [Nat.zero_add] at this
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
  · have := costs_unfolded ((flat_holding ν _ 0).comp (fund_layer (M := M) (C := C) (R := R) (r := r) (!Move.isOracle ·) true 0 fun _ => rfl))
      (fun i => (costs_of_calls' (u.2 i)).of_le fun x => by
        rcases x with (((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) j
    rw [Nat.zero_add] at this
    rw [Netted.lifted, through_skel]
    exact this.of_le fun | .inl _ => le_rfl | .inr _ => le_rfl
theorem lifted_same (x) : Same (OnEngine.reduce r (𝒜.plays ν) x) ((𝒜.lifted r ν).plays (𝒜.liftedLaw r ν) x) :=
  run_layer (M := M) (C := C) (R := R) (r := r) ▸ same_through ν u profile_layer le_rfl x
omit u
theorem lifted : NetLifted := by
  refine ⟨fun Γ P C R M r => ⟨run_layer, ?_⟩, fun _ _ _ _ _ _ _ _ ν _ _ _ _ _ u => ⟨lifted_counts ν u, lifted_same ν u⟩⟩
  convert pointwise_of (profile_layer (M := M) (C := C) (R := R) (r := r)) le_rfl using 1
  funext y
  rcases y with _ | z | z
  exacts [rfl, z.elim, z.elim]
attribute [local irreducible] OnEngine.reduce OnEngine.total OnEngine.forgery OnEngine.advantage in
theorem toCoins_of (h : OnEngine.ToCoins) : NetToCoins := fun Γ P C R M r _ _ ν _ _ _ _ _ u row few =>
  advantage_same (lifted_same ν u) ▸ (h Γ P M C R r _ row few).1
theorem forgery_eq (A : OnEngine.Attacker C R M) : OnEngine.forgery r A = (Env.random P.ν).Pr ((netGame C R M r).run A ()) := pr_unveiled ..
attribute [local irreducible] Layer.run Env.law OnEngine.forgery in
theorem played : NetPlayed := by
  refine ⟨fun Γ P C R M r => ⟨forgery_eq, inferInstanceAs (IsEmpty Empty), fun z s => ⟨rfl, game_oracle z s⟩⟩, ?_⟩
  intro Γ P C R M r Z V ν 𝒜 q d h l u L
  have run := runs ν u (profile_game (r := r)) le_rfl
  exact ⟨run, tabled_random _ _, fun T => (forgery_eq _).trans (pr_born P.ν (run.1 ()) (all_true.symm ▸ run.2) T)⟩
theorem covers : NetCovers := fun Γ P C R M A h l c => by
  let 𝒜 : Netted C R M Nothing := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1,
    fun i => _root_.Quantum.after (JointTest.Quantum.Proof.up (A i)) .ret⟩
  have up {o o'} (e : ∀ x, o' (.inl x) = o x) {i k} (h : Law.Calls o (A i) k) : Law.Calls o' (JointTest.Quantum.Proof.up (A i)) k :=
    via_calls (c := o) (c' := o') (h := fun y => call (R := Two _ Nothing) (.inl y)) (fun x => And.intro (congrArg Bool.toNat (e x)).le fun _ => trivial) h
  refine ⟨𝒜, funext fun i => ?_, ⟨by simp [𝒜, mass], fun i => caps_after.2 (Law.spends_of_calls (up (fun _ => rfl) (c i).1) le_rfl
    fun _ _ _ => trivial)⟩, fun i => ?_⟩
  · exact (congrArg (aside _) ((shadow_after ..).trans (bind_ret _))).trans (JointTest.Quantum.Proof.aside_up ..)
  · exact (congrArg (Law.Calls _ · l) ((skel_after ..).trans (bind_ret _))).mpr (up (fun _ => rfl) (c i).2)
theorem solvers : NetSolvers := fun Γ P C R M r Z V ν 𝒜 q d h l u => by
  have lattice {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept) := runs ν u (profile_under (r := r) pre post accept) le_rfl
  exact ⟨fun _ => lattice .., fun _ _ => ⟨lattice .., fun _ => lattice .., lattice .., lattice ..⟩⟩
end Glaze.Game.Quantum.Netting
