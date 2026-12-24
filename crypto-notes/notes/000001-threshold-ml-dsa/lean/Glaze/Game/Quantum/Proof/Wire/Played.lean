import Glaze.Game.Quantum.Statement.AllOracles
import Glaze.Game.Quantum.Proof.Tosses.Moved
import Glaze.Game.Quantum.Proof.Joined.Lifted
/-! # All oracles in superposition: the game and the solvers as layers -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine Joining
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire (Suite naming wire compiling)
open OnWire (limits desk)

theorem left_keeps {Q Z β : Type} {RQ : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Q RQ β) (T : Tab V) :
    (onLeft p).serve (keeps ν) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
section
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- A call that is no step of the tosses neither reads nor changes their state. -/
theorem below_other (s : Crs G) (x : MoulinUnaided.EngineWire.Op F ⊕ MoulinUnaided.EngineWire.Prim Φ) (hx : ∀ y, x ≠ .inr (.toss y)) (a n) :
    ∃ p, ∀ w, MoulinUnaided.EngineWire.below ρ s K x (a, n, w) = (fun r : _ × _ × MoulinUnaided.EngineWire.Named Φ => (r.1, r.2.1, r.2.2, w)) <$> p := by
  refine ⟨(fun r => (r.1, r.2.1, r.2.2.1)) <$> MoulinUnaided.EngineWire.below ρ s K x (a, n, .init _), fun w => ?_⟩
  rcases x with x | (_ | _ | _ | _ | y | _)
  case inr.toss => exact absurd rfl (hx y)
  all_goals simp only [MoulinUnaided.EngineWire.below, MoulinUnaided.EngineWire.primitives, Common.via_map, Functor.map_map]
  rfl
theorem beneath_other (s : Crs G) (x) (hx : ∀ y, x ≠ .inr (.toss y)) (z) : beneath Φ ρ K s x z = onLeft (MoulinUnaided.EngineWire.below ρ s K x z) := by
  rcases x with x | (_ | _ | _ | _ | y | _)
  case inr.toss => exact absurd rfl (hx y)
  all_goals rfl
theorem beneath_same (s : Crs G) {β : Type} (p : MoulinUnaided.EngineWire.Code F Φ β) (a n) :
    (p.serve (MoulinUnaided.EngineWire.below ρ s K) (a, n, .init _)).Same ((fun r => (r.1.1, r.1.2.1, r.1.2.2.1, merged r.1.2.2.2 r.2)) <$>
      (p.serve (beneath Φ ρ K s) (a, n, .init _)).serve (keeps (hashLaw _)) fun _ => none) := by
  refine same_of_steps (hashLaw _) (MoulinUnaided.EngineWire.below ρ s K) (beneath Φ ρ K s) (fun t T => (t.1, t.2.1, merged t.2.2 T))
    (fun t => Blank t.2.2) (fun x t b => ?_) (fun x t T b => ?_) p (a, n, .init _) (fun _ => none) blank_init
  · by_cases hx : ∃ y, x = .inr (.toss y)
    · obtain ⟨y, rfl⟩ := hx
      have := blank_besides (R' := Unhashed Φ K) b y
      show Leaves _ (_ <$> besides (Unhashed Φ K) y t.2.2)
      generalize besides (Unhashed Φ K) y t.2.2 = q at this
      induction q with
      | ret v => exact this
      | draw l f ih => exact fun v => ih v (this v)
      | ask y f ih => exact fun v => ih v (this v)
    · have hx := not_exists.1 hx
      obtain ⟨q, e⟩ := below_other Φ ρ K s x hx t.1 t.2.1
      rw [beneath_other Φ ρ K s x hx, show t = (t.1, t.2.1, t.2.2) from rfl, e]
      exact leaves_via (leaves_map (Q := fun y : _ × _ × _ × _ => Blank y.2.2.2) (f := fun r : _ × _ × MoulinUnaided.EngineWire.Named Φ => (r.1, r.2.1, r.2.2, t.2.2)) (fun _ => b) _) _
  · by_cases hx : ∃ y, x = .inr (.toss y)
    · obtain ⟨y, rfl⟩ := hx
      have := (moved_step (R' := Unhashed Φ K) T b y).map fun r => (r.1, t.1, t.2.1, r.2)
      rw [Functor.map_map] at this
      refine this.trans (.of_eq ?_)
      show _ = _ <$> Prog.serve _ (_ <$> besides (Unhashed Φ K) y t.2.2) T
      rw [Common.serve_map, Functor.map_map]
    · have hx := not_exists.1 hx
      obtain ⟨q, e⟩ := below_other Φ ρ K s x hx t.1 t.2.1
      rw [beneath_other Φ ρ K s x hx, left_keeps, e, show t = (t.1, t.2.1, t.2.2) from rfl, e, Functor.map_map, Functor.map_map]
attribute [local irreducible] MoulinUnaided.EngineWire.constants wire MoulinUnaided.EngineWire.below beneath in
theorem unrolled_same (A : MoulinUnaided.EngineWire.Attacker F Φ α) : ((unrolledGame Φ ρ K).run A ()).Same (OnWire.openGame ρ K A) := by
  let fin (a : α) (k : K.σ) : Prog _ (Unhashed Φ K) Prop := (· = true) <$> (K.last a k).via fun y => .ask (.inl y) .ret
  have e : (unrolledGame Φ ρ K).run A () = (opened Φ ρ K).first () >>= fun y => Prod.fst <$>
      ((A y.1).serve (unrolledGame Φ ρ K).host y.2 >>= fun r => onLeft (fin r.1 r.2.2.2.1.2)).serve (keeps (hashLaw _)) fun _ => none := by
    show Prod.fst <$> Prog.serve _ (onLeft _ >>= _) _ = _
    rw [serve_seq]; erw [left_keeps, bind_map_left, _root_.map_bind]; rfl
  rw [e]
  refine .trans (.of_eq (LawfulMonad.bind_assoc (m := Prog _ (Unhashed Φ K)) ..)) (.right _ fun s => ?_)
  refine .trans (.of_eq (LawfulMonad.bind_assoc (m := Prog _ (Unhashed Φ K)) ..)) (.right _ fun y => ?_)
  have c := carried_pair (fun s : Crs G => wire limits s.W) (fun s => beneath Φ ρ K s) s (A (y.1, s)) (desk s)
    ((⟨[], [], 0⟩, y.2), fun _ _ _ => default, .init _) fun a z => onLeft (fin a z.1.2)
  refine .trans (.of_eq (congrArg (fun p => Prod.fst <$> Prog.serve (keeps (hashLaw _)) p fun _ => none) c)) ?_
  refine .trans (.of_eq ?_) ((beneath_same Φ ρ K s (OnWire.wired A (y.1, s)) (⟨[], [], 0⟩, y.2) fun _ _ _ => default).left fun r => fin r.1 r.2.1.2).symm
  rw [serve_seq, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [left_keeps, Functor.map_map]; exact id_map _
theorem prf_same (A) : Same ((prfLayer Φ ρ K).run A ()) (MoulinUnaided.EngineWire.toPrf K (OnWire.openGame ρ K A)) := by
  rw [prfLayer, composes, run_hashing]
  exact (unrolled_same Φ ρ K A).via _
attribute [local irreducible] PMF.uniformOfFintype keeps Prog.serve in
theorem finding_run (D) : (plain (finding Φ K)).run D () = MoulinUnaided.EngineWire.toHash K (D ()) := by
  refine (congrFun (JointTest.Quantum.Proof.plain_run (finding Φ K) D) ()).trans ?_
  simp only [_root_.Quantum.Code.run, finding, MoulinUnaided.EngineWire.toHash, pure_bind]
theorem hash_same (A) : Same ((hashLayer Φ ρ K).run A ()) (MoulinUnaided.EngineWire.toHash K (OnWire.openGame ρ K A)) := by
  rw [hashLayer, composes, finding_run]
  exact ((unrolled_same Φ ρ K A).serve _ _).left _
attribute [local irreducible] Common.Channels.underKeys Prog.serve in
theorem keying_run (D) : (plain (keying Φ K)).run D () = Prod.fst <$> (D ()).serve (Common.Channels.underKeys Φ.F) fun _ => none := by
  refine (congrFun (JointTest.Quantum.Proof.plain_run (keying Φ K) D) ()).trans ?_
  simp only [_root_.Quantum.Code.run, keying, pure_bind, map_eq_pure_bind]
theorem game_run (A) : (Env.random K.ν).Pr ((gameLayer Φ ρ K).run A ()) = OnWire.chance ρ K A := by
  rw [gameLayer, composes, keying_run, OnWire.chance]
  exact Prog.Same.pr ((Prog.Same.serve (prf_same Φ ρ K A) _ _).map _) _
end

/-! ## Profiles -/
section
variable {P : MoulinUnaided.EngineWire.Tosses.Plan} (z : MoulinUnaided.EngineWire.Tosses.State P) (x : MoulinUnaided.EngineWire.Tosses.Hash P)
theorem solver_points : Law.Plain (fun _ => true) (answer (points P) z x) 2 := by
  cases x <;> simp only [answer]
  · cases z.com _
    exacts [⟨rfl, Nat.two_pos, fun _ => ⟨rfl, Nat.one_pos, fun _ => trivial⟩⟩, trivial]
  · cases z.toss _
    exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
  · cases z.crs _
    exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
theorem solver_direct : Law.Plain (fun _ => true) (answer (direct P) z x) 1 := by
  cases x <;> simp only [answer]
  · cases z.com _
    exacts [⟨rfl, Nat.one_pos, fun _ => trivial⟩, trivial]
  · cases z.toss _
    exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
  · cases z.crs _
    exacts [⟨rfl, Nat.succ_pos _, fun _ => trivial⟩, trivial]
end
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem solver_hashed {x : MoulinUnaided.EngineWire.Move (rest C R M).face Φ} (h : isHashed x) : (∃ z, x = .base (.inl (.oracle z))) ∨ ∃ y, x = .G y := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h
theorem solver_byPoints : (byPoints (α := Forgery (types Γ)) Φ).Profile (isHashed (M := M)) OnEngine.isOracle (max · 2) := by
  intro x s hx
  rcases solver_hashed hx with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨.ask (.inl (.base (.inl (.oracle z)))) .ret, rfl, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨onRight (answer (points _) s.2.2.2.toss y), ?_, fun k => weigh_mono (Hop.weigh_plain (solver_points _ y)) (le_max_right ..)⟩
    show _ <$> ((_ <$> onRight ((·, s.2.2.2.toss) <$> answer (points _) s.2.2.2.toss y)) >>= _) = _
    generalize answer (points _) s.2.2.2.toss y = p
    induction p with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
    | ask y f ih => exact congrArg (Prog.ask _) (funext ih)
theorem solver_unrolled : (unrolledGame Φ (rules r) ((rest C R M).after layout)).Profile isHashed Sum.isLeft (max · 1) := by
  intro x s hx
  rcases solver_hashed hx with ⟨z, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨.ask (.inl (.inl z)) fun v => .ret (some v), ?_, fun k => ⟨rfl, le_max_left .., fun _ => trivial⟩⟩
    have e : (unrolledGame Φ (rules r) ((rest C R M).after layout)).host (.base (.inl (.oracle z))) s =
        onLeft ((opened Φ (rules r) ((rest C R M).after layout)).host (.base (.inl (.oracle z))) s) := by
      show _ <$> (onLeft (MoulinUnaided.EngineWire.below _ _ _ (.inl (.base _)) _) >>= _) = onLeft (_ <$> (MoulinUnaided.EngineWire.below _ _ _ (.inl (.base _)) _ >>= _))
      generalize MoulinUnaided.EngineWire.below _ _ _ _ _ = p
      induction p with
      | ret a => rfl
      | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
      | ask y f ih => exact congrArg (Prog.ask _) (funext ih)
    rw [e, opened_base Φ (rules r) ((rest C R M).after layout) (.inl (.oracle z)) rfl s]; rfl
  · refine ⟨onRight (answer (direct _) s.2.2.2.2 y), ?_, fun k => weigh_mono (Hop.weigh_plain (solver_direct _ y)) (le_max_right ..)⟩
    show _ <$> ((_ <$> onRight ((·, s.2.2.2.2) <$> answer (direct _) s.2.2.2.2 y)) >>= _) = _
    generalize answer (direct _) s.2.2.2.2 y = p
    induction p with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
    | ask y f ih => exact congrArg (Prog.ask _) (funext ih)

/-! ## A layer with several calls a slot -/
section
variable {I Q α J G β : Type} {RQ : Q → Type} {RG : G → Type} {L : Layer I RQ α J RG β} {o : Q → Bool} {a : G → Bool} {A : Attacker I Q RQ α} {q d h k : ℕ}
theorem solver_pointwise {c : ℕ → ℕ} (pr : L.Profile o a c) (le : c 1 ≤ k) : Law.Pointwise o (Sum.elim a fun _ => true) k L.host := fun x s hx =>
  let ⟨f, e, w⟩ := pr x s hx; ⟨f, (Pass.weigh_plain (w 1)).mono le, e⟩
variable {mark : G ⊕ L.Z → Bool} (pw : Law.Pointwise o mark k L.host) (u : A.Caps o 1 q d h)
include pw u
theorem solver_meets : (A.through L).Meets (fun _ => false) (Law.Plain mark · k) q d 0 :=
  ⟨u.1, fun _ => caps_after_none fun y => caps_serve _ (u.2 y.1) (fun _ s v => one_mul k ▸ plain_served pw v s) _⟩
theorem solver_same (j : J) : Same (L.run A.shadow j) (aside L.ν ((A.through L).shadow j)) := by
  refine same_of_alike (Alike.aside L.ν ?_)
  refine (congrArg (Alike _) (shadow_after (L.first j) (fun y => (A.tree y.1).serve L.host L.last y.2) A.start)).mpr ?_
  exact Alike.bind_right _ fun y => shadow_serve L.last (u.2 y.1) (fun _ v => stays_plain pw v) _ _
theorem solver_caps {n : ℕ} (c : ∀ j, Law.Calls mark (unfolded L (fun i => (A.tree i).skel) j) n) : (A.through L).Caps mark k q d n :=
  ⟨u.1, fun j => caps_of_skel ((solver_meets pw u).2 j) (through_skel A L j ▸ c j)⟩
end
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {𝒜 : Networked M Φ V} {q d h l : ℕ} (u : AllCounts 𝒜 q d h l)
section
variable {ι G β : Type} {RG : G → Type} {L : Surround M Φ ι RG β} {a : G → Bool} {c : ℕ → ℕ} {k : ℕ} (pr : L.Profile isHashed a c) (le : c 1 ≤ k) (one : 1 ≤ k)
include pr le one
theorem solver_held : Law.Pointwise (Sum.elim isHashed fun _ => true) (Sum.elim a fun _ => true) k ((holding' ν).comp L).host :=
  solver_pointwise (Pass.profile_comp (profile_holding ν) pr) (max_le le one)
include u
theorem solver_runs : RunsWith 𝒜 ν k L a q d := by
  refine ⟨fun i => ?_, solver_meets (solver_held ν pr le one) u.1⟩
  have := solver_same (solver_held ν pr le one) u.1 i
  rwa [composes, holding_run] at this
end
omit u
attribute [local irreducible] Layer.run Env.law OnWire.chance in
theorem allPlayed : AllPlayed := by
  intro Γ P M C R Φ r Z V ν 𝒜 q d h l u L L'
  have run := solver_runs ν u (L := L) (Pass.profile_comp (Pass.profile_comp solver_unrolled (profile_hashing Φ _)) (profile_keying Φ _)) le_rfl le_rfl
  refine ⟨fun A => (game_run ..).symm, run, tabled_random _ _, fun T => ?_⟩
  exact (game_run Φ (rules r) ((rest C R M).after layout) (𝒜.plays ν)).symm.trans (pr_born P.ν (run.1 ()) run.2 T)
theorem allSolvers : AllSolvers := by
  refine ⟨fun G F Φ α ρ K A => ⟨prf_same Φ ρ K A, hash_same Φ ρ K A⟩, fun Γ P M C R Φ r Z V ν 𝒜 q d h l u => ?_⟩
  have lattice {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept) :=
    solver_runs ν u (k := 2) (Pass.profile_comp solver_byPoints (profile_under (r := r) pre post accept)) le_rfl one_le_two
  exact ⟨fun _ => lattice .., fun _ _ => ⟨lattice .., fun _ => lattice .., lattice .., lattice ..⟩,
    solver_runs ν u (Pass.profile_comp solver_unrolled (profile_hashing Φ _)) one_le_two one_le_two,
    solver_runs ν u (Pass.profile_comp solver_unrolled (profile_finding Φ _)) one_le_two one_le_two⟩
end Glaze.Game.Quantum.Tossing
