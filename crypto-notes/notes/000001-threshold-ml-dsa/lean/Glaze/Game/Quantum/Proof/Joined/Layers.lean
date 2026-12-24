import Glaze.Game.Quantum.Proof.Joined.Tools
import Glaze.Game.Proof.Engine.WireTop
/-! # The join with the engine: what the layers run, and how they answer a call of an oracle -/
noncomputable section
namespace Glaze.Game.Quantum.Joining
open Common hiding Vec
open Common.Threshold Common.Hop Common.Channels Function Classical _root_.Quantum _root_.Quantum.Lifting OnEngine
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided.EngineWire (Suite naming wire compiling)
open OnWire (limits desk)
open JointTest.Quantum.Proof (plain_run profile_plain)

section
variable {G : Setup} {F : Face G} (Φ : Suite G) {α : Type} (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- A host that serves one host by another and carries a parameter. -/
theorem carried_pair {Q Q' Q'' σ τ κ β γ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : κ → (x : Q) → σ → Prog Q' R' (R x × σ))
    (h : κ → (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (k : κ) (p : Prog Q R β) (s : σ) (t : τ) (last : β → τ → Prog Q'' R'' γ) :
    (p.serve (fun x (u : κ × σ × τ) => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$> (g u.1 x u.2.1).serve (h u.1) u.2.2) (k, s, t) >>=
      fun r => last r.1 r.2.2.2) = (Prod.fst <$> p.serve (g k) s).serve (h k) t >>= fun r => last r.1 r.2 := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc, ih]
attribute [local irreducible] MoulinUnaided.EngineWire.constants wire compiling MoulinUnaided.EngineWire.below in
theorem run_compiler (A : MoulinUnaided.EngineWire.Attacker F Φ α) : (plain (compiler Φ)).run A = OnWire.compile A :=
  (plain_run _ A).trans (funext fun x => (carried_pair (fun S : Crs (naming limits G).N => wire limits ((naming limits G).str S ⟨.make 0⟩).W)
    (compiling limits) x.2 _ _ _ fun a _ => pure a).trans (map_eq_pure_bind ..).symm)
attribute [local irreducible] MoulinUnaided.EngineWire.constants wire compiling MoulinUnaided.EngineWire.below in
theorem run_opened (A : MoulinUnaided.EngineWire.Attacker F Φ α) : (plain (opened Φ ρ K)).run A = fun _ => OnWire.openGame ρ K A := by
  refine (plain_run _ A).trans (funext fun _ => ?_)
  refine (LawfulMonad.bind_assoc (m := Prog _ (Unhashed Φ K)) ..).trans (congrArg _ (funext fun s => ?_))
  refine (LawfulMonad.bind_assoc (m := Prog _ (Unhashed Φ K)) ..).trans (congrArg _ (funext fun y => ?_))
  exact carried_pair (fun s : Crs G => wire limits s.W) (fun s => MoulinUnaided.EngineWire.below ρ s K) s _ _ _
    fun a z => (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
theorem run_hashing (D) : (plain (hashing Φ K)).run D () = MoulinUnaided.EngineWire.toPrf K (D ()) := by
  rw [show (plain (hashing Φ K)).run D = _ from plain_run _ D]
  show (D ()).serve (hashing Φ K).host () >>= _ = _
  unfold MoulinUnaided.EngineWire.toPrf
  generalize D () = p
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih => rcases x with x | x <;> exact congrArg (Prog.ask _) (funext ih)
theorem run_prf (A) : (prfSolver Φ ρ K).run A () = MoulinUnaided.EngineWire.toPrf K (OnWire.openGame ρ K A) := by
  rw [prfSolver, composes, run_hashing, run_opened]
attribute [local irreducible] PMF.uniformOfFintype keeps Prog.serve in
theorem run_hash (A) : (hashSolver Φ ρ K).run A () = MoulinUnaided.EngineWire.toHash K (OnWire.openGame ρ K A) := by
  rw [hashSolver, composes, run_opened]
  generalize OnWire.openGame ρ K A = D
  refine (congrFun (plain_run (finding Φ K) fun _ => D) ()).trans ?_
  simp only [_root_.Quantum.Code.run, finding, MoulinUnaided.EngineWire.toHash, pure_bind]
attribute [local irreducible] underKeys Prog.serve Env.Pr in
theorem run_game (A) : (Env.random K.ν).Pr ((wireGame Φ ρ K).run A ()) = OnWire.chance ρ K A := by
  rw [wireGame, composes, OnWire.chance, ← run_prf]
  generalize (prfSolver Φ ρ K).run A = D
  refine congrArg _ ((congrFun (plain_run (keying Φ K) D) ()).trans ?_)
  simp only [_root_.Quantum.Code.run, keying, pure_bind, map_eq_pure_bind]
theorem opened_base (x : F.Q) (hx : F.outer x) (u : (opened Φ ρ K).σ) : (opened Φ ρ K).host (.base x) u =
    (fun y => (some y.1, u.1, u.2.1, (u.2.2.1.1, y.2), u.2.2.2)) <$> (K.answer x u.2.2.1.2).via fun y => .ask (.inl y) .ret := by
  have e : (ofCoins (MoulinUnaided.EngineWire.parties ρ u.1 (.base x) u.2.2.1.1)).serve K.around u.2.2.1.2 =
      (fun y => ((some y.1, u.2.2.1.1), y.2)) <$> K.answer x u.2.2.1.2 := by
    simp only [MoulinUnaided.EngineWire.parties, Moulin.Engine.answer, if_pos hx]; rfl
  show _ <$> (MoulinUnaided.EngineWire.below ρ u.1 K (.inl (.base x)) u.2.2 >>= _) = _
  simp only [MoulinUnaided.EngineWire.below]
  erw [e, Common.via_map]
  generalize (K.answer x u.2.2.1.2).via _ = p
  induction p with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext ih)
  | ask y f ih => exact congrArg (Prog.ask y) (funext ih)
theorem profile_hashing : (plain (hashing Φ K)).Profile Sum.isLeft Sum.isLeft id := profile_plain <| by
  rintro (x | x) s hx
  exacts [.inr ⟨.inl x, id, rfl, rfl⟩, nomatch hx]
theorem profile_keying : (plain (keying Φ K)).Profile Sum.isLeft (fun _ => true) id := profile_plain <| by
  rintro (x | x) s hx
  exacts [.inr ⟨x, id, rfl, rfl⟩, nomatch hx]
theorem profile_finding : (plain (finding Φ K)).Profile Sum.isLeft (fun _ => true) id := profile_plain <| by
  rintro (x | x) s hx
  exacts [.inr ⟨x, id, rfl, rfl⟩, nomatch hx]
end

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {r : ℕ}
theorem run_translation (B) : (plain (translation M C R)).run B = OnEngine.translate B :=
  (plain_run _ B).trans (funext fun i => (map_eq_pure_bind Prod.fst ((B i).serve OnEngine.translator [])).symm)
theorem run_overCoins : (overCoins M Φ r).run = OnWire.reduce r := funext fun A => by
  rw [overCoins, composes, composes, run_compiler, run_translation]; rfl
theorem wire_oracle {x : MoulinUnaided.EngineWire.Move (rest C R M).face Φ} (h : OnWire.isOracle x) : ∃ z, x = .base (.inl (.oracle z)) := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases h
theorem net_oracle {x : Moulin.Engine.Move (rest C R M).face} (h : OnEngine.isOracle x) : ∃ z, x = .base (.inl (.oracle z)) := by
  rcases x with ((z | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | cases h
/-- Marks the calls of oracles among the calls of the ideal game. -/
def asks : (rest C R M).Call → Bool | .inl (.oracle _) => true | _ => false
theorem answer_oracle (s μ z w) : Moulin.Engine.answer (F := (rest C R M).face) (rules r) s μ (.base (.inl (.oracle z))) w =
    (fun y => (some y, w)) <$> Coin.call (Moulin.Engine.Top.base (F := (rest C R M).face) (Sum.inl (.oracle z))) := if_pos rfl
theorem profile_compiler : (plain (compiler (α := Forgery (types Γ)) Φ)).Profile (OnWire.isOracle (M := M)) OnEngine.isOracle id := profile_plain <| by
  intro x s hx
  obtain ⟨z, rfl⟩ := wire_oracle hx
  exact .inr ⟨.base (.inl (.oracle z)), id, rfl, rfl⟩
theorem profile_simulator : (MoulinUnaided.Engine.Shared.simulator (α := Forgery (types Γ)) (F := (rest C R M).face) (naming limits _) (rules r)).Profile
    OnEngine.isOracle asks id := by
  intro x s hx
  obtain ⟨z, rfl⟩ := net_oracle hx
  refine ⟨.ask (.inl (.inl (.oracle z))) fun v => .ret (some v), ?_, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  simp only [MoulinUnaided.Engine.Shared.simulator, MoulinUnaided.Engine.Shared.answer]; erw [answer_oracle]; rfl
theorem profile_translation : (plain (translation M C R)).Profile asks Move.isOracle id := profile_plain <| by
  rintro ((z | _ | _ | _) | _) s hx
  · exact .inr ⟨.oracle z, id, rfl, rfl⟩
  all_goals cases hx
theorem profile_overCoins : (overCoins M Φ r).Profile OnWire.isOracle Move.isOracle id :=
  Pass.profile_comp profile_compiler (Pass.profile_comp profile_simulator profile_translation)
theorem profile_under {ι β : Type} (pre : ι → Moulin.Engine.M β) (post accept) :
    (MoulinUnaided.Engine.Shared.under (naming limits _) (rules r) ((draw (C := C) (R := R) (M := M)).after layout) pre post accept).Profile
      OnEngine.isOracle (fun _ => false) fun _ => 1 := by
  intro x s hx
  obtain ⟨z, rfl⟩ := net_oracle hx
  refine ⟨.ask (.inr z) fun v => .ret (some v), ?_, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  simp only [MoulinUnaided.Engine.Shared.under, MoulinUnaided.Engine.Shared.answer]; erw [answer_oracle]; rfl
theorem profile_opened : (plain (opened Φ (rules r) ((rest C R M).after layout))).Profile OnWire.isOracle Sum.isLeft id := profile_plain <| by
  intro x s hx
  obtain ⟨z, rfl⟩ := wire_oracle hx
  refine .inr ⟨.inl z, some, rfl, ?_⟩
  exact (opened_base Φ (rules r) ((rest C R M).after layout) (.inl (.oracle z)) rfl s).trans rfl
end Glaze.Game.Quantum.Joining
