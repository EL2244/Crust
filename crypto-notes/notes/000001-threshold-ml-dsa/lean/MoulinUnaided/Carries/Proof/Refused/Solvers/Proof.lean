import MoulinUnaided.Carries.Proof.Joined.Quantum
import MoulinUnaided.Carries.Proof.Refused.Active.Proof
import MoulinUnaided.Carries.Statement.RefusedSolvers
import MoulinUnaided.Refused.Solvers.Proof
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
theorem runsBornC {ι β : Type} (u : Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((Refused.drawn Q Z C R).underC (rules n) pre post accept) q d h M := by
  let L := (Refused.drawn Q Z C R).underC (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.underC]; erw [Joined.Quantum.answer_oracleC]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_aroundBorn (cnt_modeC (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
        (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
      simp only [L, Engine.After.underC, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (u.2 _) s hs
  have := served_plain 𝒜 ⟨L.σ, L.first, L.host, L.last⟩ (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · simp only [L, Engine.After.underC, Hop.lower, via_bind]
    refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) ?_ le_rfl fun b m _ => ?_)
    · refine calls_lower (via_calls (c := fun _ => false) (fun
        | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law)
    · obtain ⟨f, e, hf⟩ := hp b
      show Law.Spends _ (Prog.bind (Hop.lower ((ofCoins (post b)).serve _ _)) _) m _
      rw [e]
      erw [ofCoins_bind', serve_seq]
      simp only [Hop.lower, via_bind]
      erw [Prog.bind_assoc]
      exact Law.spends_bind.2 (Law.spends_of_calls (serve_aroundBorn (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => own _ _ (hf _))
  · refine calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided.Joined.Quantum
open Classical Common Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting MoulinUnaided.Quantum
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {𝒜 : Forger Q Z C R} {q d h M : ℕ}
attribute [local irreducible] Lean
attribute [local irreducible] Joined.Quantum.Runs
theorem runs_solvingBornC {ι : Type} (u : Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((Refused.drawn Q Z C R).solvingC (rules n) i back pre) q d h M :=
  runsBornC u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybridC (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybridC _ π i y.2 back⟩
theorem runs_trapdoorBornC (u : Counts 𝒜 q d h M) (r) : Runs 𝒜 ((Refused.drawn Q Z C R).forTrapdoorC (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoorC
  refine runsBornC u _ _ fun y => ⟨_, rfl, fun π => lean_realC _⟩
theorem solversBornC : Refused.SolversC := fun _ _ _ _ _ _ _ _ _ _ u => ⟨runs_trapdoorBornC u, fun i back =>
  ⟨runs_solvingBornC u i back _, fun _ => runs_solvingBornC u i back _, runs_solvingBornC u i back _, runs_solvingBornC u i back _⟩⟩
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided
theorem joined_solversBornC : Joined.Quantum.Refused.SolversC := Joined.Quantum.solversBornC
end MoulinUnaided
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closedC)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem solversBornC (hK : Crossed.Solvers) : Refused.SolversC := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d hA =>
  have c := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asksBornC hA)
  ⟨c, (c.clash _).map⟩
end MoulinUnaided.Active
end

section
namespace MoulinUnaided
open Common.Channels
theorem active_solversBornC : Active.Refused.SolversC := Active.solversBornC crossed_solvers
end MoulinUnaided
end
