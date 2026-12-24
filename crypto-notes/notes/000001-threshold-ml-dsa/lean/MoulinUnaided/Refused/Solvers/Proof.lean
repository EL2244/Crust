import MoulinUnaided.Refused.Solvers.Statement
import MoulinUnaided.Proof.Joined.Quantum
import MoulinUnaided.Joined.Main
import MoulinUnaided.Proof.Joined.QuantumWireSolvers
import MoulinUnaided.JoinedQuantumWire.Main
import MoulinUnaided.Proof.Active.GameCalls
import MoulinUnaided.Active.Main
import MoulinUnaided.Proof.Active.InUseFigure
import MoulinUnaided.Active.InUse
import MoulinUnaided.Proof.Active.WrittenFigure
import MoulinUnaided.Active.Written
import MoulinUnaided.Refused.Active.Proof
import MoulinUnaided.Refused.QuantumWire.Proof
import MoulinUnaided.Refused.Engine.Blind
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
theorem serve_aroundBorn {β : Type} {p : Engine.Mid (rest Q Z C R).face β} {k} (h : Cnt moves p k) (w) :
    Law.Calls (fun _ => true) (Hop.lower ((ofCoins p).serve (Refused.drawn Q Z C R).around w)) (39 * k) := by
  refine calls_lower ?_
  unfold Cnt at h
  generalize ofCoins p = p at h
  induction p generalizing k w with
  | ret b => trivial
  | draw q f ih => exact fun b hb => ih b w (h b hb)
  | ask x f ih => exact Hop.calls_le (around_callsBorn x w) (fun r => ih r.1 r.2 (h.2 r.1)) (by have := h.1; omega)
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
theorem runsBorn {ι β : Type} (u : Counts 𝒜 q d h M) (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Runs 𝒜 ((Refused.drawn Q Z C R).under (rules n) pre post accept) q d h M := by
  let L := (Refused.drawn Q Z C R).under (rules n) pre post accept
  have pw : Law.Pointwise (isOracle Q) (fun _ => true) 1 L.host := fun x t hx => by
    obtain ⟨z, rfl⟩ := oracle_of hx
    exact ⟨some <$> call (Sum.inr z), ⟨rfl, one_pos, fun _ => trivial⟩, by simp only [L, Engine.After.under]; erw [Joined.Quantum.answer_oracle]; rfl⟩
  have own (i s) (hs : Lean s.1.2) : Law.Own (isOracle Q) (fun _ => true) L.host (𝒜.shadow i) s (39 * M) :=
    own_of (B := fun s => Lean s.1.2) (fun x t hx ht => by
      have := serve_aroundBorn (cnt_mode (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
        (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
      simp only [L, Engine.After.under, Hop.lower, via_map] at this ⊢
      exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)) (u.2 _) s hs
  have := served_plain 𝒜 ⟨L.σ, L.first, L.host, L.last⟩ (ok' := (Law.Plain (fun _ => true) · (1 * 1))) (n₁ := 0) (n₂ := 39 * M) (n₃ := 5) pw u.1
    (fun _ v => v) (fun _ s v => plain_served pw v s) (fun j => ?_) fun r s => ?_
  · rw [show 0 + 39 * M + 5 + 1 * h = h + 39 * M + 5 by omega] at this
    exact ⟨fun i σ g s => by
      have e := (show Prog.Same _ _ from this.2 i).serve (keeps L.ν) fun _ => none
      exact (e.map Prod.fst) σ g s, this.1⟩
  · simp only [L, Engine.After.under, Hop.lower, via_bind]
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
theorem runs_solvingBorn {ι : Type} (u : Counts 𝒜 q d h M) (i back) (pre : ι → _) : Runs 𝒜 ((Refused.drawn Q Z C R).solving (rules n) i back pre) q d h M :=
  runsBorn u pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem runs_trapdoorBorn (u : Counts 𝒜 q d h M) (r) : Runs 𝒜 ((Refused.drawn Q Z C R).forTrapdoor (rules n) r) q d h M := by
  unfold Engine.After.forTrapdoor
  refine runsBorn u _ _ fun y => ⟨_, rfl, fun π => lean_real _⟩
theorem solversBorn : Refused.Solvers := fun _ _ _ _ _ _ _ _ _ _ u => ⟨runs_trapdoorBorn u, fun i back =>
  ⟨runs_solvingBorn u i back _, fun _ => runs_solvingBorn u i back _, runs_solvingBorn u i back _, runs_solvingBorn u i back _⟩⟩
end MoulinUnaided.Joined.Quantum
end

section
namespace MoulinUnaided
theorem joined_solversBorn : Joined.Quantum.Refused.Solvers := Joined.Quantum.solversBorn
end MoulinUnaided
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_steps quantumMove_cases)
open MoulinUnaided.QuantumWire (sim_moves' board_reads board_facts signer_reads signer_steps carry carry_pointwise carry_run)
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle Instance Output State Table)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
open Joined.Quantum in
theorem under_stepsBorn {ι β : Type} (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    ((Refused.drawn Q Z C R).under (rules n) pre post accept).Steps (isOracle Q) (fun _ => true) (fun s => Lean s.1.2) 39 := by
  refine ⟨fun j => ?_, fun x t hx ht => ?_, fun r s _ => ?_⟩
  · simp only [Engine.After.under, Hop.lower, Common.via_bind]
    refine Law.spends_bind.2 (Law.spends_of_calls (k := 0) ?_ (Nat.zero_le _) fun b m _ => ?_)
    · refine calls_lower (via_calls (c := fun _ => false) (fun
        | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial) (Prog.Calls.none _ 0).law)
    · obtain ⟨f, e, hf⟩ := hp b
      show Law.Spends _ (Prog.bind (Hop.lower ((ofCoins (post b)).serve _ _)) _) m _
      rw [e]
      erw [ofCoins_bind', serve_seq]
      simp only [Hop.lower, Common.via_bind]
      erw [Prog.bind_assoc]
      exact Law.spends_bind.2 (Law.spends_of_calls (MoulinUnaided.Joined.Quantum.serve_aroundBorn (cnt_trapdoor fun _ _ => rfl) _) (Nat.zero_le _) fun π _ _ => hf _)
  · have := MoulinUnaided.Joined.Quantum.serve_aroundBorn (cnt_mode (e := moves) (n := 1) (fun _ _ => rfl) (fun _ _ => Law.calls_mono (moves_box _ _) (Nat.zero_le _)) (rules n) t.1.1
      (fun w i a v => Law.calls_mono (ht.pass w i a v) (Nat.zero_le _)) x (fun _ _ => Bool.toNat_le _) t.2.1) t.2.2
    simp only [Engine.After.under, Hop.lower, Common.via_map] at this ⊢
    exact Law.spends_map.2 (Law.spends_of_calls this le_rfl fun _ _ _ => ht)
  · refine Law.calls_mono (n := 5) (calls_lower (Law.calls_map.2 (Law.calls_map.2 (Prog.Calls.law ?_)))) (by omega)
    exact Prog.Calls.bind (a := 5) (b := 0) (Prog.Calls.bind (a := 5) (b := 0) ⟨(by decide : 1 ≤ 5), fun _ =>
      Prog.Calls.accepts (k := 1) (fun _ => Prog.Calls.call_one _) _ _ _ _⟩ fun _ => trivial) fun _ => trivial
open Joined.Quantum in
theorem under_solvesBorn {ι β : Type} (pre : ι → Engine.M β) {post : β → Engine.Mid (rest Q Z C R).face _} (accept)
    (hp : ∀ b, ∃ f : Engine.Trapdoor _ → Crs _ × Mode _, post b = (Engine.trapdoor >>= fun π => pure (f π)) ∧ ∀ π, Lean (f π).2) :
    Solves f n ((Refused.drawn Q Z C R).under (rules n) pre post accept) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 := by
  refine solves_of (w := 39) ((Refused.drawn Q Z C R).under (rules n) pre post accept) (Inv := fun s => Lean s.1.2) _ _ _ (fun s z => ?_) (fun _ _ _ => ⟨le_max_right .., fun _ => trivial⟩) ?_
    (fun _ _ => trivial) ⟨?flat, ?kinds⟩ ⟨0, fun x => x.elim⟩
  · simp only [Engine.After.under]; erw [Joined.Quantum.answer_oracle]; rfl
  · convert under_stepsBorn (n := n) pre accept hp using 1
    exact funext fun | .inl _ => rfl | .inr _ => rfl
  case flat =>
    rintro ((_ | _) | z | _ | _ | _)
    case inr.inl => exact z.elim
    all_goals exact ⟨inferInstanceAs (Fintype (_ → _)), inferInstanceAs (Nonempty (_ → _)), rfl⟩
  case kinds =>
    rintro ((_ | _) | z | _ | _ | _)
    exacts [.head _, .tail _ (.head _), z.elim, .tail _ (.tail _ (.head _)), .tail _ (.tail _ (.tail _ (.head _))),
      .tail _ (.tail _ (.tail _ (.tail _ (.head _))))]
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_steps quantumMove_cases)
open MoulinUnaided.QuantumWire (sim_moves' board_reads board_facts signer_reads signer_steps carry carry_pointwise carry_run)
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle Instance Output State Table)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {β : Type} {last : Output → Instance → State × Table → IdealSigner.Code β}
variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)}
open Joined.Quantum in
theorem solving_solvesBorn {ι : Type} (i back) (pre : ι → _) :
    Solves f n ((Refused.drawn Q Z C R).solving (rules n) i back pre) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 :=
  under_solvesBorn pre (i ∈ ·.passed) fun y => ⟨fun π => (y.1.withTrapdoor π, Engine.hybrid (rules n) (y.1.withTrapdoor π) π i y.2 back), rfl,
    fun π => lean_hybrid _ π i y.2 back⟩
theorem trapdoor_solvesBorn (r) : Solves f n ((Refused.drawn Q Z C R).forTrapdoor (rules n) r) (fun _ => ()) (fun _ => True) (fun _ => cell) 980 :=
  under_solvesBorn _ _ fun _ => ⟨_, rfl, fun _ => Joined.Quantum.lean_real _⟩
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire
open Classical Common Common.Hop Common.Prog Common.Threshold Common.Channels Moulin _root_.Quantum _root_.Quantum.Lifting
open Common.Channels.Quantum (quantumMove simLayer sim_reads sim_steps quantumMove_cases)
open MoulinUnaided.QuantumWire (sim_moves' board_reads board_facts signer_reads signer_steps carry carry_pointwise carry_run)
open Moulin.Engine (Crs Mode Top)
open IdealSigner (Oracle Instance Output State Table)
attribute [local irreducible] layout handed redrawn names Engine.crs Engine.trapdoor
variable {f : Functions} {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ}
variable {β : Type} {last : Output → Instance → State × Table → IdealSigner.Code β}
variable {pre S N} {F : (Instance → World.rom.Prog β) → Instance → World.rom.Prog (Bytes × Sig)}
attribute [local irreducible] Solves Signs
theorem solversBorn : Refused.Solvers := fun _ _ _ _ _ _ =>
  ⟨⟨trapdoor_solvesBorn, fun i back => ⟨solving_solvesBorn i back _, fun _ => solving_solvesBorn i back _, solving_solvesBorn i back _, solving_solvesBorn i back _⟩⟩,
    ⟨signs fun _ _ _ _ => trivial, signs fun _ _ _ _ => trivial, signs MoulinUnaided.QuantumWire.calls_verdict,
      signs MoulinUnaided.QuantumWire.calls_target⟩, fun pre S N L =>
    ⟨carries (signs fun _ _ _ _ => trivial) (fun D k => (bind_pure _).symm) fun _ _ => trivial,
      carries (signs fun _ _ _ _ => trivial) (fun _ _ => rfl) fun b k => Prog.Calls.sample_bind fun m => Prog.Calls.bind_le
        (Prog.Calls.sign (k := 1) (fun _ => Prog.Calls.call_one _) 55 L k.1 b m) (fun _ => Prog.Calls.pure _ 0) (by omega)⟩⟩
end MoulinUnaided.Joined.QuantumWire
end

section
namespace MoulinUnaided.Joined.QuantumWire.Main
theorem solversBorn : Refused.Solvers := QuantumWire.solversBorn
end MoulinUnaided.Joined.QuantumWire.Main
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem solversBorn (hK : Crossed.Solvers) : Refused.Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d hA =>
  have c := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asksBorn hA)
  ⟨c, (c.clash _).map⟩
end MoulinUnaided.Active
end

section
namespace MoulinUnaided
open Common.Channels
theorem active_solversBorn : Active.Refused.Solvers := Active.solversBorn crossed_solvers
end MoulinUnaided
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
attribute [local irreducible] game in
theorem solvers_in_useBorn (hC : InUse.Counted) : InUse.Refused.Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b =>
  ⟨fun _ _ => game_further _ A, fun t sh op => hC _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) t _ _
    ⟨game_further _ A sh, game_further _ A op⟩ (game_asksBorn b).oracles (game_asksBorn b).streams⟩
end MoulinUnaided.Active
end

section
namespace MoulinUnaided
open Common.Channels
theorem in_use_solversBorn : InUse.Refused.Solvers := Active.solvers_in_useBorn in_use_counts
end MoulinUnaided
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny keyFor seat AtCaps)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
attribute [local irreducible] game in
theorem solvers_writtenBorn (hC : Written.Counted) : Written.Refused.Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b W G enc =>
  hC _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) W G enc _ _ _ (game_asksBorn b)
end MoulinUnaided.Active
end

section
namespace MoulinUnaided
open Common.Channels
attribute [local irreducible] Active.game
theorem written_solversBorn : Written.Refused.Solvers := Active.solvers_writtenBorn written_counts
end MoulinUnaided
end

namespace MoulinUnaided
open Classical in
theorem blindBorn : Refused.Blind := fun Z C R G Q b sid key t N h => by
  have := MoulinUnaided.Joined.task_blind h key t
  constructor
  · unfold Prep.name; simp only [this]
  · unfold Prep.nameUpTo; simp only [this]
end MoulinUnaided
