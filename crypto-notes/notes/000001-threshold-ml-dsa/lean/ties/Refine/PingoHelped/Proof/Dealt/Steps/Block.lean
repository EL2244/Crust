import Refine.PingoHelped.Proof.Dealt.Steps.BlockCommit
import Refine.PingoHelped.Proof.Dealt.Steps.BlockReveal
import Refine.PingoHelped.Proof.Dealt.Steps.BlockScore
/-! # Commit, Reveal and Score on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)
open pingo (wire.Reader)

theorem commits' : Commits := fun hw _ _ _ _ _ _ x hk hm h u => commit_step ⟨hw, hk, hm, h.2.1⟩ h x u
theorem reveals : Reveals := fun hw _ _ _ _ _ _ x hk hm h => ⟨approve_step ⟨hw, hk, hm, h.2.1⟩ h x, help_step ⟨hw, hk, hm, h.2.1⟩ h x⟩
theorem scores : Scores := fun hw _ _ _ _ _ _ x hk hm h u => score_step ⟨hw, hk, hm, h.2.1⟩ h x u

end Refine.PingoHelped.Dealt
