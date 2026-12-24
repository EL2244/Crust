import Refine.RimeWider.Proof.Measured
import Refine.RimeWider.Proof.Named
import Refine.RimeWider.Proof.Session
import Refine.RimeWider.Proof.Desk
import Refine.RimeWider.Statement
/-! # The relations together -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

def links (φ : Fns) : Links := ⟨IsGroup φ, IsSigner φ, IsCommitted, IsRevealed, IsFlagged, IsDesk, IsRun φ, IsRelay φ, IsLimited φ⟩
theorem Proof.refines : Refines := fun φ hX => ⟨links φ, keyClaims hX rfl rfl, runClaims hX rfl rfl rfl,
  fun _ _ h => partyClaims hX rfl rfl rfl h, fun _ _ h => deskClaims hX rfl h, measuredClaims hX rfl rfl rfl rfl rfl,
  namedClaims hX rfl rfl rfl rfl rfl rfl rfl rfl⟩
end Refine.RimeWider
