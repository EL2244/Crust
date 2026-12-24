import Refine.RimeWider.Proof.Group
/-! # The state of the coordinator -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

structure IsDesk (x : coordinator.Session) (d : Desk) : Prop where
  gid : bytes x.gid.val = d.gid ∧ d.ρ ∈ rows
  stage : x.stage.val = d.stage
  set : setOf x.set.val = d.S ∧ nats x.signers.val = members d.S ∧ d.ρ.Quorum d.S
  digests : bytes x.digests.val = d.digests ∧ d.digests.length = 64 * d.ρ.T
  sum : bytes x.sum.val = d.sum ∧ d.sum.length = 192 * d.ρ.bits * d.ρ.K
  mu : bytes x.mu.val = d.mu
  seeds : bytes x.seeds.val = d.seeds ∧ (3 ≤ d.stage → d.seeds.length = 48 * d.ρ.T)
  picks : List.Forall₂ IsPick x.picks.val d.picks ∧ d.picks.length ≤ 2 ∧ ∀ p ∈ d.picks, (∀ j, |p.c j| ≤ 1) ∧ p.ct.length = 48
  early : d.stage ≤ 3 → d.picks = [] ∧ d.passed = 0
  counts : x.passed.val = d.passed ∧ x.tried.val = d.tried
end Refine.RimeWider
