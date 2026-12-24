import Refine.RimeWider.Proof.Sums.Exact
import Refine.RimeWider.Proof.Sums.Model
import Refine.RimeWider.Proof.Sums.Widths
/-! # What shares and rests add up to -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

theorem adds : Adds := Sums.adds_of
theorem «local» : Local := Sums.local_of
theorem rests : Rests := Sums.rests_of
theorem modelled : Modelled := Sums.modelled_of
theorem exact : Exact := Sums.exact_of
theorem widths : Widths := Sums.widths_of
theorem bounded : Bounded := Sums.bounded_of
theorem picks : Picks := Sums.picks_of
end Refine.RimeWider
