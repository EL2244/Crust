import Refine.Glaze.Proof.Crate.Up
import Refine.Glaze.Proof.Carried.More.Own
/-! # The functions of the code -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
theorem crateAsOwn : CrateAsOwn := by
  intro _ g A K Z a m ea hr per fit
  obtain ⟨ρ, hρ, A', e, st, h⟩ := sameAsOwn g A K Z a m ea hr per fit
  refine ⟨ρ, hρ, A', e, fun Δ rules heavy shape L C n Qr => ?_⟩
  intro Y F T B s i S X hS pk O P
  have hH : X.H = cshake := by simp only [X, Funs.over, Outer.over, curry_uncurry]
  refine ⟨(h Δ rules heavy shape L C n Qr X s i S (fun _ => 0) hH hS pk).1, hH, ?_, ?_, fun mat t0 mu x => ?_⟩
  · simp only [P, O, programsFor, own, X, Funs.over, Outer.over, curry_uncurry]
  · simp only [P, O, programsFor, own, X, Funs.over, Outer.over, curry_uncurry, Funs.crate, Funs.steered, Funs.recode, Outer.recode]
  rw [st, t0, ← steers_own Y s.1 A' mu x mat, ← hS]
  simp only [P, programsFor, X, Funs.over, Outer.over, Funs.crate, Funs.steered, Funs.recode, Outer.recode]

end Refine.Glaze.Play
