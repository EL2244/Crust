import Refine.GlazeNamed.Proof.Watched.Base
/-! # The calls that the notes cost -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
variable {Y : Setup}

theorem looks_watched (hρ : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (k S B p) (x : Request) : Looks (watched (Y := Y) k S B p x) (2 ^ 16) := by
  have N := (row_small hρ).1
  have K : B.K ≤ 388 := (row_small (ho B.row)).2
  unfold watched
  split <;> first | exact .pure _ _ | skip
  · exact ((Looks.look _).bind fun _ => (Looks.look _).bind fun _ => (Looks.look _).bind fun _ => .pure _ 0).mono (by norm_num)
  · exact (Looks.bind (n := 2) ((Looks.look _).bind fun _ => (Looks.look _).bind fun _ => .pure _ 0) fun _ =>
      (Looks.look _).bind fun _ => .pure _ 0).mono (by norm_num)
  · split
    swap; · exact .pure _ _
    refine ((Looks.each (n := 25 * 1 + (64 * 1 + 64 * 1)) fun a => ?_).bind fun _ => .pure _ 0).mono (by omega)
    refine (Looks.members N fun j => ?_).bind fun _ => (Looks.each fun j => ?_).bind fun _ => (Looks.each fun j => ?_).map _
    exacts [.look _, .look _, (Looks.look _).map _]
theorem looks_noting (hρ : Y.ρ ∈ rows) (ho : Y.Δ.OnRows) (k y r) (w : Watch Y) : Looks (noting k y r w) (2 ^ 16) := by
  unfold noting
  split <;> first | exact .pure _ _ | skip
  cases w.pool _ _
  · exact .pure _ _
  · exact (looks_watched hρ ho ..).map _

end Refine.Glaze.Play
