import Gyre.Async.Proof.Digests.Tab
import Gyre.Async.Proof.Digests.TabStab
import Gyre.Async.Proof.Keys.All
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.Base.CoverRun Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem carries : Carries L := fun p 𝒜 hp hB => by
  refine ⟨fun q a h => wrap_bounded h, fun H Ex test _ => ?_⟩
  obtain ⟨x, hx⟩ := (real_stab p H Ex 𝒜 test).pr
  obtain ⟨y, hy⟩ := (open_stab p H Ex (wrap p 𝒜) test).pr
  have hxy : |x - y| ≤ unbound := by
    obtain ⟨S, hS, e1, e2⟩ := ((gap_often p H Ex 𝒜 hp hB test).and_eventually (hx.and hy)).exists
    simp only at e1 e2
    rwa [e1, e2] at hS
  filter_upwards [hx, hy] with S e1 e2
  rw [e1, e2]
  exact hxy

theorem settles : Settles L := fun p H Ex 𝒜 => (real_stab p H Ex 𝒜 _).pr

theorem simulates_of (h : Game.Simulates L) : Simulates L := fun p H Ex 𝒜 q a i D hp hB h𝒜 => by
  filter_upwards [h p H Ex (wrap p 𝒜) q a i D hp ((carries p 𝒜 hp hB).1 q a h𝒜),
    (carries p 𝒜 hp hB).2 H Ex _ (.inr ⟨D, rfl⟩)] with S e1 e2
  have := (abs_le.1 e2).2
  linarith

theorem unforgeable_of (h : Game.Unforgeable L) : Unforgeable L := fun p H Ex 𝒜 q a hp hB h𝒜 => by
  filter_upwards [h p H Ex (wrap p 𝒜) q a hp ((carries p 𝒜 hp hB).1 q a h𝒜),
    (carries p 𝒜 hp hB).2 H Ex _ (.inl rfl)] with S e1 e2
  have := (abs_le.1 e2).2
  linarith

theorem all_hold : Carries L ∧ Settles L ∧ Simulates L ∧ Unforgeable L :=
  ⟨carries, settles, simulates_of Coupling.all_hold.2.1, unforgeable_of Coupling.all_hold.2.2.1⟩
end Gyre.Async.Digests
