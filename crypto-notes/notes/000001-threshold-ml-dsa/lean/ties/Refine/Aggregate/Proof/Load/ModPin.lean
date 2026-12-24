import Digest.Ring
import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Load.ModChkOk
import Refine.Aggregate.Proof.Std
import Refine.Aggregate.Statement.Systems
open Refine.Aggregate.Packed Refine.Aggregate.Packed.Mod

namespace Refine.Aggregate.Load.Mod
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme Aggregate.Iop.Fidelity aggregate_verify
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)

theorem pinned_at (F : Fixed Aggregate.Reader.Nw) (b : Cls) {p : Pinned} (hp : Packed.pinned.lookup b.val = some p) :
    (b.val, p) ∈ Packed.pinned ∧ p.stack = ((sysOf F b []).MU, (sysOf F b []).M, (sysOf F b []).lty) ∧
      p.cols = cz b ∧ (∃ x, table.lookup b.val = some x ∧ p.ln = x.2.1) ∧
      ∃ kd ∈ kindOf Mod.Compiled.own b, p.kind = kindFor b (size b) kd := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hp
  have mem : (b.val, p) ∈ Packed.pinned := by rw [e]; simp
  have := (pinned_for _ mem).2
  rw [show Fin.ofNat 256 b.val = b from Fin.ext (Nat.mod_eq_of_lt b.2)] at this
  simp only [pinnedFor, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at this
  obtain ⟨x, hx, kd, hk, rfl⟩ := this
  have sh : shape b = ⟨x.1, x.2.1⟩ := by simp [shape, hx]
  have kk : innerCount b = x.2.2 := by simp [innerCount, hx]
  exact ⟨mem, rfl, rfl, ⟨x, hx, rfl⟩, kd, hk, by rw [size, sh, kk]; rfl⟩

theorem table_lookup : ∀ x ∈ table, table.lookup x.1 = some x.2 := by decide

end Refine.Aggregate.Load.Mod
