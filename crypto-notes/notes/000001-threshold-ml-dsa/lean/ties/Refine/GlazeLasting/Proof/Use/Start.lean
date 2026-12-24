import Refine.GlazeLasting.Proof.Use.Request
import Refine.GlazeLasting.Proof.Use.Store
/-! # What a start gives -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

theorem member_ok {Γ κ μ} (h : Member.of Γ κ = .ok μ) : κ.Serves Γ ∧ μ = ⟨κ.group, κ.id, Γ.T, κ.pairs⟩ ∧ μ.Sized := by
  simp only [Member.of, need_then] at h
  split_ifs at h with a b c
  cases h; exact ⟨a, rfl, b⟩
theorem start_ok [Ext] {Γ κ l a task count fresh ρ m} (h : start Γ κ l a task count fresh = .ok (ρ, m)) :
    κ.Serves Γ ∧ ρ.ask = a ∧ a.set = κ.set ∧ (κ.id ∈ κ.set → a.set[ρ.place]? = some κ.id) ∧ (a.tossed ↔ κ.form.1 = 4) ∧ ρ.toss = none ∧
      ρ.record = none ∧ ρ.session = none ∧ ρ.Due ∧ ρ.load = l.load ∧ a.sn = Γ.sn ∧ a.key = κ.group ∧ l.store.name = a.store := by
  unfold start at h
  cases e : Member.of Γ κ with
  | error _ => rw [e] at h; cases h
  | ok μ =>
    obtain ⟨s, rfl, -⟩ := member_ok e
    cases e2 : l.admits l.load a.set with
    | error _ => simp only [e, e2, MoulinUnaided.Wire.ok_bind, MoulinUnaided.Wire.err_bind, need_then] at h; split_ifs at h <;> cases h
    | ok u =>
      simp only [e, e2, MoulinUnaided.Wire.ok_bind, need_then] at h
      split_ifs at h with c1 c2 c3 c4 c5
      cases h
      refine ⟨s, rfl, c2.2.2.1, fun m => ?_, c2.2.2.2.2.2, rfl, rfl, rfl, nofun, rfl, c2.2.1, c2.1, c2.2.2.2.1⟩
      rw [← c2.2.2.1] at m
      exact List.getElem?_idxOf m
end Refine.GlazeLasting.Pool
