import Refine.GlazeLasting.Proof.Use.Request
/-! # What the steps of a block read of a pool, and what they may change -/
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

variable {r : pool.Run} {ρ : Run}
namespace Run.Fine
variable (h : ρ.Fine)
include h
theorem late (t : ρ.toss ≠ none) : (if ρ.ask.tossed then 5 else 3) ≤ ρ.round := h.toss.1 t
theorem seeded (t : ρ.record ≠ none) : ρ.toss ≠ none := h.toss.2 (by have := h.record t; split <;> omega)
/-- The lengths once the toss seed stands. -/
theorem shapes (t : ρ.toss ≠ none) : ρ.e.length = ρ.ask.L.coins ∧ ρ.caps.length = ρ.ask.L.blocks ∧ ρ.leaves.length = ρ.ask.L.blocks ∧
    (∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) ∧ ρ.list.length = ρ.size * ρ.ask.entry ∧
    (ρ.ask.tossed → ρ.roots.length = ρ.size * ρ.ask.entry ∧ ρ.halves.length = 48 * ρ.ask.L.blocks) ∧
    ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load := by
  have late := h.late t
  have lv := h.leaves
  have hd := h.heard
  have ls := h.listed
  cases e : ρ.ask.tossed <;> simp only [e, if_true, if_false, Bool.false_eq_true] at late lv hd ⊢ <;>
    obtain ⟨-, a, b, c⟩ := h.upload (by omega) <;> rw [if_pos (by omega)] at lv
  · exact ⟨a, b, lv.1, lv.2.1, (hd (by omega)).2, nofun, c⟩
  · exact ⟨a, b, lv.1, lv.2.1, ls (by omega), fun _ => ⟨(hd (by omega)).2, lv.2.2⟩, c⟩
theorem wipe (b) : (ρ.wipe b).Fine :=
  ⟨h.place, h.ch, h.waiting, by simpa [Run.wipe] using h.blocks, fun z => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.first z
      exact ⟨a1, a2, by simp [Run.wipe, a3], by simp [Run.wipe, a4], a5⟩,
    fun z => by simpa [Run.wipe] using h.upload z, h.leaves, h.heard, h.listed, h.toss, h.program, h.record⟩
theorem session (t : ρ.record ≠ none) {σ σ'} (e : ρ.session = some σ) (k : σ'.plan = σ.plan ∧ σ'.pairs = σ.pairs ∧ σ'.load = σ.load) :
    Run.Fine { ρ with session := some σ' } := by
  have late := h.record t
  obtain ⟨a1, a2, a3, s, es, a4⟩ := h.upload (by omega)
  obtain rfl : σ = s := Option.some.inj (e.symm.trans es)
  exact ⟨h.place, h.ch, h.waiting, h.blocks, fun z => by simp only at z; omega, fun _ => ⟨a1, a2, a3, σ', rfl, by rw [k.1, k.2.1, k.2.2]; exact a4⟩,
    h.leaves, h.heard, h.listed, h.toss, fun _ z => absurd z t, h.record⟩
end Run.Fine
namespace RunIs
variable (h : RunIs r ρ)
include h
theorem fits : ρ.ask.Fits := h.1.request.fits
theorem sid_length : ρ.sid.length = 64 := by rw [Run.sid, ← h.1.channel.sid]; simp
theorem last_length : ρ.last.length = 64 := by rw [Run.last, ← h.1.channel.dg]; simp
/-- A wipe of block b. -/
theorem wipe (b) {e mu seeds caps} (he : Holds e.val (ρ.wipe b).e) (hm : mu.val.map fourOf = (ρ.wipe b).mu ∧ ∀ x ∈ mu.val, Words x.val)
    (hs : strs seeds.val = (ρ.wipe b).seeds) (hc : owned caps.val = (ρ.wipe b).caps) :
    RunIs { r with listed := { r.listed with e, mu, seeds, caps } } (ρ.wipe b) :=
  ⟨{ h.1 with e := he, mu := hm, kept := ⟨hs, hc, h.1.kept.2.2⟩ }, h.2.wipe b⟩
/-- A new value of the session of a ready pool. -/
theorem session (t : ρ.record ≠ none) {s σ σ'} (e : ρ.session = some σ) (hs : SessionIs s σ')
    (k : σ'.plan = σ.plan ∧ σ'.pairs = σ.pairs ∧ σ'.load = σ.load) : RunIs { r with session := some s } { ρ with session := some σ' } :=
  ⟨{ h.1 with session := .some hs }, h.2.session t e k⟩
end RunIs
end Refine.GlazeLasting.Pool
