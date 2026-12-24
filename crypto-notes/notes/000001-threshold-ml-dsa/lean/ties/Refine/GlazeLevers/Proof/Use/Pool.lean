import Refine.GlazeLevers.Proof.Use.Request
/-! # What the steps of a block read of a pool, and what they may change -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs

variable {r : pool.Run} {ρ : Run}
namespace Run.Fine
variable (h : ρ.Fine)
include h
theorem late (t : ρ.toss ≠ none) : 3 ≤ ρ.round := h.toss.1 t
/-- A ready block stands in the second round of the chain or later. -/
theorem chained {b : ℕ} (t : ρ.ready[b]! ≠ none) : 2 ≤ ρ.chain.round ∧ ρ.ask.multiply < ρ.round := by
  have := h.chain.1.2.2.2.1 _ (List.mem_of_getElem? ((h.ready b).1 t)); have := h.chain.1.2.1; have := h.chain.2.1
  split at this <;> omega
theorem seeded {b : ℕ} (t : ρ.ready[b]! ≠ none) : ρ.toss ≠ none := h.toss.2 (by have := h.chained t; have := Ask.multiply_le (a := ρ.ask); omega)
theorem eight {b : ℕ} (t : ρ.ready[b]! ≠ none) : ∀ σ ∈ ρ.session, σ.stage = 8 := fun σ e => by
  have := h.chained t; rw [h.stage (by omega) σ e, if_neg (by omega)]
/-- The lengths once the toss seed stands. -/
theorem shapes (t : ρ.toss ≠ none) : ρ.e.length = ρ.ask.L.coins ∧ ρ.leaves.length = ρ.ask.L.blocks ∧
    (∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) ∧ ρ.list.length = ρ.size * ρ.ask.entry ∧
    ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load := by
  have late := h.late t
  obtain ⟨-, a, b, c⟩ := h.upload (by omega)
  exact ⟨a, b.1, b.2, (h.heard (by omega)).2, c⟩
theorem wipe (b) : (ρ.wipe b).Fine :=
  ⟨h.place, h.ch, h.waiting, by simpa [Run.wipe] using h.blocks, fun z => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.first z
      exact ⟨a1, a2, by simp [Run.wipe, a3], a4, a5⟩,
    fun z => by simpa [Run.wipe] using h.upload z, h.heard, h.toss, h.chain, h.stage, h.programs, h.ready, h.spare, h.next⟩
theorem session {σ σ'} (e : ρ.session = some σ) (k : σ'.plan = σ.plan ∧ σ'.pairs = σ.pairs ∧ σ'.load = σ.load ∧ σ'.stage = σ.stage) :
    Run.Fine { ρ with session := some σ' } := by
  have late : 1 ≤ ρ.round := by by_contra z; have := (h.first (by omega)).2.2.2.2.1; simp [e] at this
  obtain ⟨a1, a2, a3, s, es, a4⟩ := h.upload late
  obtain rfl : σ = s := Option.some.inj (e.symm.trans es)
  exact ⟨h.place, h.ch, h.waiting, h.blocks, fun z => by simp only at z; omega, fun _ => ⟨a1, a2, a3, σ', rfl, by rw [k.1, k.2.1, k.2.2.1]; exact a4⟩,
    h.heard, h.toss, h.chain, fun z _ x => by cases x; exact k.2.2.2.trans (h.stage z σ e), h.programs, h.ready, h.spare, h.next⟩
theorem early (g : 1 ≤ ρ.ask.L.blocks) (lt : ρ.round < ρ.ask.multiply) : ρ.chain = .start ρ.ask.L ρ.ask.ahead ∧ ¬ ρ.Over ∧ ∀ b : ℕ, ρ.ready[b]! = none := by
  have none' (b : ℕ) : ρ.ready[b]! = none := by by_contra z; have := h.chained z; omega
  have c := h.chain.2.1
  by_cases o : ρ.Over
  · have len : 0 < ρ.chain.steps.length := by have := o.2; unfold Chain.Waits at this; have := h.chain.1.1; omega
    have s := o.1 _ (List.getElem_mem len); have t := h.chain.1.2.2.2.1 _ (List.getElem_mem len); have := h.chain.1.2.1
    rw [if_pos o] at c; omega
  · exact ⟨h.chain.2.2 (by rw [if_neg o] at c; omega), o, none'⟩
end Run.Fine
namespace RunIs
variable (h : RunIs r ρ)
include h
theorem fits : ρ.ask.Fits := h.1.request.fits
theorem sid_length : ρ.sid.length = 64 := by rw [Run.sid, ← h.1.channel.sid]; simp
theorem last_length : ρ.last.length = 64 := by rw [Run.last, ← h.1.channel.dg]; simp
/-- A wipe of block b. -/
theorem wipe (b) {e mu seeds} (he : Holds e.val (ρ.wipe b).e) (hm : mu.val.map fourOf = (ρ.wipe b).mu ∧ ∀ x ∈ mu.val, Words x.val)
    (hs : strs seeds.val = (ρ.wipe b).seeds) :
    RunIs { r with listed := { r.listed with e, mu, seeds } } (ρ.wipe b) :=
  ⟨{ h.1 with e := he, mu := hm, kept := ⟨hs, h.1.kept.2⟩ }, h.2.wipe b⟩
/-- A new value of the session, at the same stage. -/
theorem session {s σ σ'} (e : ρ.session = some σ) (hs : SessionIs s σ') (k : σ'.plan = σ.plan ∧ σ'.pairs = σ.pairs ∧ σ'.load = σ.load ∧ σ'.stage = σ.stage) :
    RunIs { r with session := some s } { ρ with session := some σ' } := ⟨{ h.1 with session := .some hs }, h.2.session e k⟩
theorem good : ρ.ask.L.Good := h.1.request.layout.good
theorem small : ρ.chain.steps.length ≤ 2 ^ 14 ∧ ρ.chain.round ≤ 2 ^ 18 ∧ ρ.round ≤ 2 ^ 19 := by
  have := h.2.chain.1.small h.good; have := h.2.chain.2.1; have := Ask.multiply_le (a := ρ.ask); omega
end RunIs
end Refine.GlazeLevers.Pool
