import Refine.GlazeLevers.Proof.Late.Read
import Refine.GlazeLevers.Proof.Use.Held
import Refine.GlazeLevers.Proof.Use.Pool
import Refine.GlazeLevers.Proof.Use.Lanes
/-! # What a read pool meets -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem made_some {α β : Type} {S : α → β → Prop} {r y} (h : GlazeSamples.Prover.Made S r y) :
    (∃ a b, r = .Ok a ∧ y = .ok b ∧ S a b) ∨ ∃ e f, r = .Err e ∧ y = .error f := by
  cases r <;> cases y <;> first | exact h.elim | exact .inl ⟨_, _, rfl, rfl, h⟩ | exact .inr ⟨_, _, rfl, rfl⟩
/-! ## Pools -/
/-- What stands with the toss seed. -/
structure Seeded (ρ : Pool.Run) : Prop where
  (e : ρ.e.length = ρ.ask.L.coins) (leaves : ρ.leaves.length = ρ.ask.L.blocks ∧ ∀ x ∈ ρ.leaves, x.length = 48 * ρ.ask.L.per) (late : 3 ≤ ρ.round)
  (session : ∃ σ ∈ ρ.session, σ.plan = ρ.ask.plan ∧ σ.pairs.set = ρ.ask.set ∧ σ.pairs.place = ρ.place ∧ σ.load = ρ.load)
theorem seeded {ρ : Pool.Run} (h : ρ.Fine) (t : ρ.toss ≠ none) : Seeded ρ :=
  have r := h.toss.1 t
  have u := h.upload (by omega)
  ⟨u.2.1, u.2.2.1, r, u.2.2.2⟩
theorem tossed_of {ρ : Pool.Run} (h : ρ.Fine) {b : ℕ} (t : ρ.ready[b]! ≠ none) : ρ.toss ≠ none := h.seeded t

variable [Ext] {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool} (h : PoolIs Γ κ p P)
include h
theorem set_eq : nats p.run.request.set.val = P.run.ask.set := h.run.1.request.set
theorem size_eq : p.run.request.set.val.length = P.run.size ∧ P.run.size = Γ.signers ∧ 2 ≤ P.run.size ∧ P.run.size ≤ 32 := by
  have f := h.run.1.request.fits
  refine ⟨by rw [Pool.Run.size, ← set_eq h, nats_length], ?_, f.1, f.2.1⟩
  rw [Pool.Run.size, h.key.2.1]; exact h.key.1.2.2.2.2.1
theorem place_eq : p.run.place.val = P.run.place ∧ P.run.place < P.run.size := ⟨h.run.1.numbers.2.1, h.run.2.place⟩
theorem fits : P.run.ask.L.Fits := h.run.1.request.layout.fits.1
theorem per_eq : p.run.request.layout.per_block.val = Γ.per := by rw [← h.key.2.2.2.1, h.run.1.request.layout.fields.1]
theorem coin_lt {b k : ℕ} (hb : b < P.run.ask.L.blocks) (hk : k < Γ.per) : b * Γ.per + k < P.run.ask.L.coins ∧ P.run.ask.L.coins ≤ 65536 := by
  refine ⟨?_, h.run.good.coins_le⟩
  have := Nat.mul_le_mul_right Γ.per (Nat.succ_le_of_lt hb)
  rw [Layout.coins, h.key.2.2.2.1, Nat.mul_comm Γ.per]; rw [Nat.succ_mul] at this; omega
theorem names : bytes p.run.channel.sid.val = P.run.sid ∧ bytes p.run.channel.digest.val = P.run.last := ⟨h.run.1.channel.sid, h.run.1.channel.dg⟩
/-- Record and digest of a ready block. -/
theorem ready_at [Pool.Starts] (b : Usize) (hb : b.val < P.run.ask.L.blocks) (t : P.run.ready[b.val]! ≠ none) :
    ∃ rc last ρ, p.run.of_block b = ok (.Ok (rc, last)) ∧ P.run.ofBlock b.val = .ok (ρ, bytes last.val) ∧ RecordIs rc P.run.ask.L ρ := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Pool.Starts.ofBlock b h.run hb)
  obtain ⟨⟨ρ, d⟩, ey⟩ := Option.ne_none_iff_exists'.1 t
  have ey : P.run.ofBlock b.val = .ok (ρ, d) := by rw [Pool.Run.ofBlock, ey]; rfl
  rw [ey] at hx ⊢
  obtain ⟨⟨rc, last⟩, rfl, q, rfl⟩ := alike_ok hx
  exact ⟨rc, last, ρ, e, rfl, q⟩
theorem party_at (l : Usize) (hl : l.val < p.run.request.set.val.length) : P.run.ask.set[l.val]! = p.run.request.set.val[l.val].val := by
  rw [← set_eq h]; exact at_map _ _ hl
theorem state_lt {b : ℕ} : (b < P.state.length ↔ b < p.state.val.length) ∧ (b < P.state.length ↔ b < P.run.ask.L.blocks) := by
  have := h.blocks; simp only [alloc.vec.Vec.length] at this; omega
theorem refused (e : Abort) : Runs (ok (.Err e, p)) (some (.error e, P)) (Gave Γ κ) := Glaze.Runs.ok ⟨rfl, h⟩
theorem toss_of {b : ℕ} (hb : b < P.state.length) (hx : P.state[b]! ≠ .fresh) : P.run.toss ≠ none := fun c =>
  hx (h.seeded c _ (by rw [getElem!_pos P.state b hb]; exact List.getElem_mem _))
theorem record_of {b : ℕ} (_ : b < P.state.length) (hx : P.state[b]!.Late) : P.run.ready[b]! ≠ none := h.ready b hx
theorem put (v : Vec sign.Block) (b : ℕ) (x X) (hv : v.val = p.state.val.set b x) (hx : BlockIs Γ P.run.ask b x X) (t : P.run.toss ≠ none)
    (r : X.Late → P.run.ready[b]! ≠ none) : PoolIs Γ κ { p with state := v } (P.put b X) := h.put v b x X hv hx t r

theorem session_at (ts : P.run.toss ≠ none) : ∃ s σ, p.run.session = some s ∧ P.run.session = some σ ∧ SessionIs s σ ∧ σ.plan = P.run.ask.plan ∧
    σ.size = P.run.size ∧ ∀ l, P.run.On l → σ.On l := by
  obtain ⟨σ, m, e1, e2, e3, e4⟩ := (seeded h.run.2 ts).session
  have rs := h.run.1.session
  rw [m] at rs
  obtain ⟨s, es, hs⟩ : ∃ s, p.run.session = some s ∧ SessionIs s σ := by revert rs; cases p.run.session <;> simp
  exact ⟨s, σ, es, m, hs, e1, congrArg List.length e2, fun l o _ => by rw [Pairs.party, e2, e3]; exact o.2 (by simp [show P.run.session = _ from m])⟩
theorem toss_at (ts : P.run.toss ≠ none) : ∃ toss, p.run.toss = some toss ∧ P.toss = .ok (bytes toss.val) := by
  obtain ⟨toss, et⟩ : ∃ toss, p.run.toss = some toss := by
    have := h.run.1.toss; revert this; cases p.run.toss <;> simp; exact fun c => ts c.symm
  exact ⟨toss, et, by rw [Pool.toss, ← h.run.1.toss, et]; rfl⟩
/-- Another member of the set is a partner in the store. -/
theorem partner_of {L l} (hL : IsLoaded L l) (on : P.run.On l) (ts : P.run.toss ≠ none) (inside : ∀ j ∈ P.run.ask.set, j < l.store.n) {j : ℕ} (hj : j < P.run.size)
    (ne : j ≠ P.run.place) : P.run.ask.set[j]! < l.store.n ∧ P.run.ask.set[j]! ≠ l.store.party ∧ l.place P.run.ask.set[j]! < l.store.partners.length := by
  obtain ⟨-, σ, -, eσ, -⟩ := session_at h ts
  have pl := (place_eq h).2
  have a : P.run.ask.set[j]! < l.store.n := inside _ (by rw [getElem!_pos P.run.ask.set j hj]; exact List.getElem_mem _)
  have b : P.run.ask.set[j]! ≠ l.store.party := by
    rw [on.2 (by simp [eσ]), Pool.Run.party, getElem!_pos P.run.ask.set j hj, getElem!_pos P.run.ask.set _ pl]
    exact fun e => ne ((List.Nodup.getElem_inj_iff (h.run.1.request.fits.2.2.1.imp Nat.ne_of_lt)).1 e)
  have c := hL.store.fine.counts
  refine ⟨a, b, ?_⟩
  rw [hL.store.fine.partners, GlazeSamples.Loaded.place]
  split <;> omega

end Refine.GlazeLevers.Late
