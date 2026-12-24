import Refine.GlazeLevers.Proof.Early.Raw
import Refine.GlazeLevers.Proof.Use.Pool
/-! # The calls that all steps share -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext] {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool}
theorem sid_eq [Pool.Starts] (G : PoolIs Γ κ p P) : bytes p.run.channel.sid.val = P.run.sid := by
  have := (Pool.Starts.names G.run).1
  simpa [pool.Run.sid] using this
theorem block_spec [Pool.Starts] (G : PoolIs Γ κ p P) (msg : Slice U8) : sign.steps.Pool.block p msg ⦃ r => outcome (·.val) r = P.block (bytes msg.val) ⦄ := by
  refine spec_mono (block_raw p msg) fun r h => ?_
  unfold Pool.block need
  simp only [bytes_length, ← sid_eq G, ← G.len] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨x, rfl, e⟩ := h; rw [← e]; rfl
  all_goals (rw [h]; rfl)
theorem toss_spec (G : PoolIs Γ κ p P) : sign.steps.Pool.toss p ⦃ r => outcome (bytes ·.val) r = P.toss ⦄ := by
  unfold sign.steps.Pool.toss Pool.toss
  rw [← G.run.1.toss]
  cases p.run.toss <;> simp [core.option.Option.ok_or, outcome, orElse]
/-- The counts of a pool whose toss seed stands. -/
theorem PoolIs.counts (G : PoolIs Γ κ p P) : p.run.request.layout.per_block.val = Γ.per ∧ P.state.length ≤ 2 ^ 14 ∧ 0 < Γ.per ∧
    p.run.listed.seeds.val.length = P.state.length ∧ p.run.listed.mu.val.length = P.state.length ∧ (P.run.toss ≠ none →
      p.run.listed.e.val.length = Γ.per * P.state.length) := by
  obtain ⟨R, F⟩ := G.run
  have f := R.request.fits.2.2.2.2.1
  have a : P.run.ask.L.per = p.run.request.layout.per_block.val := R.request.layout.fields.1.symm
  have b := G.blocks.2
  have c := G.key.2.2.2.1
  refine ⟨a ▸ c, ?_, c ▸ f.1, ?_, ?_, fun t => ?_⟩
  · have := R.request.fits.blocks
    omega
  · rw [b, ← F.blocks.1, ← R.kept.1]; simp [strs]
  · rw [b, ← F.blocks.2.1, ← R.mu.1]; simp
  · have := F.toss.1 t
    obtain ⟨-, u, -⟩ := F.upload (by omega)
    rw [b, ← c, ← Layout.coins, ← u, ← R.e.2]; simp
theorem wipe_spec (w : Words64) (G : PoolIs Γ κ p P) (b : Usize) (t : P.run.toss ≠ none) (hb : b.val < P.state.length) :
    sign.steps.Pool.wipe p b ⦃ r => PoolIs Γ κ r (P.wipe b.val) ⦄ := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := G.counts
  have c7 := c6 t
  have m : (b.val + 1) * Γ.per ≤ Γ.per * P.state.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
  refine spec_mono (wipe_raw w.max p b ⟨by omega, by omega, by rw [c1]; omega⟩) ?_
  rintro _ ⟨e, mu, seeds, y, z, rfl, h1, h2, h3, h4, h5⟩
  obtain ⟨R, F⟩ := G.run
  have ee : ∀ i (h : i < e.val.length), e.val[i] = if i / Γ.per = b.val then 0#u64 else p.run.listed.e.val[i]'(by simpa [h1] using h) := by
    intro i h
    have hi : i < p.run.listed.e.val.length := by simpa [h1] using h
    have k : i / Γ.per = b.val ↔ b.val * Γ.per ≤ i ∧ i < b.val * Γ.per + Γ.per := by
      rw [Nat.div_eq_iff c3]; omega
    rw [Nat.succ_mul] at m
    simp only [h1, c1, k]
    split
    · rename_i q; simp_lists
    · rename_i q; simp_lists
  refine ⟨G.run.wipe b.val ⟨fun x hx => ?_, ?_⟩ ⟨?_, fun x hx => ?_⟩ ?_,
    G.key, G.blocks, G.state, G.called, G.waiting, G.seeded, G.ready, G.turn⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [ee i hi]; split
    · exact GlazeJoined.Sign.fp_zero.2
    · exact R.e.1 _ (List.getElem_mem _)
  · refine List.ext_getElem (by simp [Pool.Run.wipe, h1, ← R.e.2]) fun i h _ => ?_
    simp only [Pool.Run.wipe, List.getElem_map, List.getElem_mapIdx, ee i (by simpa using h), G.key.2.2.2.1, ← R.e.2, apply_ite fp,
      GlazeJoined.Sign.fp_zero.1]
  · simp only [h2, List.map_set, R.mu.1, Pool.Run.wipe]
    congr 1; funext j; fin_cases j <;> simp [fourOf, Glaze.four, h3, GlazeJoined.Sign.fp_zero.1]
  · rw [h2] at hx
    rcases List.mem_or_eq_of_mem_set hx with c | rfl
    · exact R.mu.2 _ c
    · intro v hv; rw [h3] at hv; rw [List.eq_of_mem_replicate hv]; exact GlazeJoined.Sign.fp_zero.2
  · simp only [h4, strs, List.map_set, h5, Pool.Run.wipe, ← R.kept.1]; rfl

variable {g : keys.Group} {A Φ} {K : keys.Key}
theorem hedged_spec (w : Words64) (h : Premises g A Φ K) (G : PoolIs (setting g A Φ) (keyOf g A K) p P) (step : U8) (b : ℕ) (c msg u : Slice U8)
    (hc : bytes c.val = P.ctx K.id.val b) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) (lc : c.length = 70) : sign.hedged K step c msg u ⦃ z =>
      text z.val = P.bytesOf cshake (keyOf g A K) step.val b (bytes msg.val) (bytes u.val) ∧ z.val.length = 32 ⦄ := by
  have E := env w h G.key.1
  have l := E.plain.lengths.2
  rw [hedged_eq]
  refine spec_mono (hedged_raw w.max K (keyOf g A K).nonce (by have := E.tested.set.2 _ (h.2.1 G.key.1); exact l ▸ this) step c msg u ⟨lc, hm, hu⟩) fun z e => ?_
  rw [hc] at e; exact e

end Refine.GlazeLevers.Sign
