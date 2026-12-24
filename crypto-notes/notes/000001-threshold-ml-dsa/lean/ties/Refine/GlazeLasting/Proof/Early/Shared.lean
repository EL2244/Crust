import Refine.GlazeLasting.Proof.Early.Raw
import Refine.GlazeLasting.Proof.Use.Layout
/-! # The calls that all steps share -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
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

variable [Ext] {O : Relation.Fns} {Γ : Setting} {κ : Key} {p : sign.Pool} {P : Pool O.Part}
theorem sid_eq [Pool.Starts] (G : PoolIs O Γ κ p P) : bytes p.run.channel.sid.val = P.run.sid := by
  have := (Pool.Starts.names G.run).1
  simpa [pool.Run.sid] using this
theorem block_spec [Pool.Starts] (G : PoolIs O Γ κ p P) (msg : Slice U8) : sign.steps.Pool.block p msg ⦃ r => outcome (·.val) r = P.block (bytes msg.val) ⦄ := by
  refine spec_mono (block_raw p msg) fun r h => ?_
  unfold Pool.block need
  simp only [bytes_length, ← sid_eq G, ← G.len] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨x, rfl, e⟩ := h; rw [← e]; rfl
  all_goals (rw [h]; rfl)
theorem toss_spec (G : PoolIs O Γ κ p P) : sign.steps.Pool.toss p ⦃ r => outcome (bytes ·.val) r = P.toss ⦄ := by
  unfold sign.steps.Pool.toss Pool.toss
  rw [← G.run.1.toss]
  cases p.run.toss <;> simp [core.option.Option.ok_or, outcome, orElse]
/-- The counts of a pool whose toss seed stands. -/
theorem PoolIs.counts (G : PoolIs O Γ κ p P) : p.run.request.layout.per_block.val = Γ.per ∧ P.state.length ≤ 2 ^ 14 ∧ 0 < Γ.per ∧
    p.run.listed.seeds.val.length = P.state.length ∧ p.run.listed.mu.val.length = P.state.length ∧ (P.run.toss ≠ none →
      p.run.listed.caps.val.length = P.state.length ∧ p.run.listed.e.val.length = Γ.per * P.state.length) := by
  obtain ⟨R, F⟩ := G.run
  have f := R.request.fits.2.2.2.2.1
  have a : P.run.ask.L.per = p.run.request.layout.per_block.val := by rw [R.request.layout.fields]
  have b := G.blocks.2
  have c := G.key.2.2.2.1
  refine ⟨a ▸ c, ?_, c ▸ f.1, ?_, ?_, fun t => ?_⟩
  · have := f.2.2.2.2.2.2.2.1
    have := f.1
    simp only [Layout.used, Layout.spare, Layout.mu, Layout.source] at *
    omega
  · rw [b, ← F.blocks.1, ← R.kept.1]; simp [strs]
  · rw [b, ← F.blocks.2, ← R.mu.1]; simp
  · have := F.toss.1 t
    obtain ⟨-, u, v, -⟩ := F.upload (by split at this <;> omega)
    exact ⟨by rw [b, ← v, ← R.kept.2.1]; simp [owned], by rw [b, ← c, ← Layout.coins, ← u, ← R.e.2]; simp⟩
theorem wipe_spec (w : Words64) (G : PoolIs O Γ κ p P) (b : Usize) (t : P.run.toss ≠ none) (hb : b.val < P.state.length) :
    sign.steps.Pool.wipe p b ⦃ r => PoolIs O Γ κ r (P.wipe b.val) ⦄ := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := G.counts
  obtain ⟨c6, c7⟩ := c6 t
  have m : (b.val + 1) * Γ.per ≤ Γ.per * P.state.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hb
  refine spec_mono (wipe_raw w.max p b ⟨by omega, by omega, by omega, by rw [c1]; omega⟩) ?_
  rintro _ ⟨e, mu, seeds, caps, y, z, rfl, h1, h2, h3, h4, h5, h6⟩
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
  refine ⟨⟨{ R with e := ⟨fun x hx => ?_, ?_⟩, mu := ⟨?_, fun x hx => ?_⟩, kept := ⟨?_, ?_, R.kept.2.2⟩ },
    { F with blocks := ⟨by simpa [Pool.wipe, Pool.Run.wipe] using F.blocks.1, by simpa [Pool.wipe, Pool.Run.wipe] using F.blocks.2⟩
             first := fun h => ?_, upload := fun h => by simpa [Pool.wipe, Pool.Run.wipe] using F.upload h }⟩,
    G.key, G.blocks, G.state, G.called, G.waiting, G.seeded, G.ready, G.stage, G.turn⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [ee i hi]; split
    · exact GlazeJoined.Sign.fp_zero.2
    · exact R.e.1 _ (List.getElem_mem _)
  · refine List.ext_getElem (by simp [Pool.wipe, Pool.Run.wipe, h1, ← R.e.2]) fun i h _ => ?_
    simp only [Pool.wipe, Pool.Run.wipe, List.getElem_map, List.getElem_mapIdx, ee i (by simpa using h), G.key.2.2.2.1, ← R.e.2, apply_ite fp,
      GlazeJoined.Sign.fp_zero.1]
  · simp only [h2, List.map_set, R.mu.1, Pool.wipe, Pool.Run.wipe]
    congr 1; funext j; fin_cases j <;> simp [fourOf, Glaze.four, h3, GlazeJoined.Sign.fp_zero.1]
  · rw [h2] at hx
    rcases List.mem_or_eq_of_mem_set hx with c | rfl
    · exact R.mu.2 _ c
    · intro v hv; rw [h3] at hv; rw [List.eq_of_mem_replicate hv]; exact GlazeJoined.Sign.fp_zero.2
  · simp only [h4, strs, List.map_set, h5, Pool.wipe, Pool.Run.wipe, ← R.kept.1]; rfl
  · simp only [h6, owned, List.map_set, Pool.wipe, Pool.Run.wipe, ← R.kept.2.1]; rfl
  · have := F.toss.1 t
    have h : P.run.round = 0 := h
    split at this <;> omega

variable {g : keys.Group} {A Φ} {K : keys.Key}
theorem env (w : Words64) (h : Premises g A Φ K) (s : (keyOf g A K).Serves (setting g A Φ)) : Env g A Φ K := ⟨w, h.1, s, h.2.2 s⟩
theorem hedged_spec (w : Words64) (h : Premises g A Φ K) (G : PoolIs O (setting g A Φ) (keyOf g A K) p P) (step : U8) (b : ℕ) (c msg u : Slice U8)
    (hc : bytes c.val = P.ctx K.id.val b) (hm : msg.length < 2 ^ 32) (hu : u.length < 2 ^ 32) (lc : c.length = 70) : sign.hedged K step c msg u ⦃ z =>
      text z.val = P.bytesOf cshake (keyOf g A K) step.val b (bytes msg.val) (bytes u.val) ∧ z.val.length = 32 ⦄ := by
  have E := env w h G.key.1
  have l := E.plain.lengths.2
  refine spec_mono (hedged_raw w.max K (keyOf g A K).nonce (by have := E.tested.set.2 _ (h.2.1 G.key.1); exact l ▸ this) step c msg u ⟨lc, hm, hu⟩) fun z e => ?_
  rw [hc] at e; exact e

end Refine.GlazeLasting.Sign
