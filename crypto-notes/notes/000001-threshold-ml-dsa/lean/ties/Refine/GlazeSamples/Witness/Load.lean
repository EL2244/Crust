import Refine.GlazeSamples.Proof.Load
import Refine.GlazeLasting.Main
import Refine.GlazeLasting.Witness.Streams
/-! # The premises on stores can be met -/
noncomputable section
namespace Refine.GlazeSamples.Load
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples
open GlazeLasting (Member IsMember)

/-- Each member of the right sizes has a store whose entries lie at the lower ends of their ranges. -/
theorem some_store (μ : Member) (h : μ.Sized) (k : μ.key.length = 64) : ∃ σ : Store, Of σ μ ∧ σ.own = .replicate 9984 (-256) := by
  let z : Common.Bytes := .replicate 64 0
  let s : Side := ⟨.replicate 199680 (-2 ^ 23), .replicate 8192 1⟩
  have ok : s.Ok := ⟨List.length_replicate, fun x m => by rw [List.eq_of_mem_replicate m]; norm_num, List.length_replicate⟩
  refine ⟨⟨μ.key, z, z, μ.pairs[μ.party]!, μ.party, μ.T, μ.pairs.length, .replicate 143360 1, .replicate 9984 (-256),
    .replicate (μ.pairs.length - 1) ⟨s, .replicate 20 (-1024), s⟩⟩, ⟨⟨h, List.length_replicate, ⟨List.length_replicate, fun x m => by rw [List.eq_of_mem_replicate m]; norm_num⟩,
    List.length_replicate, fun p m => ?_⟩, ⟨k, List.length_replicate, List.length_replicate⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  rw [List.eq_of_mem_replicate m]
  exact ⟨ok, ⟨List.length_replicate, fun x m => by rw [List.eq_of_mem_replicate m]; norm_num⟩, ok⟩
theorem slice_of (y : Common.Bytes) (h : y.length < 2 ^ 32) : ∃ s : Slice U8, bytes s.val = y := by
  have := usize_big
  refine ⟨.from (y.map fun b => ⟨BitVec.ofFin b⟩) (by rw [List.length_map]; omega), ?_⟩
  rw [Slice.from_val, bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)
/-- **The inner load gives a store** for some member, with the mark of party 2 set, if Load::fresh returns. -/
theorem met [Ext] (w : Glaze.Words64) {fresh} (hf : glaze_lasting.ext.Load.fresh = .ok fresh) : ∃ m μ b marks L l, IsMember m μ ∧ store.Loaded.impl.load m b marks = .ok (.Ok L) ∧ IsLoaded L l ∧ l.marked = .ok [2] := by
  obtain ⟨⟨_, _⟩, -⟩ := GlazeLasting.Main.field; obtain ⟨-, -, _, -⟩ := GlazeLasting.Main.streamed w; obtain ⟨_, -⟩ := GlazeLasting.Main.ringed w
  have hm : IsMember GlazeLasting.Streams.one _ := ⟨rfl, by simp [Member.Sized, GlazeLasting.Streams.one, GlazeLasting.Streams.four, Glaze.strs]⟩
  obtain ⟨σ, hs, -⟩ := some_store _ hm.2 (by simp)
  have n4 : σ.n = 4 := by rw [hs.member.2.2.2.1]; simp [GlazeLasting.Streams.one, GlazeLasting.Streams.four, Glaze.strs]
  have e := meaning.1 GlazeLasting.Ring.text σ _ fresh.id hs 4 (by norm_num)
  have len : σ.listed.length < 2 ^ 32 := by
    by_contra c
    simp only [Loaded.of, Store.read, GlazeLasting.need_then] at e
    rw [if_pos (by omega)] at e
    split at e
    · rw [if_neg (by rw [← hs.member.2.2.2.1, n4, Store.size]; omega)] at e; cases e
    · cases e
  obtain ⟨b, hb⟩ := slice_of _ len
  obtain ⟨k, hk⟩ := slice_of (σ.record 4) (by rw [record_length]; norm_num)
  obtain ⟨r, er, h⟩ := spec_imp_exists ((loads GlazeLasting.Ring.text).load b k hm hf)
  rw [hb, hk, e] at h
  cases r with
  | Ok L => exact ⟨_, _, b, k, L, _, hm, er, h, by rw [Loaded.marked, GlazeLasting.need_then, if_pos (by simp), n4]; exact congrArg Except.ok (show (List.range 4).filter (Nat.testBit 4) = [2] by decide)⟩
  | Err _ => exact h.elim
end Refine.GlazeSamples.Load
