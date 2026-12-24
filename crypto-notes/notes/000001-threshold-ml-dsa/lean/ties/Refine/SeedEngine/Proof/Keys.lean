import Refine.SeedEngine.Proof.Keys.Store
import Refine.SeedEngine.Proof.Keys.Deal
import Refine.SeedEngine.Proof.Keys.Pair
import Refine.SeedEngine.Proof.Keys.Misses
import Refine.SeedEngine.Proof.Small
/-! # Terms, sets and stored keys -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.Mldsa (Gives read)

@[step] theorem small_spec (t : keys.Terms) (h : Valid t) : keys.Terms.small t ⦃ e => IsSmall e (degreeOf t) ⦄ := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold keys.Terms.small
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨e, he⟩
  rwa [degreeOf, ← hi, ← hj]
theorem onTerms : OnTerms := fun W t => ⟨valid_spec W t, fun h => ⟨small_spec t h, encodeTerms_spec t h, covers_spec W t h,
  fun s hs => slot_spec t s h hs, fun j hj => covers_of_spec W t j h hj⟩, fun n f w h1 hf hn => sets_spec W n f w h1 hf hn⟩
theorem onTerms_holds : OnTerms := onTerms
theorem misses_holds : Misses := missed
theorem stores_holds : Stores := stores
theorem streams_holds : Streams := streams
theorem deals_holds : Deals := deals
theorem origins_holds : Origins := ⟨Store.origin_encode_spec, Store.originBytes_inj, Store.origin_decode_spec, Store.report_of_spec,
  Store.report_encode_spec⟩
theorem hands_holds : Hands := hands
theorem namesOrigin_holds : NamesOrigin := fun b => by
  simp only [keys.Origin.of, lift, bind_tc_ok]
  step with digest_spec "seed-engine/origin" _ (by unfold Label; decide) as ⟨d, hd⟩
  exact ⟨d, rfl, by rw [hd, Deal.joined_one]⟩
/-- The same as an equation. -/
theorem origin_of (b : Slice U8) : ∃ d, keys.Origin.of b = ok (.Dealt d) ∧ bytes d.val = digest "seed-engine/origin" (bytes b.val) := by
  obtain ⟨_, e, d, rfl, h⟩ := spec_imp_exists (namesOrigin_holds b)
  exact ⟨d, e, h⟩
theorem storesOn_holds : StoresOn := storesOn
theorem dealsOn_holds : DealsOn := dealsOn

end Refine.SeedEngine.Proof
