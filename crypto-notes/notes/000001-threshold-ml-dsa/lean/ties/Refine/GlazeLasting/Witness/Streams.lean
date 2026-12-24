import Refine.GlazeLasting.Proof.Streams.Top
import Refine.GlazeLasting.Proof.Use.Arith
/-! # The premises on members, pairs, draws and sponges can be met -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (Words64)

def four : alloc.vec.Vec (Array U8 32#usize) :=
  ⟨Array.to_slice (Array.make 4#usize [Array.repeat 32#usize 1#u8, Array.repeat 32#usize 2#u8, Array.repeat 32#usize 3#u8, Array.repeat 32#usize 4#u8])⟩
def one : member.Member := ⟨Array.repeat 64#usize 0#u8, 1#usize, 2#usize, ⟨four⟩⟩
def two : Slice Usize := Array.to_slice (Array.make 2#usize [1#usize, 3#usize])

/-- **The readings are met.** A member that passes its tests lies in a set, the code makes its pairs, a key of draws and a prefix, and the four chains of a session are chains. -/
theorem met [Ext] (w : Words64) [Arith.Laws] : (∃ m μ set p, IsMember m μ ∧ μ.tested = .ok μ ∧ μ.Among (nats set.val) ∧ pairs.Pairs.new m set = ok p ∧ PairsIs p (.of μ (nats set.val))) ∧
    (∃ a d key, draws.Draws.new a a = ok d ∧ DrawsIs d key) ∧ (∃ s l x p pre, Spells s l ∧ Parts 24 x ∧ lanes.Prefix.new s x = ok p ∧ IsPrefix p pre) ∧
    ∀ c ∈ [params.NOISE, params.PROJECTION, params.PRODUCT, params.LANE], ∃ x n last, c = ok x ∧ IsChain x n last := by
  have L := claim w
  refine ⟨?_, ?_, ?_, ?_⟩
  · have m : IsMember one _ := ⟨rfl, by simp [Member.Sized, one, four, Glaze.strs, Array.make]⟩
    have a : Member.Among ⟨bytes one.key.val, one.party.val, one.threshold.val, Glaze.strs one.pairs.val.val⟩ (nats two.val) := by
      simp [Member.Among, one, two, four, Glaze.strs, nats, Array.make]
    obtain ⟨p, e, h⟩ := spec_imp_exists (L.new two m a)
    refine ⟨_, _, _, p, m, ?_, a, e, h⟩
    rw [Member.tested, need, if_pos m.2, need, if_pos (by simp only [one, four, Glaze.strs, vec_mk_val, to_slice_val, Array.make_val, List.map_cons, List.map_nil, Array.repeat_val]; decide)]; rfl
  · obtain ⟨d, e, h⟩ := spec_imp_exists (L.draws_new one.key one.key)
    exact ⟨_, d, _, e, h⟩
  · have x : ∀ k, Parts k (Array.to_slice (Array.make 0#usize [])) := fun k => ⟨by simp, by simp [Array.make]⟩
    obtain ⟨p, e, h⟩ := spec_imp_exists ((Sponges.claim w).new _ (spells "glaze-lasting/node" (by simp)) (x 28))
    exact ⟨_, _, _, p, _, spells _ (by simp), x 24, e, h⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · obtain ⟨x, e, h⟩ := spec_imp_exists noise_spec; exact ⟨x, 18, 185 * 2 ^ 42, e, h.1, by exact_mod_cast h.2, by omega, by omega⟩
    · obtain ⟨x, e, h⟩ := spec_imp_exists projection_spec; exact ⟨x, 23, 185 * 2 ^ 56, e, h.1, by exact_mod_cast h.2, by omega, by omega⟩
    · obtain ⟨x, e, h⟩ := spec_imp_exists product_spec; exact ⟨x, 44, 190 * 2 ^ 114, e, h.1, by exact_mod_cast h.2, by omega, by omega⟩
    · obtain ⟨x, e, h⟩ := spec_imp_exists lane_spec; exact ⟨x, 39, 208 * 2 ^ 99, e, h.1, by exact_mod_cast h.2, by omega, by omega⟩

end Refine.GlazeLasting.Streams
