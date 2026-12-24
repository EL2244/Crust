import Refine.GlazeLasting.Proof.Session.Gate
import Refine.GlazeLasting.Proof.Ring.Base
/-! # The reading of a session is met at each stage -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting

def many {T : Type} (x : T) (n : ℕ) (h : n ≤ 2 ^ 20 := by norm_num) : alloc.vec.Vec T := .from (.replicate n x) (by rw [List.length_replicate]; have := big_size; omega)
@[simp] theorem many_val {T : Type} (x : T) (n h) : (many x n h).val = .replicate n x := alloc.vec.Vec.from_val ..

/-- **At each stage some value is read as a session**, with draws, a matrix and weights of the early test, on two members and 256 slots. -/
theorem met [Arith.Laws] [Q : Quad.Laws] [Code.Laws] (k : U8) : ∃ s σ, SessionIs s σ ∧ σ.stage = k.val ∧ σ.draws.isSome ∧ σ.matrix.isSome ∧ σ.early.isSome := by
  have zs (n h) : AreZ (many zq.Zq.ZERO n h).val (.replicate n 0) := by rw [many_val]; exact .replicate isZ_zero n
  obtain ⟨g, -, hg⟩ := spec_imp_exists (Code.Laws.grouped (many zq.Zq.ZERO 8192).slice _ (zs ..) (by rw [List.length_replicate]; norm_num))
  obtain ⟨t, -, ht⟩ := spec_imp_exists (Code.Laws.encode (many zq.Zq.ZERO 48).slice _ (zs ..) (by simp [-List.reduceReplicate]))
  obtain ⟨u, -, hu⟩ := spec_imp_exists (Code.Laws.encode (many zq.Zq.ZERO 60).slice _ (zs ..) (by simp [-List.reduceReplicate]))
  generalize hW : Code.encode (List.replicate 8192 0) = W at hg
  have lW : W.length = 683 := by rw [← hW, Code.encode_length, List.length_replicate]
  clear hW
  generalize hU : Code.encode (List.replicate 60 0) = U at hu
  have lU : U.length = 5 := by simp [-List.reduceReplicate, ← hU]
  have hV : IsVectors ⟨1#usize, 32#usize, many zq.four.Four.ZERO 2048⟩ 32 [[]] := ⟨rfl, rfl, by simp [-List.reduceReplicate], by omega, by simp [-List.reduceReplicate], fun a ha j hj b hb => by
    obtain rfl : j = 0 := by simpa using hj
    rw [many_val, getElem!_pos _ _ (by rw [List.length_replicate]; simp; omega), List.getElem_replicate]
    exact (Q.zero.mono (by norm_num)).congr fun l _ => rfl⟩
  have hM : Matrix.Is ⟨256#usize, many 0#i16 12288⟩ 256 (.replicate 48 (.replicate 256 0)) := ⟨by simp [-List.reduceReplicate], ⟨by simp [-List.reduceReplicate], fun x hx => by
    rw [List.eq_of_mem_replicate hx]; exact ⟨List.length_replicate .., fun a ha => by simp [-List.reduceReplicate, List.eq_of_mem_replicate ha]⟩⟩, by
    rw [many_val, List.map_replicate, List.flatten_replicate_replicate]; rfl⟩
  let z64 := Array.repeat 64#usize 0#u8
  let late (n a : ℕ) := if k.val ≤ a then 0 else n
  have small (n a) (h : n ≤ 256) : late n a ≤ 2 ^ 20 := by simp only [late]; split <;> omega
  refine ⟨⟨⟨.from [0#usize, 1#usize] (by simp; scalar_tac), 0#usize, ⟨many (Array.repeat 32#usize 0#u8) 2⟩⟩, ⟨many false 256, 0#usize, 3#usize⟩, z64, ⟨0⟩, z64, z64, k, some (many 0#u8 64),
      _, many zq.Zq.ZERO 2, many zq.Zq.ZERO 256, many zq.Zq.ZERO 256, many zq.Zq.ZERO (late 256 1) (small _ _ le_rfl), many 0#i64 256, many 0#u64 256, many 0#u64 256,
      many moulin_mpc.ring.int192.I192.ZERO 48, many 0#i128 (late 48 2) (small _ _ (by omega)), some _, some ⟨many zq.Zq.ZERO 48, many zq.Zq.ZERO 256, Array.make 1#usize [g], t⟩,
      many zq.Zq.ZERO 0, many zq.Zq.ZERO 2, many ⟨u, u⟩ 1, many ⟨u⟩ (late 1 1) (small _ _ (by omega)), Array.repeat 2#usize 0#u64, 0#u64⟩,
    { pairs := _, plan := _, store := _, sid := _, tossed := _, load := 0, stage := k.val, spent := 0, draws := some _, a := [[]], weights := _, keyed := _, rest := _, ct := _
      masks := _, pads := _, phase := .replicate 256 0, y := .replicate 48 0, z := .replicate (late 48 2) 0, slots := .replicate 256 0, squares := .replicate 256 0
      matrix := some _, early := some ⟨_, _, W⟩, fresh := [⟨U, U⟩], keys := .replicate (late 1 1) U, off := false, failed := false },
    ⟨⟨rfl, by simp [-List.reduceReplicate, nats, Glaze.strs]⟩, rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, .some ⟨rfl, by simp [-List.reduceReplicate, Glaze.text]⟩, hV, ⟨zs 2 (by norm_num), zs 256 (by norm_num), zs 256 (by norm_num), zs _ (small _ _ le_rfl), zs 0 (by norm_num), zs 2 (by norm_num)⟩,
      ⟨by simp [-List.reduceReplicate], by simp [-List.reduceReplicate, MoulinUnaided.Ring.big_zero], by simp [-List.reduceReplicate]⟩, ⟨by simp [-List.reduceReplicate, MoulinUnaided.Wire.Holding, nats], by simp [-List.reduceReplicate, MoulinUnaided.Wire.Holding, nats]⟩, .some (by simpa [-List.reduceReplicate, planOf, Plan.n] using hM),
      .some ⟨zs 48 (by norm_num), zs 256 (by norm_num), by simpa using hg, ht⟩, by simpa using ⟨hu, hu⟩, ?_, by simp [-List.reduceReplicate], ?_⟩, rfl, rfl, rfl, rfl⟩
  · rw [many_val]; simp only [late]; split
    · exact .nil
    · exact .cons hu .nil
  · constructor <;> simp [-List.reduceReplicate, planOf, Plan.n, Plan.Fits, Plan.pads, Plan.places, Plan.cover, Plan.rows, Plan.first, Sess.size, nats, lU, lW, late] <;> omega

end Refine.GlazeLasting.Session
