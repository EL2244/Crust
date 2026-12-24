import Refine.Pingo.Proof.Bodies
import Pingo.Statement.Stock
/-! # A signer can hold seeds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Witness

/-- Calls that never end, and floats that leave each value to the program. -/
@[reducible] def idle : Ext where
  proof_block_commit _ _ _ _ := div
  proof_leaf _ _ _ _ := div
  proof_prove _ _ _ _ _ _ := div
  latent_rotation_propose _ _ := ok (0#i64, 0#i64, true)
  latent_Twist_matrix _ := div

/-- Among five signers with two corrupt, new gives the first signer its seeds for six sets. -/
theorem held (hw : Words64) : ∃ (π : Places 5 F) (set : Slice Usize) (v : _) (s : seeds.Seeds) (j : Fin 5) (g : Sets 5 2 → ℕ) (σ : Sets 5 2 → Bytes),
    Counts π ∧ seeds.Seeds.new set 2#usize 0#usize v = ok (some s) ∧ IsSeeds π s j g σ := by
  have hc : Counts (counting 5 (by norm_num [prime])) := fun _ => rfl
  have big := usize_big
  let set : Slice Usize := .from [0#usize, 1#usize, 2#usize, 3#usize, 4#usize] (by simp; omega)
  let v : alloc.vec.Vec (Std.Array U8 32#usize) := .from (List.replicate 6 (Array.repeat 32#usize 0#u8)) (by simp; omega)
  obtain ⟨r, e, h1, h2⟩ := spec_imp_exists ((makes (laws hw) hw 5 _ hc).1 5 2 (.refl _) set 2#usize 0#usize v (by norm_num)
    (by simp [set, nats, List.ofFn_succ]) rfl)
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 (h1 (by simp [SizesOfRow]) (by simp) (by simp [v]; rfl))
  obtain ⟨-, -, -, j, σ, h⟩ := h2 s rfl
  exact ⟨_, set, v, s, j, _, σ, hc, e, h⟩

end Witness

end Refine.Pingo
