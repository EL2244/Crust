import Refine.GlazeSamples.Proof.Vector
import Refine.GlazeLasting.Proof.Sponges
/-! # The readings on streams of leaves are met -/
noncomputable section
namespace Refine.GlazeSamples.Vector
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples
open Glaze (Words64)

theorem kept_zero (T : ℕ) : kept (fun _ => 0) T = List.replicate T 0 := by
  have c (t) : candidate (fun _ => 0) t = some 0 := by
    have z : number (Mldsa.read (fun _ => 0) (136 * (t / 6) + 22 * (t % 6)) 22) = 0 := by simp [Mldsa.read, number, List.ofFn_succ, Nat.ofDigits_cons]
    rw [candidate, z, if_pos (by norm_num [Q2, GlazeLasting.Q, Moulin.P])]
  induction T with
  | zero => rfl
  | succ T ih => rw [Drawn.kept_succ, ih, c, List.replicate_succ']; rfl
/-- The code makes four streams on some prefix and reads 24 words of each, and a stream of zeros, which is not TurboSHAKE256, has an entry. -/
theorem met (w : Words64) : (∃ p pre names nodes x f y, GlazeLasting.IsPrefix p pre ∧ hash.Four.new p names nodes = .ok x ∧ Reads x f 0 ∧ Reads y f 24) ∧
    entry (fun _ => 0) = some (List.replicate 256 0) := by
  have S := GlazeLasting.Sponges.claim w
  refine ⟨?_, by rw [Drawn.entry_kept _ (T := 256) (by rw [kept_zero, List.length_replicate]), kept_zero, List.take_of_length_le (by rw [List.length_replicate])]⟩
  obtain ⟨p, -, hp⟩ := spec_imp_exists (Drawn.prefix_spec ⟨Array.repeat 64#usize 1#u8, 3#usize, Array.repeat 64#usize 2#u8, .Block 5#usize⟩)
  obtain ⟨x, e, hx⟩ := spec_imp_exists (Four.new_spec (Array.repeat 4#usize 7#u64) (Array.repeat 4#usize (Array.repeat 4#usize 9#u64)) hp)
  obtain ⟨y, -, hy, -⟩ := spec_imp_exists (Four.words_spec (Array.repeat 96#usize 0#u64).to_slice hx)
  exact ⟨p, _, _, _, x, _, y.1, hp, e, hx, by simpa using hy⟩

end Refine.GlazeSamples.Vector
