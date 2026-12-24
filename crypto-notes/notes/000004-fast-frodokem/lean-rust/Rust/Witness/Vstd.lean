import Rust.Proof.Basic

/-! vstd's lemmas of `empty` and `push` hold of `Spec/Verus.lean`. -/

namespace FrodoRust.Witness

open FrodoAsm.Verus FrodoAsm.Verus.Kem

variable [Unspecified]

theorem seq_empty : lemma_seq_empty := rfl
theorem seq_push_len : lemma_seq_push_len := Seq.len_push
theorem seq_push_index_same : lemma_seq_push_index_same := fun s a _ h => Seq.index_push_same s a h
theorem seq_push_index_different : lemma_seq_push_index_different := fun s a i h => by
  by_cases h0 : 0 ≤ i
  · exact Seq.index_push_lt s a h0 h
  · simp [Seq.index, h0]

end FrodoRust.Witness
