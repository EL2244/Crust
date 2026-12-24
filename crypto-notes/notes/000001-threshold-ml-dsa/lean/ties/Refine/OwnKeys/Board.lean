import Refine.OwnKeys.Proof.BoardTable
import Refine.OwnKeys.Crate
/-! # The board of the crate own-key-timelock: top theorems -/
namespace Refine.OwnKeys.Board
open Aeneas Aeneas.Std Result Rust OwnKeysHash
theorem names : Named := named
theorem own : Own := fun K k valid hk => by
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := digests_refine
  exact ⟨⟨valid, fun e u => first _ (stream "context" [e, le 8 u.val]), fun s => first _ (stream "table" [s]),
    fun s => first _ (stream "batch" [s]), fun r cx j => first _ (stream "release" [bytes r.val, bytes cx.val, le 8 j]),
    fun cx j r => first _ (stream "announce" [bytes cx.val, le 8 j, bytes r.val]),
    fun cx y j r => (k.keygen (first _ (stream "seed" [bytes cx.val, bytes y.val, le 8 j, bytes r.val]))).1⟩,
    ⟨hk.valid, fun s u hs => ok_first rfl (g1 s u hs), fun s hs => ok_first rfl (g5 s hs), fun s hs => ok_first rfl (g6 s hs),
      fun r cx j => ok_first rfl (g2 r cx j), fun cx j r => ok_first rfl (g3 cx j r),
      fun cx y j r => ⟨_, ok_first rfl (g4 cx y j r), hk.key _⟩⟩, rfl, fun s => by simp [first, Refine.Mldsa.read]⟩
variable {N : ℕ} (F : Funs) [own_key_timelock.Ext] (k : MlKem) (H : Oracles N)
theorem counts : Opens F ∧ Takes F ∧ Earliest F ∧ Along F ∧ Salts F := ⟨opens F, takes F, earliest F, along F, salts F⟩
theorem posts : Offers F := offers F
theorem tables_tied : Lists F ∧ Tied F (N := N) := ⟨lists F, tied F⟩
omit F k H in
theorem reads : Reads := board_reads
theorem fields_ride : Votes F k H ∧ Calls ∧ Honest F k H ∧ Shown F (N := N) := ⟨votes F k H, calls, honest F k H, shown F⟩
omit [own_key_timelock.Ext] in
theorem mixes : Mixes := mixes_spec
end Refine.OwnKeys.Board
