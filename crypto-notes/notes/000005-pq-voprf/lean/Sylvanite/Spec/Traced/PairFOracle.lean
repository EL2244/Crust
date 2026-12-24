import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.Spec.Traced.PairOracle
/-! The oracle pair for simulators. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Leak

theorem pubs_ops (n : ℕ) : pubs (Prim.ops n) = [] := by simp [pubs, Prim.ops]
theorem pubs_asks (a b : ℕ) : pubs (asks a b) = [] := by simp [pubs, asks, Prim.ops]
theorem pubs_asks4 (a b : ℕ) : pubs ((List.range 4).flatMap fun _ => asks a b) = [] := by
  simp [pubs, asks, Prim.ops, List.range_succ]

noncomputable def PairF.oracles (O O' : List Byte → Block) : PairF where
  toPair := .oracles O O'
  q_new := rfl
  ok_new _ _ := ⟨_, rfl⟩
  q_absorb _ _ := pubs_ops _
  ok_absorb _ _ _ _ _ _ _ _ := ⟨_, rfl⟩
  q_absorb_word _ _ := pubs_ops _
  ok_absorb_word _ _ _ _ _ _ _ := ⟨_, rfl⟩
  q_finish _ := pubs_asks ..
  ok_finish _ _ _ _ _ := ⟨_, rfl⟩
  q_block _ := pubs_asks ..
  ok_block _ _ _ _ _ := ⟨_, rfl⟩
  q_squeeze _ _ := pubs_ops _
  ok_squeeze (h h' : List Byte) x x' (r : h.length = h'.length) e a ha := by
    have ha : (Hasher.oracle O).squeeze h x = .ok a := ha
    show ∃ b, (Hasher.oracle O').squeeze h' x' = .ok b
    dsimp only [Hasher.squeeze] at ha ⊢
    split at ha
    · exact ⟨_, dif_pos (by rename_i h1; exact r ▸ (e.length_eq ▸ h1 : x'.val.length ≤ h.length))⟩
    · exact absurd ha fail_not_ok
  q_hash_block _ _ _ := pubs_asks ..
  ok_hash_block _ _ _ _ _ _ _ _ _ _ := ⟨_, rfl⟩
  q_hash4 _ _ := pubs_asks4 ..
  ok_hash4 _ _ _ _ _ _ _ := ⟨_, rfl⟩
  q_block4 _ _ _ _ := pubs_asks4 ..
  ok_block4 _ _ _ _ _ _ _ _ _ _ := ⟨_, rfl⟩

end Sylvanite.Leak
