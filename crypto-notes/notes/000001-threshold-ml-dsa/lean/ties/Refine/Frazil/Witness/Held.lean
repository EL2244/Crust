import Refine.Frazil.Witness.Party
import Refine.Frazil.Witness.Step
/-! # A release that is held back -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil.Holder Refine.Frazil.Witness.Stepping Refine.Frazil.Proof Classical
open frazil.stock (Held)
open Common (Bytes)
set_option maxRecDepth 100000

theorem heldBack_holds : HeldBack := by
  intro aes s row h3 me
  set p := s.share.group.profile with hp
  have hz := Lists.row_sizes row
  have f0 := fitHeld p row
  let h : Held := { heldZ p row with kits := filled 1 (some (kitZ p row, .Masked)) (by omega) }
  let z : Ident := (List.replicate 64 0, 0)
  let x : Chosen := ⟨0, ⟨0, [], 0⟩, 0⟩
  let o : Opened := ⟨z, [(z, z)], 2 ^ p.t.val - 1, List.replicate 64 0, List.replicate 64 0, List.replicate 64 0, 1, [], List.replicate (2 + 3 * p.t.val) 0,
    List.replicate 64 0, [x.taken], [0], [], true, 0, false, []⟩
  have held : Store.held [h] (List.replicate 64 0) = some h := by
    have : (List.replicate 64 0 : Bytes) <+: bytes h.digest.val := by rw [show h.digest = zb from rfl, zb_eq]
    simp only [Store.held, Store.batch, List.findIdx?_cons, this, decide_true, if_true, Option.bind_some, List.getElem?_cons_zero]
  have fh : FitHeld p h := by
    refine ⟨f0.turn, f0.attempts, ⟨by simp [h, filled_val, h3], fun k hk => ?_⟩, f0.coins, f0.steps, f0.signers⟩
    have : k = (kitZ p row, .Masked) := by simpa [h, filled_val] using hk
    subst this
    exact f0.kits.2 (kitZ p row, .Listed) (by simp [heldZ, filled_val, h3])
  have fc : MoulinTables.Fit (0 : Fin 256 → ℤ) := by
    refine ⟨?_, by simp, by simp⟩
    have e : Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0) = 0 := by
      funext i; simp [Common.Negacyclic.mul]
    unfold MoulinTables.Admitted
    rw [e]
    simp [MoulinCores.sideSquares]
  refine ⟨⟨[h], [o]⟩, List.replicate 10 0 ++ 0 :: List.replicate 7 0, ⟨⟨by simp, by simpa using fh⟩, ⟨by simp, ?_⟩, ?_, ?_, fun _ => ?_⟩, by simp [Unsent, o], ⟨o, rfl, rfl, rfl⟩, ?_⟩
  · simp only [List.forall_mem_singleton]
    refine ⟨by rw [me]; exact signs_first row, by simp [o], ⟨by simp [o], by simp [o], ?_⟩, ⟨by simp [o], by simp [o]; omega⟩, by simp [o, h3], by simp [o],
      by simp [o]⟩
    simp only [o, List.forall_mem_singleton]
    exact ⟨x, rfl, fc⟩
  · simp only [o, List.forall_mem_singleton, z, List.length_replicate, and_self]
  · refine ⟨by simp [o], ?_⟩
    simp only [o, List.forall_mem_singleton, Store.attemptMark, Store.attempt, z, held, Option.bind_some]
    simp [h, heldZ, filled_val, readyZ]
  · refine ⟨by simp [o], ?_⟩
    simp only [o, List.forall_mem_singleton, List.zipIdx_singleton, Store.kitMark, Store.kit, z, held, Option.bind_some]
    simp [h, filled_val]
  · let T : Bytes := List.replicate 10 0 ++ 0 :: List.replicate 7 0
    have st : Memory.settle p 1024 ⟨[h], [o]⟩ (1 :: T) = (.ok (1 :: T), ⟨[h], [o]⟩) := settle_last (.inl (by simp [byteAt]))
    have pre : (List.replicate 8 0 : Bytes) <+: List.replicate 64 0 := by decide
    have fd : Memory.find ⟨[h], [o]⟩ (shortName T) = some 0 := by
      rw [Memory.find, show shortName T = (List.replicate 8 0, 0) by decide, List.findIdx?_cons, if_pos (by simp [o, z, pre])]
    show Memory.sign _ aes s none (1 :: T) = _
    simp only [Memory.sign, ← hp, st, if_true, Memory.advance, fd, Option.bind_some, List.getElem?_cons_zero, Option.map_some, show byteAt T 10 = 0 by decide]
    rw [if_neg (by decide), if_neg (by decide), if_pos ⟨⟨rfl, by simp [Opened.due, h3, o]⟩, by simp [o], by simp [o], by
      have : Large.unpackP 1 (T.drop 11) = some [0] := by decide
      simp [o, this]⟩]

end Refine.Frazil.Witness
