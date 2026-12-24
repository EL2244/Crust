import Refine.Nunatak.Statement.Joined
import Refine.Nunatak.Statement.KeygenBodies
import Refine.Nunatak.Proof.Joins.Real
import Refine.Nunatak.Proof.Keygen.Bytes
import Nunatak.Whole.Bytes.Kmac.Statement
/-! # The crate's records of key generation are the design's -/
noncomputable section
namespace Refine.Nunatak.Joined
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine (PairKey)
open _root_.Nunatak.Engine.Keygen (Str32 Str64 KRec)
open _root_.Nunatak.Engine.Labels (kmac bytesOf)
open Refine.Nunatak.Keygen (field str32 str64 read32 label record oneUse fqReading digitRule fqOf)
open Refine.Nunatak.Keygen.Game (padLength)
open Refine.Nunatak.Engine.Exchange (padLen)
open Fips204.Keccak (leftEncode)

theorem frame_eq (k : Str32) (s : Str64) (t : Bytes) (n : ℕ) : (fun i => kmac k (bytesOf (n := 64) s ++ leftEncode t.length ++ t ++
    (List.range 4).map (fun i => Fin.ofNat 256 (n / 256 ^ i)), i)) = prf (str32 k) (str64 s) t n := by
  have : (List.range 4).map (fun i => Fin.ofNat 256 (n / 256 ^ i)) = le 4 n := by
    simp only [le_snoc, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil]; rfl
  funext i
  unfold kmac prf
  rw [this]; rfl
theorem bits_read32 (f : Flow) : read32 (Mldsa.read f 0 32) = Nunatak.Engine.Labels.bitsAt f 0 256 := funext fun j => by
  have := j.isLt
  simp only [read32, Keygen.bitsOf, Nunatak.Engine.Labels.bitsAt, Adder.bit, Mldsa.read, List.getD_eq_getElem?_getD]
  rw [List.getElem?_ofFn, dif_pos (by omega)]; rfl
theorem drawn_eq (f : Flow) (j : ℕ) : Check.drawn fqReading f 0 j = fqOf fun t => (Rule.modq.kept f 0 (11 * j + t.val) : Fq) := by
  have p : ∀ j, Check.place fqReading f 0 j = Rule.modq.place f 0 (11 * j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact (congrArg (Rule.modq.place f · 11) ih).trans (Rule.place_add ..)
  unfold Check.drawn
  rw [p]
  show fqOf (fun t => (Rule.modq.kept f (Rule.modq.place f 0 (11 * j)) t.val : Fq)) = _
  simp only [Rule.kept_add]
attribute [local irreducible] prf in
theorem record_eq {B : Keygen.Hashes} (h : ∀ k s : Bytes, k.length = 32 → s.length = 64 → B.str k s = prf k s)
    (ι : (Fin 11 → Fq) ≃ field.E) (hι : ∀ v, ι v = fqOf v) (k : Str32) (s : Str64) :
    Nunatak.Whole.Kmac.design ι kmac k s = record B k s := by
  have e : (fun (l : Nunatak.Whole.Kmac.Label) n i => kmac k (Nunatak.Whole.Kmac.input s l n, i)) =
      fun l n => prf (str32 k) (str64 s) (ascii l.text) n := funext fun l => funext fun n => frame_eq k s _ n
  unfold Nunatak.Whole.Kmac.design
  rw [e]
  simp only [record, oneUse, h _ _ (Keygen.str32_length k) (Keygen.str64_length s), bits_read32, drawn_eq,
    Nunatak.Whole.Kmac.recordOf, hι, Engine.residue_eq]
  congr 1
  · exact funext fun c => congrArg Nat.cast (Engine.kept_eq digitRule _ 0 c)
  · refine funext fun j => ?_
    simp only [fix, Mldsa.read, List.getD_eq_getElem?_getD]
    rw [List.getElem?_ofFn, dif_pos j.isLt]
    exact congrArg _ (Nat.zero_add _).symm
attribute [local irreducible] prf in
theorem expands_design {B : Keygen.Hashes} (h : ∀ k s : Bytes, k.length = 32 → s.length = 64 → B.str k s = prf k s)
    (x : ∀ x : Bytes, x.length = 96 → (B.sha x).length = 64) (ι : (Fin 11 → Fq) ≃ field.E) (hι : ∀ v, ι v = fqOf v) :
    Keygen.Game.Expands B (Nunatak.Whole.Bytes.joint padLen kmac (Nunatak.Whole.Bytes.Kmac.design padLength ι kmac)) := by
  refine ⟨fun k s => ⟨record_eq h ι hι k s, fun r i => ?_⟩, x⟩
  have e (b) : (fun n => kmac k (Nunatak.Whole.Bytes.Kmac.input s b (r, i), n)) =
      prf (str32 k) (str64 s) (ascii (Nunatak.Whole.Bytes.Kmac.text b)) (3 * r + i) := frame_eq k s _ _
  rw [oneUse, h _ _ (Keygen.str32_length k) (Keygen.str64_length s), bits_read32]
  exact ⟨congrArg (Nunatak.Engine.Labels.bitsAt · 0 256) (e false), fun n => congrFun (e true) n⟩

end Refine.Nunatak.Joined
