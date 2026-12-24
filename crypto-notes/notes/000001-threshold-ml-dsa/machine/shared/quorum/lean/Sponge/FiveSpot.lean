import Sponge.FiveBytes
import Sponge.Stmt
import Sponge.LangMath
import Sponge.OKemFips203
import Kem.Arrays
import Oracle.Under
/-! The five functions: on short inputs they are the three, and at the points of ML-KEM they are the sponge of its rate and suffix. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist
open Keccak (byte State close pad)
open Kem.Ora (spot)

variable {r d : Nat} {M : Bytes}
theorem spot_long (t : Nat) (M : Bytes) : rate .shake128 (List.replicate 168 0 ++ t :: M) = (if t = 0 then 136 else 72) ∧
    padded .shake128 (List.replicate 168 0 ++ t :: M) = pad (if t = 0 then 136 else 72) 6 M := by
  have c : Dom.shake128 = .shake128 ∧ 168 ≤ (List.replicate 168 0 ++ t :: M).length :=
    ⟨rfl, by rw [List.length_append, List.length_replicate]; omega⟩
  have g : (List.replicate 168 0 ++ t :: M).getD 168 0 = t := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_replicate]), List.length_replicate]; rfl
  have e : (List.replicate 168 0 ++ t :: M).drop 169 = M := by
    rw [show 169 = 168 + 1 from rfl, ← List.drop_drop, List.drop_left' List.length_replicate]; rfl
  have a : rate .shake128 (List.replicate 168 0 ++ t :: M) = if t = 0 then 136 else 72 := by rw [rate, if_pos c, g]
  exact ⟨a, by rw [padded, if_pos c, a, e]⟩
theorem spot_form (h : r = 168 ∧ d = 31 ∧ M.length < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6) :
    rate (spot r d M).1 (spot r d M).2 = r ∧ padded (spot r d M).1 (spot r d M).2 = pad r d M := by
  rcases h with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have c : ¬(Dom.shake128 = .shake128 ∧ 168 ≤ M.length) := fun k => by omega
    exact ⟨(if_neg c : rate .shake128 M = _), (if_neg c : padded .shake128 M = _)⟩
  · have c : ¬(Dom.shake256 = .shake128 ∧ 168 ≤ M.length) := fun k => nomatch k.1
    exact ⟨(if_neg c : rate .shake256 M = _), (if_neg c : padded .shake256 M = _)⟩
  · exact spot_long 0 M
  · exact spot_long 1 M
theorem stream_of {O : Lang.Oracle} {e : Dom} {x : Bytes} {g : Nat → Nat} (h : ∀ j (i : Fin 64), (O (e, x, j) i).val = g (64 * j + i)) (n : Nat) :
    Lang.stream O e x n = (List.range n).map g := by
  have : ∀ j, Chunk.bytes (O (e, x, j)) = (List.finRange 64).map fun i => g (64 * j + i.val) := fun j =>
    List.map_congr_left fun i _ => h j i
  unfold Lang.stream
  simp only [this, Keccak.chunks_eq, ← List.map_take, List.take_range]
  congr 2; omega
theorem sponge_at (π : St → St) {e : Dom} {x P : Bytes} (h : rate e x = r ∧ padded e x = P) (j : Nat) (i : Fin 64) : sponge π (e, x, j) i =
    Nat.repeat π ((64 * j + i) / r) (absorb π r (P.length / r) (fun _ => 0) P) (.ofNat 200 ((64 * j + i) % r)) := by
  rw [← h.1, ← h.2, sponge_eq]
/-- At the points of ML-KEM: the sponge byte by byte, over a function F on lanes that computes π. -/
theorem stream_spot {π : St → St} {F : State → State} (hF : ∀ x, F (lanesOf x) = lanesOf (π x))
    (h : r = 168 ∧ d = 31 ∧ M.length < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6) (n : Nat) :
    Lang.stream (sponge π) (spot r d M).1 (spot r d M).2 n =
      (List.range n).map (outF F r (close r d (feedF F r (Array.replicate 25 0, 0) M))) :=
  stream_of (fun j i => by
    rw [sponge_at π (spot_form h)]
    exact sponge_pad hF (by omega) (by omega) (by rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide) M _) n
/-- Over Keccak-f, the hash functions of ML-KEM. -/
theorem sha_keccak (h : r = 168 ∧ d = 31 ∧ M.length < 168 ∨ r = 136 ∧ d = 31 ∨ r = 136 ∧ d = 6 ∨ r = 72 ∧ d = 6) (n : Nat) :
    Kem.Ora.sha (sponge keccakF) r d n M = Kem.sha r d n M :=
  stream_of (fun j i => by
    have h0 : 0 < r := by omega
    have h1 : r ≤ 200 := by omega
    have := Nat.mod_lt (64 * j + i) h0
    rw [sponge_at keccakF (spot_form h), Keccak.sponge, ← lanesOf_zero, ← lanesOf_absorb h1, ← lanesOf_repeat, ← byte_lanesOf]
    exact congrArg _ (Nat.mod_eq_of_lt (by omega))) n
end Threshold.Sponge.Five
