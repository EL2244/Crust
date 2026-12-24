import Aggregate.Circuit.Proof.Gates.MldsaSound
import Aggregate.Circuit.Proof.Gates.WF
import Aggregate.Circuit.Proof.Shake.Pad
/-! # SHAKE256 in the hash part of the slot circuit

This module proves that a run of satisfied calls of the Keccak permutation, fed with the padded lanes of a byte
string, computes SHAKE256 of that string, for outputs of at most 136 bytes. It defines `wbytes`, the byte string of
chosen words read as lanes.
`SlotMeans` in `SlotMeaning.lean` states what the slot circuit forces,
and `SlotSound` claims it for each message of at most 207 bytes.
The results here serve
the hashes of the slot circuit in section 2 of specs/aggregate-inner-proof.md. -/

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ

theorem stLanes_state (tl : ℕ) (z : ℕ → W) (t l : ℕ) (hl : l < 25) :
    Shake.stLanes (state tl z t) l = z (l * 2 ^ tl + t) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [Shake.stLanes_getLsbD _ _ _ hl hi]
  simp only [state]
  rw [Nat.mod_add_div]

theorem sponge_shake (tl u0 : ℕ) (lanes0 : List WordExpr) (bs : List Octet) (z : ℕ → W)
    (hl : lanes0.length = (bs.length + 7) / 8)
    (hev : ∀ k < lanes0.length, ∀ i < 64, 8 * k + i / 8 < bs.length →
      ((lanes0.getD k (kc 0)).eval z).getLsbD i = (Shake.laneOf bs k).getLsbD i)
    (hok : ∀ u ∈ spongeUnits tl u0 (padL lanes0 bs.length), u.Ok tl z) {ℓ : ℕ} (hℓ : ℓ ≤ 136) :
    Shake.shake256 (bytesToBits bs) ℓ =
      (lanesBytes (fun l => z (l * 2 ^ tl + (24 * (u0 + Shake.nBlocks bs) - 1))) 17).take ℓ := by
  obtain ⟨hlen, hget⟩ := Shake.padL_eval bs lanes0 z hl hev
  have hnb : 0 < Shake.nBlocks bs := by unfold Shake.nBlocks; omega
  have hsp := sponge_prefix tl u0 _ z hok (Shake.nBlocks bs - 1) (by rw [hlen]; omega)
  have hblocks : blocksOf z (padL lanes0 bs.length) (Shake.nBlocks bs - 1 + 1) = Shake.padLanes bs := by
    rw [Nat.sub_add_cancel hnb]
    unfold blocksOf Shake.padLanes
    refine List.map_congr_left fun b hb => ?_
    funext l
    rw [List.mem_range] at hb
    exact hget _ (by omega)
  rw [hblocks] at hsp
  rw [Shake.shake256_lanes bs hℓ, ← hsp]
  congr 1
  refine Shake.lanesBytes_congr fun l hl17 => ?_
  rw [stLanes_state _ _ _ _ (by omega)]
  congr 2

/-- The byte string of the `n` words `z (f 0)` to `z (f (n - 1))`, read as lanes in order, 8 bytes per word. It has length
8 n. -/
def wbytes (z : ℕ → W) (f : ℕ → ℕ) (n : ℕ) : List Octet := lanesBytes (fun l => z (f l)) n

theorem lanes_of_words (z : ℕ → W) (f : ℕ → ℕ) (n : ℕ) (k : ℕ) (hk : k < n) :
    ((((List.range n).map fun l => wd (f l)).getD k (kc 0)).eval z) = Shake.laneOf (wbytes z f n) k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some,
    Option.getD_some, eval_wd, wbytes, Shake.laneOf_lanesBytes _ hk]

theorem wbytes_length (z : ℕ → W) (f : ℕ → ℕ) (n : ℕ) : (wbytes z f n).length = 8 * n := by
  rw [wbytes, lanesBytes_length]; ring

theorem length_sponge (tl u0 : ℕ) (lanes : List WordExpr) (len : ℕ) (h : lanes.length ≤ (len / 136 + 1) * 17) :
    (spongeUnits tl u0 (padL lanes len)).length = len / 136 + 1 := by
  rw [spongeUnits_length, padL_length _ _ h]; omega

theorem getD_words (z : ℕ → W) (f : ℕ → ℕ) (n : ℕ) (rest : List WordExpr) (k : ℕ) (hk : k < n) :
    ((((List.range n).map fun l => wd (f l)) ++ rest).getD k (kc 0)).eval z = Shake.laneOf (wbytes z f n) k := by
  rw [List.getD_append _ _ _ _ (by simpa using hk)]
  exact lanes_of_words z f n k hk

theorem getD_rest (z : ℕ → W) (f : ℕ → ℕ) (n : ℕ) (rest : List WordExpr) (k : ℕ) (hk : n ≤ k) :
    (((List.range n).map fun l => wd (f l)) ++ rest).getD k (kc 0) = rest.getD (k - n) (kc 0) := by
  rw [List.getD_append_right _ _ _ _ (by simpa using hk)]
  simp

end Aggregate.Circuit.Rounds.Circ
