import Aggregate.Circuit.Proof.Gates.MldsaSound
import Aggregate.Circuit.Proof.Shake.Pad
import Aggregate.Circuit.Statement.Slot

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

def laneT (z : ℕ → W) (g : ℕ) : W := gW1 (z (jw g)) (z (mw g)) (z (cw g))
def w1B (z : ℕ → W) : List Octet := lanesBytes (laneT z) 96

def GlueT (z : ℕ → W) : Prop :=
  (∀ g < 96, Row1 (z (jw g)) (z (mw g)) (z (cw g))) ∧
  (∀ p < 48, Row2 (z (jw (2 * p))) (z (mw (2 * p))) (z (cw (2 * p)))
                  (z (jw (2 * p + 1))) (z (mw (2 * p + 1))) (z (cw (2 * p + 1))))

def hintCount (z : ℕ → W) : ℕ := ∑ g ∈ Finset.range 96, ∑ e ∈ Finset.range 16, ((z (mw g)).getLsbD (4 * e + 2)).toNat

theorem lanesBytes_add (f : ℕ → W) (a b : ℕ) :
    lanesBytes f (a + b) = lanesBytes f a ++ lanesBytes (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [lanesBytes]
  | succ b ih =>
    have h1 : lanesBytes f (a + (b + 1)) = lanesBytes f (a + b) ++ wordBytes (f (a + b)) := by
      simp [lanesBytes, ← Nat.add_assoc, List.range_succ]
    have h2 : lanesBytes (fun i => f (a + i)) (b + 1) =
        lanesBytes (fun i => f (a + i)) b ++ wordBytes (f (a + b)) := by
      simp [lanesBytes, List.range_succ]
    rw [h1, h2, ih, List.append_assoc]

theorem shake256_264 (m : List Octet) :
    Shake.shake256 (bytesToBits m) 264 =
      lanesBytes (Shake.stLanes (Shake.absorbLanes (Shake.padLanes m))) 17 ++
        lanesBytes (Shake.stLanes (Zerocheck.keccakF (Shake.absorbLanes (Shake.padLanes m)))) 16 := by
  rw [Shake.shake256_bytes, Shake.shakeLanes, show 264 / 136 + 1 = 2 from rfl, Shake.outBlocks,
    Shake.outBlocks, Shake.outBlocks, List.append_nil, List.take_append,
    List.take_of_length_le (by rw [lanesBytes_length]; norm_num), lanesBytes_length,
    show 264 - 17 * 8 = 8 * 16 by norm_num, Shake.lanesBytes_take _ (by norm_num)]

theorem sponge_state (tl u0 : ℕ) (lanes0 : List WordExpr) (bs : List Octet) (z : ℕ → W)
    (hl : lanes0.length = (bs.length + 7) / 8)
    (hev : ∀ k < lanes0.length, ∀ i < 64, 8 * k + i / 8 < bs.length →
      ((lanes0.getD k (kc 0)).eval z).getLsbD i = (Shake.laneOf bs k).getLsbD i)
    (hok : ∀ u ∈ spongeUnits tl u0 (padL lanes0 bs.length), u.Ok tl z) :
    state tl z (24 * (u0 + Shake.nBlocks bs) - 1) = Shake.absorbLanes (Shake.padLanes bs) := by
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
  rw [← hsp]
  congr 1

end Aggregate.Circuit.Rounds.Circ.Slot
