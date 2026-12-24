import Refine.GlazeJoined.Proof.Commit.Parts
import Refine.GlazeLasting.Proof.Argue.Plain.Commit.Write
import Refine.GlazeLasting.Proof.Argue.Plain.Commit.Sent
/-! # The text of the prover in two parts -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Plain
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Sized taggedF taggedN Rows.push)
open Fips204 (integerToBits bytesToBits)
attribute [local irreducible] Glaze.Runs

/-- The part of finish after front. -/
def backOf (H : Glaze.Hash) (S : Sizes) (ctx : Bytes) (c : Held) (l : String) (T : Bytes) (b : List Bool) : Option (Option (List Bool)) :=
  match least H l T "glaze-joined/positions" 14 with
  | none => some none
  | some n => (positions S (counted H l T "glaze-joined/positions" n)).map fun P => some (b ++ integerToBits n 32 ++ back H S ctx c P)
theorem finish_eq (H) (S : Sizes) (ctx pairs c off laws l T) : finish H S ctx pairs c off laws l T = front H S pairs c off laws l T >>= fun o => match o with
    | none => some none
    | some x => backOf H S ctx c l x.2 x.1 := by
  unfold finish
  refine bind_congr fun o => ?_
  rcases o with _ | ⟨b, T⟩ <;> rfl
theorem front_size {H S pairs c off laws l T x} (f : Fine S) (h : front H S pairs c off laws l T = some (some x)) :
    x.1.length ≤ 32 + 44 * (S.mixes * S.degree + S.points * (S.columns - S.mixes + S.layers * S.positions)) := by
  unfold front at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨e, he, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have l := (points_good he).1
  have s : S.sent.length = S.columns - S.mixes := by rcases f with rfl <;> decide +kernel
  have a := flat_size (List.range S.mixes) (mixAt S pairs c off laws) S.degree fun _ _ => by simp [mixAt, coeffs]
  have b := flat_size e (fun y => S.sent.map (sumAt S c y)) (S.columns - S.mixes) fun _ _ => by simp [s]
  have d := flat_size e (maskedAt S c) (S.layers * S.positions) fun _ _ => by rw [maskedAt, flat_list]; simp
  rw [List.length_range, List.flatMap_def] at a
  simp only [List.length_append, bitsF_length, bits_length, mul_add, ← l]
  omega
theorem back_length {H S ctx c P} (f : Fine S) (g : P.length = S.positions ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 14) :
    (back H S ctx c P).length ≤ 44 * (S.positions * S.layers * 25) + 8 * (S.mostNodes * S.hash) := by
  have a := flat_size P (openedAt S c) (S.layers * 25) fun _ _ => by rw [openedAt, flat_list]; simp
  have size (leaf : ℕ → Bytes) (hl : ∀ i, (leaf i).length ≤ S.hash) (k i : ℕ) : (grown H S leaf k i).length ≤ S.hash := by
    cases k with
    | zero => exact hl i
    | succ k => exact (short_size ..).le
  have d := flat_size (wanted 14 P) (sentNode H S ctx c) S.hash fun x _ => by
    rw [sentNode_eq]
    dsimp only
    split
    · exact size _ (fun i => (short_size ..).le) _ _
    · refine size _ (fun i => ?_) _ _
      by_cases q : i < 512
      · rw [cut_get _ _ _ _ q]; simp
      · rw [getElem!_neg _ _ (by simpa [cut] using q)]; exact Nat.zero_le _
  have := Nat.mul_le_mul_right S.hash (wanted_le S f P g)
  have e (y : Bytes) : (bytesToBits y).length = 8 * y.length := by simp [bytesToBits, integerToBits, List.length_flatMap, mul_comm]
  rw [g.1, ← mul_assoc] at a
  simp only [back, List.length_append, bitsF_length, e]
  omega
theorem back_size {H S ctx c l T b u} (f : Fine S) (h : backOf H S ctx c l T b = some (some u)) :
    u.length ≤ b.length + 32 + 44 * (S.positions * S.layers * 25) + 8 * (S.mostNodes * S.hash) := by
  unfold backOf at h
  split at h
  · cases h
  obtain ⟨P, hP, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have := back_length (H := H) (ctx := ctx) (c := c) f (positions_good hP)
  simp only [List.length_append, bits_length]
  omega

end Refine.GlazeLasting.Argue.Plain
