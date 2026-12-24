import MoulinMajority.Witness.PackedOnBytes.PassKeyFit
import MoulinMajority.Witness.PackedOnBytes.PassPlan
import MoulinMajority.Witness.PackedOnBytes.ReachZBytesAll
import MoulinMajority.Witness.PackedOnBytes.ReachZScriptAll
import MoulinMajority.Witness.PackedOnBytes.ReachZWalkAll
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5.PassKey
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Approvals (hashOf)
open MoulinMajority.ByteMove.PkWit.R5.OnBytes
open MoulinMajority.ByteMove.PkWit.Pass

theorem short_rid {y : Bytes} (hy : y.length = 64) {ν : Sit → Bytes} (hν : ∀ i, (ν i).length = 64) :
    (encode (label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν))).length < 2 ^ 2037 := by
  have each : ∀ p ∈ label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν), p.length ≤ 64 := by
    intro p hp
    simp only [keyTask, List.cons_append, List.mem_cons, List.mem_map, List.nil_append] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨i, -, rfl⟩
    all_goals first | (rw [hy]) | (rw [hν]) | decide
  have big : 2 ^ 64 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  refine (Byte.encode_length_le _ fun p u => lt_of_le_of_lt (each p u) (lt_trans (show 64 < 2 ^ 64 by norm_num) big)).trans_lt ?_
  have bound : ((label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν)).map fun p => 256 + p.length).sum ≤
      (label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν)).length * 320 := by
    refine (List.sum_le_card_nsmul _ 320 fun x hx => ?_).trans (by simp)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have := each p hp; omega
  refine lt_of_le_of_lt bound (lt_trans ?_ big)
  simp [keyTask, five5]

theorem keyOn2 : KeyOn2 := by
  obtain ⟨g, T, B, rid, wd, key, v, u, mute⟩ := keyValues
  obtain ⟨κ, A, q, ⟨pl, -⟩, wide, home, -⟩ := id u
  refine ⟨g, T, rid, wd, key, home, pl, mute, wide, fun T₂ rid₂ tab h L mach => ?_⟩
  obtain ⟨-, hr, sd, -, ⟨pk, m, f, ky, c, rm⟩, mkS, -, nxS, -⟩ := mach
  obtain ⟨w, m, b⟩ := begun (L := L.toLow) walks sd ky ⟨_, [], f, .nil _⟩ c rm
  obtain ⟨κ, A, q, p, ν, ct, ok, nu, r⟩ := first_round u b
  have hy : (yOf h pk).length = 64 := List.length_ofFn
  have hrid : hashOf h "rid" (keyTask (yOf h pk) ++ (univ.sort (· ≤ ·)).map ν) = List.ofFn rid := by
    rw [hr _ (short_rid hy nu)]; simp [keyTask]
  have F := lap_fit2 ct (yOf h pk) (S := ⟨g, T, B, rid, wd, key, v, κ, A, q, p, ν⟩) ok mkS nxS hrid nu
  obtain ⟨w, m, got, set, len, ⟨⟨A', ⟨base, -, runat⟩, -⟩, -⟩, recs1, recs2⟩ := rounds2 ct sd F ⟨w, m, r⟩ 27 le_rfl
  have lv (j : Sit) : lvl 27 ∅ j = 27 := by simp [lvl]
  have hn : (dgOf tK ν B h (keyTask (yOf h pk)) 27).length = 64 := by simp only [dgOf, hashOf, List.length_ofFn]
  exact ⟨pk, w, m, ⟨got, ky, set, home, len, ⟨_, hn, recs1, fun j => recs2 j (lv j)⟩, ⟨base.2.2.1, base.2.2.2.1, base.1⟩,
    fun j => ⟨_, (runat j).2 (lv j)⟩⟩⟩
end MoulinMajority.ByteMove.PkWit.R5.PassKey
