import MoulinHelped.Sealed.OnBytes.Keys.Witness.FullStatement
/-! # The premises at full size, and pair keys that agree: proofs -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinHelped.Sessions (types)
variable {G : Setup}
set_option exponentiation.threshold 2100
namespace Sizes
/-- 128 members, T = 64, f = 63, 63 corrupt, 2^23 keys, 2^54 steps. -/
def full : Setup := ⟨128, 2 ^ 61 + 2 ^ 14, 2 ^ 23, 2 ^ 64, 0, 2 ^ 64, univ.filter (·.val < 63), fun _ => 0, fun j => j.val + 1, fun _ => 64, fun _ => .c32, fun _ => 63⟩
theorem full_all : full.members 0 = univ := by ext j; simp [Setup.members, full]
theorem full_ok : full.Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left .., j.2⟩, fun ρ => ⟨fun a _ b _ h => Nat.succ_lt_succ h, (card_le_card inter_subset_right).trans (show #full.corrupt ≤ 63 by decide +kernel), ?_⟩⟩
  by_cases h : ρ = 0
  · exact .inr ⟨⟨(by decide : 1 ≤ 63), (by decide : 63 < 64)⟩, by rw [h, full_all, card_univ, Fintype.card_fin]; exact (by decide : max 64 127 ≤ 128), rfl⟩
  · exact .inl (eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm)
theorem full_fits : Fits full (2 * (2 ^ 128 + 2 ^ 32 + 2 ^ 128) + 4 * 2 ^ 54) (2 ^ 54 + full.n) :=
  ⟨⟨full_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [moves, full]⟩, by norm_num [own, full]⟩
/-- The classical terms beside ML-DSA and the two advantages, at 2^128 calls and S = M = 2^54. -/
theorem full_terms (fail spread : ℝ) (a : fail ≤ 1 / 2 ^ 174) (b : spread ≤ 1 / 2 ^ 255) : let n := 2 ^ 128; let M := 2 ^ 54; let m := M + full.n; let c := n + 4 * M + own full m
    m / 2 ^ 183 + collision c (moves m) + RealKem.addedTerm' (.counted (n + 4 * M)) full (own full m) m + ((2 ^ 8 * M : ℕ) * full.n * (2 * fail + 3 * secrets full m * spread) : ℝ) + 1 / 2 ^ 1900 ≤ 1 / 2 ^ 103 := by
  intro n M m c
  have e : ((2 ^ 8 * M : ℕ) * full.n * (2 * fail + 3 * secrets full m * spread) : ℝ) ≤ (2 ^ 8 * M : ℕ) * full.n * (2 * (1 / 2 ^ 174) + 3 * secrets full m * (1 / 2 ^ 255)) := by gcongr
  refine (add_le_add_left (add_le_add_right e _) _).trans ?_
  simp only [n, M, m, c, collision, RealKem.addedTerm', addedTerm, Gains.counted, own, secrets, moves, full]; norm_num
theorem full_runs : checkError full ≤ 1 / 2 ^ 107 := by simp only [checkError, full]; norm_num
/-- Two honest ends form one pair key, at each table, if each decapsulates what the other made. -/
theorem pair_agrees (K : MoulinHelped.Kem) (i j : Party G) (ne : i ≠ j) (s s') (h : Handle G) (b b' : RealKem.Purse G) (o : (z : Oracle G) → Oracle.Ans G z)
    (u : b.made.lookup (j, h.from i j) = some (RealKem.decaps K b'.seed (h.from i j))) (v : b'.made.lookup (i, h.from j i) = some (RealKem.decaps K b.seed (h.from j i))) :
    Prod.fst <$> fixed o ((keyOf i s j (some h)).serve (RealKem.Purse.use K i) b) = Prod.fst <$> fixed o ((keyOf j s' i (some h)).serve (RealKem.Purse.use K j) b') := by
  have e (x : Short) (y : Short) : (fun k => (o (.inr (.half x i j h)) : Dig) k ^^^ (o (.inr (.half y j i h)) : Dig) k) = fun k => (o (.inr (.half y j i h)) : Dig) k ^^^ (o (.inr (.half x i j h)) : Dig) k :=
    funext fun k => Fin.ext (by rw [Fin.xor_val, Fin.xor_val, Nat.xor_comm])
  show Prod.fst <$> PMF.pure ((fun k => (o (.inr (.half (if j = i then _ else (b.made.lookup (j, h.from i j)).getD 0) i j h)) : Dig) k ^^^ (o (.inr (.half (if i = i then RealKem.decaps K b.seed (h.from j i) else _) j i h)) : Dig) k), b) =
    Prod.fst <$> PMF.pure ((fun k => (o (.inr (.half (if i = j then _ else (b'.made.lookup (i, h.from j i)).getD 0) j i h)) : Dig) k ^^^ (o (.inr (.half (if j = j then RealKem.decaps K b'.seed (h.from i j) else _) i j h)) : Dig) k), b')
  rw [if_neg ne.symm, if_neg ne, if_pos rfl, if_pos rfl, u, v]
  simp only [Option.getD_some, PMF.monad_map_eq_map, PMF.pure_map]
  rw [e]

end Sizes
end MoulinHelped.Sealed.OnBytes.Keys.Making
