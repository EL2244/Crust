import Quantum.Lift.Statement.Maps
import Quantum.Lift.Proof.Ranking
import Common.Tools.Encoding
attribute [local irreducible] Common.Ball
/-! # The written maps equal the chosen ones -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Common.Digits Finset Function

theorem half (S i : ℕ) : S / 256 ^ (i / 2) % 256 / 16 ^ (i % 2) % 16 = S / 16 ^ i % 16 := by
  have e : 16 ^ i = 256 ^ (i / 2) * 16 ^ (i % 2) := by
    rw [show (256 : ℕ) = 16 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, ← Nat.div_div_eq_div_mul]
  generalize S / 256 ^ (i / 2) = T
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> rw [h] <;> omega

theorem byte_bitPack {n : ℕ} (b : ℕ) (v : Fin n → ℕ) {j : ℕ} (hj : j < n * b / 8) :
    ((bitPack b v).getD j 0).val = (∑ i, v i * 2 ^ (b * i)) / 256 ^ j % 256 := by
  rw [List.getD_eq_getElem _ _ (by rw [bitPack_length]; exact hj)]
  simp only [bitPack, List.getElem_ofFn, Fin.val_ofNat]

theorem decode_encode (w : Vec 6 (ZMod 16)) : w1Decode (w1Encode w) = w := funext fun i => by
  have hi := i.2
  have lt : ∀ j, nth (fun i => (w i).val) j < 2 ^ 4 := nth_lt (by norm_num) fun i => ZMod.val_lt (w i)
  have d := digit_sum lt hi
  rw [nth_val, ← bitPack_sum] at d
  rw [w1Decode, w1Encode_form, byte_bitPack _ _ (by omega), ← ZMod.natCast_mod, half]
  exact (congrArg Nat.cast d).trans (ZMod.natCast_zmod_val _)

theorem decode_inj {x y : Bytes} (hx : x.length = 768) (hy : y.length = 768) (h : w1Decode x = w1Decode y) : x = y := by
  refine List.ext_getElem (hx.trans hy.symm) fun j h1 h2 => Fin.ext ?_
  have a := congrFun h ⟨2 * j, by omega⟩
  have b := congrFun h ⟨2 * j + 1, by omega⟩
  simp only [w1Decode] at a b
  rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at a
  rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at b
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, ZMod.natCast_eq_natCast_iff'] at a b
  have := x[j].2
  have := y[j].2
  omega

theorem encode_decode {x : Bytes} (hx : x.length = 768) : w1Encode (w1Decode x) = x :=
  decode_inj (length_w1Encode _) hx (decode_encode _)

theorem parses : Parses := fun x => by
  unfold parse
  by_cases hx : x.length = 832
  · have cut : (x.take 64).length = 64 := by rw [List.length_take]; omega
    have whole : x = x.take 64 ++ w1Encode (w1Decode (x.drop 64)) := by
      rw [encode_decode (by rw [List.length_drop]; omega), List.take_append_drop]
    have ex : ∃ y : Bytes × Vec 6 (ZMod 16), y.1.length = 64 ∧ x = y.1 ++ w1Encode y.2 := ⟨(_, _), cut, whole⟩
    rw [dif_pos ex, if_pos hx]
    obtain ⟨e1, e2⟩ := commitment_inj ((choose_spec ex).2.symm.trans whole)
    exact congrArg some (Prod.ext e1 e2)
  · rw [if_neg hx, dif_neg]
    rintro ⟨y, h1, h2⟩
    exact hx (by rw [h2, List.length_append, h1, length_w1Encode])

theorem shorts : Shorts := fun x => by
  have back (hx : x.length = 48) : two.short (fun i => x.getD i.val 0) = x := by
    refine List.ext_getElem ((List.length_ofFn ..).trans hx.symm) fun j h1 h2 => ?_
    exact (List.getElem_ofFn ..).trans (List.getD_eq_getElem _ _ h2)
  refine ⟨⟨?_, fun hx => ⟨_, back hx⟩⟩, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    exact List.length_ofFn ..
  · conv_lhs => rw [← back hx]
    exact leftInverse_invFun (f := two.short) List.ofFn_injective _

theorem decodes : Decodes := fun Q β V R enc dec spec x k v => by
  rw [Unrolled.onward]
  split_ifs with h
  · rw [(spec x _ v).2 h.choose_spec]; rfl
  · cases e : dec x v with
    | none => rfl
    | some r => exact absurd ⟨r, (spec x r v).1 e⟩ h

theorem counts : Counts := fun c => by
  rw [← Ranking.in_iff, Ranking.In, card_filter]

theorem ball_entry {c : Fin 256 → ℤ} (hc : c ∈ Ball) (i : Fin 256) : c i = -1 ∨ c i = 0 ∨ c i = 1 :=
  ((counts c).1 hc).1 i

theorem pair_cases (p : ZMod 2 × ZMod 2) : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by
  revert p
  decide

theorem signs_bits (c : Challenge) : signs (bits c) = c.1 := funext fun i => by
  rcases ball_entry c.2 i with h | h | h <;> simp [signs, bits, h]

theorem bits_of_unbits {c : Challenge} {v : Fin 256 → ZMod 2 × ZMod 2} (h : unbits v = some c) : bits c = v := by
  unfold unbits at h
  split_ifs at h with t
  have e : signs v = c.1 := congrArg Subtype.val (Option.some.inj h)
  funext i
  have n := t.2 i
  simp only [bits, ← e, signs]
  rcases pair_cases (v i) with a | a | a | a
  · simp [a]
  · exact absurd a n
  · simp [a]
  · simp [a]

theorem pair_ne (a : ℤ) : ((if a = 0 then 0 else 1 : ZMod 2), (if a = -1 then 1 else 0 : ZMod 2)) ≠ (0, 1) := by
  split_ifs with x y
  · omega
  all_goals decide

theorem unbits_of {v : Fin 256 → ZMod 2 × ZMod 2} (t : signs v ∈ Ball ∧ ∀ i, v i ≠ (0, 1)) :
    unbits v = some ⟨signs v, t.1⟩ := dif_pos t

theorem unbits_bits (c : Challenge) : unbits (bits c) = some c :=
  have e := signs_bits c
  (unbits_of ⟨e.symm ▸ c.2, fun i => pair_ne (c.1 i)⟩).trans (congrArg some (Subtype.ext e))

theorem bitsHold : Bits :=
  ⟨fun c c' h => Subtype.ext (by rw [← signs_bits c, h, signs_bits]), fun c _ => ⟨bits_of_unbits, fun h => h ▸ unbits_bits c⟩⟩

theorem maps : Maps := ⟨parses, shorts, decodes, counts, bitsHold⟩
end Quantum.Cells
