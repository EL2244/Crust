import Aggregate.Honest.Proof.Packed.Lanes
import Standards.Fips180.Fast

/-! # SHA-512 on natural numbers, with each value worked out once -/

namespace Aggregate.Honest.Packed
open Standards Standards.Fips180 Standards.Fips180.SHA512

/-- The constants of the rounds, and a rotation to the right. -/
def shaConstants : List ℕ := [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019,
  0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3,
  0xfc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
  0x6ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b, 0xa2bfe8a14cf10364, 0xa81a664bbc423001,
  0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb,
  0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c, 0xd186b8c721c0c207,
  0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x6f067aa72176fba, 0xa637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a,
  0x5fcb6fab3ad6faec, 0x6c44198c4a475817]
@[inherit_doc shaConstants] def rotr (x n : ℕ) : ℕ := (x >>> n ||| x <<< (64 - n)) % 2 ^ 64
/-- The rounds on eight working words and a window of 16 words of the schedule, one block, a list of blocks, and the hash. -/
noncomputable def shaRounds (k : List ℕ → Bool) (ks : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  ks.rec (fun a b c d e f g h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => k [a, b, c, d, e, f, g, h]) fun q _ ih a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 =>
    now (h + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ (2 ^ 64 - 1 - e) &&& g) + q + w0) false fun t =>
    now ((t + ((rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c))) % 2 ^ 64) false fun a' =>
    now ((d + t) % 2 ^ 64) false fun e' =>
    now (((rotr w14 19 ^^^ rotr w14 61 ^^^ w14 >>> 6) + w9 + (rotr w1 1 ^^^ rotr w1 8 ^^^ w1 >>> 7) + w0) % 2 ^ 64) false fun x =>
    ih a' a b c e' e f g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 x
@[inherit_doc shaRounds] noncomputable def shaBlock (s : List ℕ) (m : Block 64) (k : List ℕ → Bool) : Bool :=
  each false (·.toNat) m.toList fun w => match s, w with
    | [a, b, c, d, e, f, g, h], [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] =>
      shaRounds (fun r => each false id (List.zipWith (fun x y => (x + y) % 2 ^ 64) r s) k) shaConstants a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    | _, _ => false
@[inherit_doc shaRounds] noncomputable def shaBlocks (k : List ℕ → Bool) (l : List (Block 64)) : List ℕ → Bool :=
  l.rec k fun m _ ih s => shaBlock s m ih
@[inherit_doc shaRounds] noncomputable def shaK (m : Bytes) (k : Bytes → Bool) : Bool :=
  shaBlocks (fun s => k (s.flatMap fun x => (bytesBE (n := 8) (.ofNat 64 x)).toList)) (Fast.preprocess1024 m) (H0.toList.map (·.toNat))

theorem rotr_eq (x : Word 64) (n : ℕ) (h : n < 64) : rotr x.toNat n = (ROTR n x h).toNat := by
  rw [rotr, ROTR, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt ((Nat.shiftRight_le _ _).trans_lt x.isLt)]

theorem shaRounds_cons (k q ks) (a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : ℕ) :
    shaRounds k (q :: ks) a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 = shaRounds k ks
      ((h + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ (2 ^ 64 - 1 - e) &&& g) + q + w0 + ((rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c))) % 2 ^ 64) a b c
      ((d + (h + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ (2 ^ 64 - 1 - e) &&& g) + q + w0)) % 2 ^ 64) e f g w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
      (((rotr w14 19 ^^^ rotr w14 61 ^^^ w14 >>> 6) + w9 + (rotr w1 1 ^^^ rotr w1 8 ^^^ w1 >>> 7) + w0) % 2 ^ 64) := by
  rw [shaRounds]
  simp only [now_eq]
  rfl
theorem shaBlock_cons {m : Block 64} (k) (a b c d e f g h : ℕ) {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : ℕ}
    (hm : m.toList.map (·.toNat) = [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) : shaBlock [a, b, c, d, e, f, g, h] m k =
    shaRounds (fun r => each false id (List.zipWith (fun x y => (x + y) % 2 ^ 64) r [a, b, c, d, e, f, g, h]) k) shaConstants
      a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 := by
  rw [shaBlock, each_eq, hm]

theorem shaRounds_eq (k) (c w : ℕ → Word 64) : ∀ (n t : ℕ) (s : Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64 × Word 64),
    (∀ j < t + n, w (j + 16) = σ1 (w (j + 14)) + w (j + 9) + σ0 (w (j + 1)) + w j) →
    shaRounds k ((List.range' t n).map fun j => (c j).toNat) s.1.toNat s.2.1.toNat s.2.2.1.toNat s.2.2.2.1.toNat s.2.2.2.2.1.toNat
      s.2.2.2.2.2.1.toNat s.2.2.2.2.2.2.1.toNat s.2.2.2.2.2.2.2.toNat
      (w t).toNat (w (t + 1)).toNat (w (t + 2)).toNat (w (t + 3)).toNat (w (t + 4)).toNat (w (t + 5)).toNat (w (t + 6)).toNat (w (t + 7)).toNat 
      (w (t + 8)).toNat (w (t + 9)).toNat (w (t + 10)).toNat (w (t + 11)).toNat (w (t + 12)).toNat (w (t + 13)).toNat (w (t + 14)).toNat (w (t + 15)).toNat =
    (fun s => k [s.1.toNat, s.2.1.toNat, s.2.2.1.toNat, s.2.2.2.1.toNat, s.2.2.2.2.1.toNat, s.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.1.toNat, s.2.2.2.2.2.2.2.toNat])
      ((List.range' t n).foldl (fun s j => SHA512.round (c j) (w j) s) s)
  | 0, _, _, _ => rfl
  | n + 1, t, (a, b, c', d, e, f, g, h), hw => by
    refine Eq.trans ?_ (shaRounds_eq k c w n (t + 1) (SHA512.round (c t) (w t) (a, b, c', d, e, f, g, h)) fun j hj => hw j (by omega))
    have r := fun x n (h : n < 64) => rotr_eq x n h
    have t1 : (h.toNat + (rotr e.toNat 14 ^^^ rotr e.toNat 18 ^^^ rotr e.toNat 41) + (e.toNat &&& f.toNat ^^^ (2 ^ 64 - 1 - e.toNat) &&& g.toNat) + (c t).toNat + (w t).toNat) % 2 ^ 64 =
        (h + Sigma1 e + Ch e f g + c t + w t).toNat := by
      simp only [r _ 14 (by decide), r _ 18 (by decide), r _ 41 (by decide), ← BitVec.toNat_not, ← BitVec.toNat_and, ← BitVec.toNat_xor,
        BitVec.toNat_add, Nat.mod_add_mod, Sigma1, Ch]
    have ea : (h.toNat + (rotr e.toNat 14 ^^^ rotr e.toNat 18 ^^^ rotr e.toNat 41) + (e.toNat &&& f.toNat ^^^ (2 ^ 64 - 1 - e.toNat) &&& g.toNat) + (c t).toNat + (w t).toNat +
        ((rotr a.toNat 28 ^^^ rotr a.toNat 34 ^^^ rotr a.toNat 39) + (a.toNat &&& b.toNat ^^^ a.toNat &&& c'.toNat ^^^ b.toNat &&& c'.toNat))) % 2 ^ 64 =
        (h + Sigma1 e + Ch e f g + c t + w t + (Sigma0 a + Maj a b c')).toNat := by
      rw [BitVec.toNat_add, ← t1, Nat.mod_add_mod]
      simp only [r _ 28 (by decide), r _ 34 (by decide), r _ 39 (by decide), ← BitVec.toNat_and, ← BitVec.toNat_xor, BitVec.toNat_add,
        Nat.add_mod_mod, Sigma0, Maj]
    have ee : (d.toNat + (h.toNat + (rotr e.toNat 14 ^^^ rotr e.toNat 18 ^^^ rotr e.toNat 41) + (e.toNat &&& f.toNat ^^^ (2 ^ 64 - 1 - e.toNat) &&& g.toNat) + (c t).toNat + (w t).toNat)) % 2 ^ 64 =
        (d + (h + Sigma1 e + Ch e f g + c t + w t)).toNat := by rw [BitVec.toNat_add, ← t1, Nat.add_mod_mod]
    have ex : ((rotr (w (t + 14)).toNat 19 ^^^ rotr (w (t + 14)).toNat 61 ^^^ (w (t + 14)).toNat >>> 6) + (w (t + 9)).toNat +
        (rotr (w (t + 1)).toNat 1 ^^^ rotr (w (t + 1)).toNat 8 ^^^ (w (t + 1)).toNat >>> 7) + (w t).toNat) % 2 ^ 64 = (w (t + 16)).toNat := by
      simp only [hw t (by omega), r _ 19 (by decide), r _ 61 (by decide), r _ 1 (by decide), r _ 8 (by decide), ← BitVec.toNat_ushiftRight,
        ← BitVec.toNat_xor, BitVec.toNat_add, Nat.mod_add_mod, σ0, σ1, SHR]
    rw [List.range'_succ, List.map_cons, shaRounds_cons, ea, ee, ex]
    simp only [SHA512.round, Nat.add_assoc t, Nat.reduceAdd]

theorem window (m : Block 64) : ∃ w : ℕ → Word 64, m.toList = (List.range 16).map w ∧ (∀ t : Fin 80, (schedule m 80)[t] = w t) ∧
    ∀ j < 0 + 80, w (j + 16) = σ1 (w (j + 14)) + w (j + 9) + σ0 (w (j + 1)) + w j := by
  have a := fun t (h : t < 96) => SHA512.getElem_schedule m h
  have b : ∀ t : Fin 80, (schedule m 80)[t.val] = (schedule m 96)[t.val] := fun t =>
    (SHA512.getElem_schedule_of_lt m t.isLt).trans (SHA512.getElem_schedule_of_lt m (by omega)).symm
  simp only [Fin.getElem_fin]
  generalize schedule m 96 = W at a b
  generalize schedule m 80 = V at b
  refine ⟨fun j => if hj : j < 96 then W[j] else 0, List.ext_getElem (by simp) fun j h1 _ => ?_, fun t => ?_, fun j hj => ?_⟩
  · have : j < 16 := by simpa using h1
    rw [List.getElem_map, List.getElem_range, dif_pos (by omega), a, dif_pos (by omega), Vector.getElem_toList]
  · exact (b t).trans (dif_pos (by omega)).symm
  · dsimp only
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), a, dif_neg (by omega)]
    rfl
theorem constants_eq : shaConstants = (List.range' 0 80).map fun j => (K.toList.getD j 0).toNat := by decide +kernel

theorem shaBlock_spec {H : Vector (Word 64) 8} {m k} (h : shaBlock (H.toList.map (·.toNat)) m k = true) :
    k ((processBlock H m).toList.map (·.toNat)) = true := by
  obtain ⟨w, low, get, step⟩ := window m
  have run := shaRounds_eq (fun r => each false id (List.zipWith (fun x y => (x + y) % 2 ^ 64) r (H.toList.map (·.toNat))) k)
    (K.toList.getD · 0) w 80 0 (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) step
  have same : (List.range' 0 80).foldl (fun s j => SHA512.round (K.toList.getD j 0) (w j) s) (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) =
      (List.finRange 80).foldl (fun s t => SHA512.round K[t] (schedule m 80)[t] s) (H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]) := by
    rw [← List.range_eq_range', ← List.map_coe_finRange_eq_range, List.foldl_map]
    refine congrArg (List.foldl · _ _) (funext fun s => funext fun t => ?_)
    rw [get, List.getD_eq_getElem _ _ (by simp), Vector.getElem_toList, Fin.getElem_fin]
  rw [same, ← constants_eq] at run
  rw [SHA512.processBlock_eq]
  generalize List.foldl _ _ (List.finRange 80) = s at run ⊢
  rw [Fast.toList8] at h run
  simp only [List.map_cons, List.map_nil, zero_add] at h run
  rw [shaBlock_cons (hm := by rw [low]; rfl), run] at h
  rw [each_eq, List.map_id] at h
  refine (congrArg k ?_).trans h
  simp only [Vector.toList_mk, List.map_cons, List.map_nil]
  repeat rw [List.zipWith_cons_cons, ← BitVec.toNat_add]
  rfl

theorem shaBlocks_spec {k} : ∀ {l : List (Block 64)} {H : Vector (Word 64) 8}, shaBlocks k l (H.toList.map (·.toNat)) = true →
    k ((l.foldl processBlock H).toList.map (·.toNat)) = true
  | [], _, h => h
  | _ :: l, _, h => shaBlocks_spec (l := l) (shaBlock_spec (k := shaBlocks k l) h)

theorem shaK_spec {m k} (hm : m.length < 2 ^ 125) (h : shaK m k = true) : k (SHA512.bytes m hm).toList = true := by
  have := shaBlocks_spec h
  rw [List.flatMap_map] at this
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have e : SHA512.bytes.hash m hm = Fast.digest (k := 8) 64 ((Fast.preprocess1024 m).foldl Fast.SHA512.processBlock H0) :=
    congrFun (congrFun (eq_of_heq (Hash.mk.inj Fast.SHA512.bytes_eq).2.2.2) m) hm
  rw [e, Fast.digest, toList_first, ← Fast.SHA512.processBlock_eq, List.take_of_length_le (by rw [Fast.toList8]; simp)]
  exact this

end Aggregate.Honest.Packed
