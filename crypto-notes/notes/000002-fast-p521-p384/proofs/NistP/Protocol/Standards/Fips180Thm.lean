import NistP.Protocol.Standards.BitsThm
import Forms.Sha2
import Theorems.Fips180

/-!
# `Hash.sha512` and `Hash.sha384` compute SHA-512 and SHA-384 of FIPS 180-4
-/
namespace NistP.Tie
open Hash Standards Standards.Fips180 Standards.Fips180.SHA512 Agree.Sha2

/-! ## Constants -/

/-- The hash value of a state. -/
private def hv (s : Sha512.State) : Vector (Word 64) 8 :=
  #v[s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec]

private theorem K_word : ∀ t : Fin 80, (Sha512.roundConstants.getD t 0).toBitVec = K[t] := by decide +kernel

/-- STATUS: The eighty constants of `Hash.sha512` are those of FIPS 180-4, 4.2.3, the first sixty-four bits of the fractional parts of the
cube roots of the first eighty prime numbers. -/
theorem K_eq : Sha512.roundConstants.map (·.toBitVec) = K.toList ∧ ∀ t < 80,
    (Sha512.roundConstants.getD t 0).toNat = ⌊2 ^ 64 * Int.fract ((Nat.nth Nat.Prime t : ℝ) ^ (1 / 3 : ℝ))⌋₊ :=
  ⟨by decide +kernel, fun t h => (congrArg BitVec.toNat (K_word ⟨t, h⟩)).trans (SHA512.K_eq ⟨t, h⟩)⟩

/-- STATUS: The initial values of `Hash.sha512` and `Hash.sha384` are those of FIPS 180-4, 5.3.5 and 5.3.4, the first sixty-four bits of the
fractional parts of the square roots of the first eight and of the ninth to sixteenth prime numbers. -/
theorem iv_eq : let words (s : Sha512.State) := [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]
    ((words Sha512.iv512).map (·.toBitVec) = SHA512.H0.toList ∧ (words Sha512.iv384).map (·.toBitVec) = SHA384.H0.toList) ∧ ∀ j < 8,
    ((words Sha512.iv512).getD j 0).toNat = ⌊2 ^ 64 * Int.fract √(Nat.nth Nat.Prime j)⌋₊ ∧
      ((words Sha512.iv384).getD j 0).toNat = ⌊2 ^ 64 * Int.fract √(Nat.nth Nat.Prime (8 + j))⌋₊ := by
  refine ⟨⟨rfl, rfl⟩, fun j h => ⟨.trans ?_ (SHA512.H0_eq ⟨j, h⟩), .trans ?_ (SHA384.H0_eq ⟨j, h⟩)⟩⟩ <;> revert j <;> decide +kernel

/-! ## Words and rounds -/

private theorem rotr_eq (x k : UInt64) (h0 : 0 < k.toNat) (h : k.toNat < 64) : (rotr x k).toBitVec = ROTR k.toNat x.toBitVec := by
  have e1 : (k.toBitVec % 64).toNat = k.toNat := by rw [BitVec.toNat_umod]; simp; omega
  have e2 : ((64 - k).toBitVec % 64).toNat = 64 - k.toNat := by rw [BitVec.toNat_umod, UInt64.toBitVec_sub]; simp [BitVec.toNat_sub]; omega
  simp only [rotr, ROTR, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftLeft, BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e1, e2]

private theorem sigmas (x : UInt64) : (Sha512.bigSigma0 x).toBitVec = Sigma0 x.toBitVec ∧ (Sha512.bigSigma1 x).toBitVec = Sigma1 x.toBitVec ∧
    (Sha512.smallSigma0 x).toBitVec = σ0 x.toBitVec ∧ (Sha512.smallSigma1 x).toBitVec = σ1 x.toBitVec := by
  simp (disch := decide) only [Sha512.bigSigma0, Sha512.bigSigma1, Sha512.smallSigma0, Sha512.smallSigma1, UInt64.toBitVec_xor, rotr_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The working variables of a state. -/
private def vars (s : Sha512.State) :=
  (s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec)

private theorem round_eq (s : Sha512.State) (k w : UInt64) : vars (Sha512.round s k w) = round k.toBitVec w.toBitVec (vars s) := by
  simp only [Sha512.round, SHA512.round, vars, UInt64.toBitVec_add, sigmas]; rfl

/-- The window of sixteen words in `Sha512.rounds` is the schedule `W` from `t` on. -/
private theorem rounds_eq {W : ℕ → Word 64} (next : ∀ t, 16 ≤ t → t < 80 → W t = σ1 (W (t - 2)) + W (t - 7) + σ0 (W (t - 15)) + W (t - 16))
    (ks : List UInt64) (s : Sha512.State) (w : List UInt64) (t : ℕ) (ht : t + ks.length ≤ 80) (hl : w.length = 16)
    (hw : ∀ i < 16, t + i < 80 → (w.getD i 0).toBitVec = W (t + i)) :
    vars (Sha512.rounds s w ks) = (List.range ks.length).foldl (fun v i => round (ks.getD i 0).toBitVec (W (t + i)) v) (vars s) := by
  induction ks generalizing s w t with
  | nil => rfl
  | cons k ks ih =>
    rw [List.length_cons] at ht
    rw [Sha512.rounds, List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, ih _ _ (t + 1) (by omega) (by simp [hl]) fun i hi h => ?_,
      round_eq, hw 0 (by omega) (by omega)]
    · simp only [List.getD_cons_succ, Nat.succ_eq_add_one, add_assoc, add_comm 1]; rfl
    by_cases c : i < 15
    · rw [List.getD_append _ _ _ _ (by simp [hl, c]), add_assoc, add_comm 1, ← hw _ (by omega) (by omega)]
      cases w <;> simp
    · obtain rfl : i = 15 := by omega
      rw [List.getD_append_right _ _ _ _ (by simp [hl]), show 15 - w.tail.length = 0 by simp [hl], next _ (by omega) h]
      simp (disch := omega) only [List.getD_cons_zero, UInt64.toBitVec_add, sigmas, hw]
      rfl

/-! ## Blocks -/

private theorem schedule_eq (s : Sha512.State) (w : List UInt64) (M : Block 64) (hl : w.length = 16) (hw : ∀ i (h : i < 16), (w.getD i 0).toBitVec = M[i]) :
    vars (Sha512.rounds s w Sha512.roundConstants) = (List.finRange 80).foldl (fun v t => round K[t] (schedule M 80)[t] v) (vars s) := by
  have g := @getElem_schedule M 80
  generalize schedule M 80 = V at g ⊢
  let W (t : ℕ) : Word 64 := if h : t < 80 then V[t] else 0
  rw [rounds_eq (W := W) (fun t h h' => by simp (disch := omega) only [W, dif_pos]; rw [g h', dif_neg (by omega)]) _ s w 0 (by decide) hl fun i hi _ => by
      rw [zero_add, hw i hi]; exact ((dif_pos (by omega)).trans ((g _).trans (dif_pos (by omega)))).symm,
    show List.range Sha512.roundConstants.length = (List.finRange 80).map Fin.val by decide +kernel, List.foldl_map]
  exact List.foldl_ext _ _ _ fun v t _ => by rw [K_word, zero_add]; exact congrArg (round _ · v) (dif_pos t.2)

private theorem sum_eq (s : Sha512.State) {t : Sha512.State} {v} (r : vars t = v) :
    hv ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩ = #v[v.1 + (hv s)[0], v.2.1 + (hv s)[1], v.2.2.1 + (hv s)[2],
      v.2.2.2.1 + (hv s)[3], v.2.2.2.2.1 + (hv s)[4], v.2.2.2.2.2.1 + (hv s)[5], v.2.2.2.2.2.2.1 + (hv s)[6], v.2.2.2.2.2.2.2 + (hv s)[7]] := by
  subst r; simp [hv, vars, BitVec.add_comm]

private theorem compress_eq (s : Sha512.State) (block : Bytes) (M : Block 64)
    (hM : ∀ j (h : j < 16), M[j] = .ofNat _ (beNat ((block.drop (8 * j)).take 8))) : hv (Sha512.compress s block) = processBlock (hv s) M := by
  have r := schedule_eq s ((pieces 8 16 block).map fun w => UInt64.ofNat (beNat w)) M (by simp [pieces_eq]) fun i hi => by
    simp [hM, pieces_eq, List.getD_eq_getElem?_getD, hi]; rfl
  have e : ((hv s)[0], (hv s)[1], (hv s)[2], (hv s)[3], (hv s)[4], (hv s)[5], (hv s)[6], (hv s)[7]) = vars s := rfl
  rw [processBlock_eq, e, ← r, Sha512.compress]
  exact sum_eq s rfl

private theorem toLib_pad (m : Bytes) : toLib (Sha512.pad m) = pad128 (toLib m) := by
  rw [Sha512.pad, pad128, length_toLib, show (128 - (m.length + 17) % 128) % 128 = (239 - m.length % 128) % 128 by omega]
  simp only [toLib_append, toLib_beBytes, zeros, toLib_replicate]; rfl

private theorem hash_eq (iv : Sha512.State) (m : Bytes) : toLib (Sha512.hash iv m) = Agree.Sha2.bytes (n := 8) (hash128 (hv iv) (toLib m)).toList := by
  have out (s : Sha512.State) : toLib s.bytes = Agree.Sha2.bytes (n := 8) (hv s).toList := by
    simp [Sha512.State.bytes, Agree.Sha2.bytes, hv, toLib_beBytes]
  rw [Sha512.hash, out, hash128, ← toLib_pad, length_toLib, pieces_eq, List.foldl_map]
  congr 2
  refine (List.foldl_hom hv (g₂ := fun H i => processBlock H (block128 _ i)) fun s i => (compress_eq _ _ _ fun j hj => ?_).symm).symm
  rw [block128, Vector.getElem_ofFn, ← toLib_drop, ← toLib_take, natOfBytesBE_toLib, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

/-! ## The functions -/
variable (m : Bytes)

/-- STATUS: For a message of fewer than `2^128` bits, the padding of `Hash.Sha512.pad` on bytes is that of FIPS 180-4, 5.1.2, on bits. -/
theorem pad_eq (h : (bitsOfBytesMsb (toLib m)).length < 2 ^ 128) : bitsOfBytesMsb (toLib (Sha512.pad m)) = pad1024 (bitsOfBytesMsb (toLib m)) h := by
  rw [toLib_pad, bits_pad128]

theorem sha512_bytes (h) : toLib (sha512 m) = SHA512.bytes (toLib m) h := (hash_eq ..).trans (SHA512_eq ..).symm

theorem sha384_bytes (h) : toLib (sha384 m) = SHA384.bytes (toLib m) h := by rw [sha384, toLib_take, hash_eq, Agree.Sha2.SHA384_eq]; rfl

/-- STATUS: For every byte string that FIPS 180-4 takes, of fewer than `2^128` bits, `Hash.sha512` computes SHA-512 (6.4) of its bits. -/
theorem sha512_eq (h : (bitsOfBytesMsb (toLib m)).length < 2 ^ 128) :
    bitsOfBytesMsb (toLib (sha512 m)) = SHA512 (bitsOfBytesMsb (toLib m)) h := by
  rw [sha512_bytes m (by simp at h ⊢; omega)]; exact bitsOfBytesMsb_bytesOfBitsMsb (n := 64) _

/-- STATUS: For every byte string that FIPS 180-4 takes, of fewer than `2^128` bits, `Hash.sha384` computes SHA-384 (6.5) of its bits. -/
theorem sha384_eq (h : (bitsOfBytesMsb (toLib m)).length < 2 ^ 128) :
    bitsOfBytesMsb (toLib (sha384 m)) = SHA384 (bitsOfBytesMsb (toLib m)) h := by
  rw [sha384_bytes m (by simp at h ⊢; omega)]; exact bitsOfBytesMsb_bytesOfBitsMsb (n := 48) _

/-- STATUS: The digests have 64 and 48 bytes. -/
theorem length_sha : (sha512 m).length = 64 ∧ (sha384 m).length = 48 := by
  simp [sha512, sha384, Sha512.hash, Sha512.State.bytes]

end NistP.Tie
