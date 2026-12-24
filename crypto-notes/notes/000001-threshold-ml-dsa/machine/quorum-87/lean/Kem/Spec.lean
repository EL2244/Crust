import Kem.ProofC
/-! The contracts of ML-KEM. -/
namespace Threshold.KCode
open Threshold.Lang Threshold.Kem Threshold.Code
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

theorem one_toList {ix : Vec} (h : ix.size = 1) (c : Nat) : (wr ix 0 c).toList = [c] :=
  toList_of_rd (by simp [h]) fun i hi => by
    rw [size_wr, h] at hi
    rw [rd_wr, if_pos (by omega), show i = 0 by omega]; rfl
theorem upper {g : Vec} (h : g.size = 64) : (slice g 32 32).toList = g.toList.drop 32 := by
  rw [toList_slice, List.take_of_length_le (by simp; omega)]
theorem pack_encode {a : Vec} (h : a.size = 256) : Spec.pack 12 a.size (rd a) = encode a := by
  rw [h, encode, bitPack_eq]; exact Pm.pack_congr fun i _ => (get_eq ..).symm

theorem kem_gen.spec (ek s d : Vec) (h1 : ek.size = 1568) (h2 : s.size = 1536) (h3 : d.size = 32) :
    kem_gen.Shows O [] [ek, s, d] fun _ out ms => ms = [.reveal (rho d.toList)] ∧
      (out 0).toList = (keyGen d.toList).1 ∧ (out 1).toList = secret d.toList := by
  vc_start
  vc
  have eg : g.toList = G (d.toList.take 32 ++ [4]) := by
    rw [h_kem_sha.1, size_zeros, one_toList size_zeros, List.take_of_length_le (by simp [h3])]; rfl
  have e1 : (slice g 0 32).toList = rho d.toList := by rw [toList_slice_zero, eg]; rfl
  have e2 := upper sz_g
  rw [eg] at e2
  have Y := h_kem_secret
  rw [e2] at Y
  have bY := Y.bnd sz_y
  have bY' : Bnd y (2 ^ 12) := bY.mono (by decide)
  vc_for Cuts ek 384 (fun i => encode (add (dot (matrix (Kem.rho d.toList) i) fun i => ntt (noise ((G (d.toList.take 32 ++ [4])).drop 32) i))
      (ntt (noise ((G (d.toList.take 32 ++ [4])).drop 32) (4 + i))))) i ∧
    Cuts s 384 (fun i => encode (ntt (noise ((G (d.toList.take 32 ++ [4])).drop 32) i))) i
  · exact ⟨nofun, nofun⟩
  · vc_for Rows A (matrix (Kem.rho d.toList) i) j
    · exact nofun
    · vc
      exact inv.step hi_j sz_A (by rw [h_kem_sample, e1, matrix]) (sample_poly _)
    · have bA := inv.bnd sz_A
      vc_step 4
      have bw : Bnd w (2 ^ 12) := h_kem_add.2.mono (by decide)
      have sp : (slice y (256 * i) 256).size = 256 := size_slice (by omega)
      vc
      refine ⟨inv_0.1.step (by omega) sz_ek' ?_, inv_0.2.step (by omega) sz_s' ?_⟩
      · rw [h_pack_0, pack_encode sz_w, h_kem_add.1, h_kem_ntt.1, h_kem_noise.1, h_kem_dot.1, dot_congr inv.eq Y.eq, e2]
      · rw [h_pack, pack_encode sp]; exact congrArg encode (Y.eq i hi_i)
  · vc
    refine ⟨by rw [e1], ?_, ?_⟩
    · rw [toList_tail (by rw [size_slice (by omega)]; omega), show 1536 = 4 * 384 from rfl, inv.1.all, e1, keyGen_eq]; rfl
    · rw [secret, ← inv.2.all, List.take_of_length_le (by simp; omega)]
theorem kem_enc.spec (c k ek m : Vec) (h1 : c.size = 1568) (h2 : k.size = 32) (h3 : ek.size = 1568) (h4 : m.size = 32)
    (b3 : Bnd ek 256) (b4 : Bnd m 256) :
    kem_enc.Does O [] [c, k, ek, m] fun _ out =>
      (out 0).toList = (encaps ek.toList m.toList).2 ∧ (out 1).toList = (encaps ek.toList m.toList).1 := by
  vc_start
  vc
  have eg : g.toList = G (m.toList ++ H ek.toList) := by
    rw [h_kem_sha.1, h_kem_sha_0.1, size_zeros, size_zeros, List.append_nil]; rfl
  rw [h_kem_encrypt, upper sz_g, toList_slice_zero, eg, encaps_eq]
  exact ⟨rfl, rfl⟩
theorem decrypt_append {s : Bytes} (h : s.length = 1536) (t c : Bytes) : decrypt (s ++ t) c = decrypt s c := by
  have e : ∀ i, i < 4 → decode ((s ++ t).drop (384 * i)) = decode (s.drop (384 * i)) := fun i hi => by
    rw [List.drop_append_of_le_length (by omega), ← decode_cut (m := (s.drop (384 * i)).length) _ (by simp; omega), List.take_left]
  rw [decrypt_eq, decrypt_eq, dot_congr e fun _ _ => rfl]
theorem decaps_eq {s ek h : Bytes} (h1 : s.length = 1536) (h2 : ek.length = 1568) (h3 : h.length = 32) (z c : Bytes) :
    decaps (s ++ ek ++ h ++ z) c = if encrypt ek (decrypt s c) ((G (decrypt s c ++ h)).drop 32) = c
      then (G (decrypt s c ++ h)).take 32 else J (z ++ c) := by
  have a : decrypt (s ++ ek ++ h ++ z) c = decrypt s c := by rw [List.append_assoc, List.append_assoc, decrypt_append h1]
  have b : ((s ++ ek ++ h ++ z).drop 3104).take 32 = h := by
    rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' h3]
  have d : ((s ++ ek ++ h ++ z).drop 1536).take 1568 = ek := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' h1, List.take_left' h2]
  have e : (s ++ ek ++ h ++ z).drop 3136 = z := List.drop_left' (by simp; omega)
  simp only [decaps_parts, a, b, d, e]
theorem kem_dec.spec (k s z ek c : Vec) (h1 : k.size = 32) (h2 : s.size = 1536) (h3 : z.size = 32) (h4 : ek.size = 1568)
    (h5 : c.size = 1568) (b2 : Bnd s 256) (b4 : Bnd ek 256) (b5 : Bnd c 256) :
    kem_dec.Does O [] [k, s, z, ek, c] fun _ out =>
      (out 0).toList = decaps (s.toList ++ ek.toList ++ H ek.toList ++ z.toList) c.toList := by
  vc_start
  vc_step 4
  have bb : Bnd b 256 := bnd_of_bytes (h_kem_encrypt ▸ encrypt_bytes _ _ _)
  vc
  have eg : g.toList = G (decrypt s.toList c.toList ++ H ek.toList) := by
    rw [h_kem_sha_1.1, h_kem_sha_0.1, h_kem_decrypt.1, size_zeros, size_zeros, List.append_nil]; rfl
  have ek' : k.toList = J (z.toList ++ c.toList) := by rw [h_kem_sha.1, h1]; rfl
  have eb : b = c ↔ encrypt ek.toList (decrypt s.toList c.toList) ((G (decrypt s.toList c.toList ++ H ek.toList)).drop 32) = c.toList := by
    rw [← eg, ← upper sz_g, ← h_kem_decrypt.1, ← h_kem_encrypt, Array.toList_inj]
  have bk := h_kem_sha.2
  have bg := h_kem_sha_1.2
  subst h_same
  vc_for Fill k k₀ (fun i => if b = c then rd g i else rd k₀ i) i
  · exact Fill.start
  · have e := inv.here
    have := bk i
    have := bg i
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc
    rw [decaps_eq (by simp [h2]) (by simp [h4]) (length_H _), ← eg, ← ek']
    have I := inv.is sz_k
    by_cases c' : b = c
    · rw [if_pos (eg ▸ eb.1 c'), ← toList_slice_zero]
      exact congrArg _ (I.eq ⟨size_slice (by omega), fun i hi => by rw [rd_slice_lt hi, Nat.zero_add]; exact (if_pos c').symm⟩)
    · rw [if_neg fun x => c' (eb.2 (eg ▸ x))]
      exact congrArg _ (I.eq ⟨by assumption, fun i hi => (if_neg c').symm⟩)
theorem bits_drop (b : Bytes) (o : Nat) : Sig.Encode.bytesToBits (b.drop o) = (Sig.Encode.bytesToBits b).drop (8 * o) := by
  induction o generalizing b with
  | zero => rfl
  | succ o ih =>
    cases b with
    | nil => simp [Sig.Encode.bytesToBits]
    | cons x b =>
      rw [List.drop_succ_cons, ih, show 8 * (o + 1) = 8 + 8 * o by omega, ← List.drop_drop]
      congr 1
theorem check_iff {ek : Bytes} (h : ek.length = 1568) (b : IsBytes ek) :
    checkKey ek = true ↔ ∀ n, n < 1024 → Spec.unpack 12 (ek.take 1536) 0 n < 3329 := by
  have l : (ek.take 1536).length = 1536 := by simp [h]
  have row : ∀ i, i < 4 → encode (decode (ek.drop (384 * i))) =
      Spec.pack 12 256 fun j => Spec.unpack 12 (ek.take 1536) 0 (256 * i + j) % 3329 := fun i hi =>
    (bitPack_eq ..).trans <| Pm.pack_congr fun j hj => by
      rw [get_eq, decode, rd_poly _ hj, ← bitUnpack_eq, unpack_cut _ (by omega), simpleBitUnpack, simpleBitUnpack, bits_drop,
        List.drop_drop, show 8 * (384 * i) + j * 12 = (256 * i + j) * 12 by omega]
  have all : Kem.cat (fun i => encode (decode (ek.drop (384 * i)))) =
      Spec.pack 12 1024 fun n => Spec.unpack 12 (ek.take 1536) 0 n % 3329 := by
    rw [Kem.cat, row 0 (by decide), row 1 (by decide), row 2 (by decide), row 3 (by decide), show 1024 = 256 + 256 + 256 + 256 from rfl, Pm.pack_add (n := 256 + 256 + 256) 256 (by decide),
      Pm.pack_add (n := 256 + 256) 256 (by decide), Pm.pack_add (n := 256) 256 (by decide)]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  simp only [checkKey_eq (bytes_take b _), h, true_and, decide_eq_true_eq, all]
  refine ⟨fun e n hn => ?_, fun e => ?_⟩
  · have := Pm.unpack_pack (c := 12) (n := 1024) (f := fun n => Spec.unpack 12 (ek.take 1536) 0 n % 3329) (by decide) hn
    rw [e] at this; omega
  · rw [Pm.pack_congr (g := Spec.unpack 12 (ek.take 1536) 0) fun n hn => Nat.mod_eq_of_lt (e n hn)]
    exact Pm.pack_unpack (by rw [l]) (bytes_take b _)
theorem kem_ok.spec (ek : Vec) (h : ek.size = 1568) (b : Bnd ek 256) :
    kem_ok.Does O [] [ek] fun r _ => r = bit (checkKey ek.toList = true) := by
  vc_start
  vc
  rw [h_vin, sz_t]
  refine bit_congr ?_
  rw [check_iff (by simp [h]) fun x hx => b.mem hx, ← toList_slice_zero]
  exact forall_congr' fun n => forall_congr' fun hn => by rw [h_unpack.1.2 n (by simpa using hn)]; simp
end Threshold.KCode
