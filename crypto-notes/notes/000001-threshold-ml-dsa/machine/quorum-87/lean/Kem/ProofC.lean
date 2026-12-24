import Kem.ProofB
/-! Contracts of the procedures on vectors. -/
namespace Threshold.KCode
open Threshold.Lang Threshold.Kem Threshold.Code
open Sig.Encode (simpleBitUnpack)
variable (O : Oracle)

/-- The first i polynomials of v are F 0, F 1, ..., and their entries are residues. -/
def Rows (v : Vec) (F : Nat → Poly) (i : Nat) : Prop := ∀ k, k < i → part v k = F k ∧ Bnd (F k) 3329
theorem Rows.step {v b : Vec} {F : Nat → Poly} {i : Nat} (h : Rows v F i) (hi : i < 4) (sv : v.size = 1024)
    (e : b = F i) (p : ∃ f, F i = poly f) : Rows (splice v (256 * i) b) F (i + 1) := fun k hk => by
  have s := of_poly p
  by_cases c : k = i
  · subst c; exact ⟨by rw [part, slice_splice_same (e ▸ s.1) (by omega), e], s.2⟩
  · exact ⟨by rw [part, slice_splice_row (e ▸ s.1) (Ne.symm c)]; exact (h k (by omega)).1, (h k (by omega)).2⟩
theorem Rows.bnd {v : Vec} {F : Nat → Poly} (h : Rows v F 4) (sv : v.size = 1024) : Bnd v 3329 :=
  Bnd.of_lt (by decide) fun n hn => by
    have k := h (n / 256) (by omega)
    have := k.2 (n % 256)
    rwa [← k.1, rd_part _ _ (Nat.mod_lt _ (by decide)), Nat.mod_add_div] at this
theorem Rows.eq {v : Vec} {F : Nat → Poly} (h : Rows v F 4) (i : Nat) (hi : i < 4) : part v i = F i := (h i hi).1
/-- The first i pieces of n bytes are F 0, F 1, ... -/
def Cuts (v : Vec) (n : Nat) (F : Nat → Bytes) (i : Nat) : Prop := ∀ k, k < i → (slice v (n * k) n).toList = F k
theorem Cuts.step {v b : Vec} {n i : Nat} {F : Nat → Bytes} (h : Cuts v n F i) (sv : n * i + n ≤ v.size) (sb : b.size = n)
    (e : b.toList = F i) : Cuts (splice v (n * i) b) n F (i + 1) := fun k hk => by
  by_cases c : k = i
  · subst c; rw [slice_splice_same sb sv, e]
  · rw [slice_splice_row sb (Ne.symm c)]; exact h k (by omega)
theorem Cuts.all {v : Vec} {n : Nat} {F : Nat → Bytes} (h : Cuts v n F 4) : v.toList.take (4 * n) = Kem.cat F := by
  rw [← toList_slice_zero, show 4 * n = n + n + n + n by omega, toList_slice_add, toList_slice_add, toList_slice_add, Kem.cat, ← h 0 (by decide),
    ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide), show n * 3 = n + n + n by omega, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.mul_two]
theorem toList_tail {v b : Vec} {o : Nat} (h : o + b.size = v.size) : (splice v o b).toList = v.toList.take o ++ b.toList := by
  rw [toList_splice (by omega), List.drop_of_length_le (by simp; omega), List.append_nil]

theorem unpack_cut {c m j : Nat} (b : Bytes) (h : c * (j + 1) ≤ 8 * m) : simpleBitUnpack c (b.take m) j = simpleBitUnpack c b j :=
  by rw [bitUnpack_eq, bitUnpack_eq]; exact Pm.unpack_slice (o := 0) h
theorem decode_cut {m : Nat} (b : Bytes) (h : 384 ≤ m) : decode (b.take m) = decode b :=
  poly_congr fun j hj => by rw [unpack_cut b (by omega)]
theorem decompress_cut {d m : Nat} (b : Bytes) (h : 32 * d ≤ m) : decompress d (b.take m) = decompress d b :=
  poly_congr fun j hj => by
    rw [unpack_cut b (Nat.le_trans (Nat.mul_le_mul_left d (show j + 1 ≤ 256 from hj)) (by omega))]

theorem kem_secret.spec (y s : Vec) (sy : y.size = 1024) (ss : s.size = 32) :
    kem_secret.Does O [] [y, s] fun _ out => Rows (out 0) (fun i => ntt (noise s.toList i)) 4 := by
  vc_start
  vc_for Rows y (fun i => ntt (noise s.toList i)) i
  · exact nofun
  · vc
    rw [splice_splice_same (by omega)]
    exact inv.step hi_i sz_y (by rw [h_kem_ntt.1, h_kem_noise.1]) (ntt_poly _)
  · vc; exact inv

theorem kem_decode.spec (a b : Vec) (sa : a.size = 1024) (sb : b.size = 1536) (hb : Bnd b 256) :
    kem_decode.Does O [] [a, b] fun _ out => Rows (out 0) (fun i => decode (b.toList.drop (384 * i))) 4 := by
  vc_start
  vc_for Fill a a₀ (fun n => simpleBitUnpack 12 (b.toList.drop (384 * (n / 256))) (n % 256)) (256 * i)
  · exact Fill.start
  · vc
    refine inv.row sz_a' (by omega) fun j hj => ?_
    rw [h_unpack.1.2 j (by rw [size_slice (by omega)]; exact hj), toList_slice, show (256 * i + j) / 256 = i by omega,
      show (256 * i + j) % 256 = j by omega, ← unpack_cut (m := 384) _ (by omega), bitUnpack_eq]
  · have I := inv
    have B : ∀ n, n < 1024 → rd a n < 4096 := fun n hn => by rw [I.on hn]; exact Sig.Encode.simpleBitUnpack_lt 12 _ _
    vc_for Fill a a₀ (fun j => rd a₀ j % 3329) j
    · exact Fill.start
    · have e := inv.here
      have b := B j hi_j
      vc
      exact inv.wr (by omega) (by rw [h_kem_csub, e])
    · vc
      intro k hk
      refine ⟨eq_poly (size_slice (by omega)) fun j hj => ?_, poly_bnd _⟩
      rw [rd_part _ _ hj, inv.on (by omega), I.on (by omega), show (j + 256 * k) / 256 = k by omega,
        show (j + 256 * k) % 256 = j by omega]

theorem kem_encrypt.spec (c ek m r : Vec) (h1 : c.size = 1568) (h3 : ek.size = 1568) (h4 : m.size = 32) (h5 : r.size = 32)
    (b3 : Bnd ek 256) (b4 : Bnd m 256) :
    kem_encrypt.Does O [] [c, ek, m, r] fun _ out => (out 0).toList = encrypt ek.toList m.toList r.toList := by
  vc_start
  vc_step 1
  have Y := h_kem_secret
  have bY := Y.bnd sz_y
  have ρ : (slice ek 1536 32).toList = ek.toList.drop 1536 := by
    rw [toList_slice, List.take_of_length_le (by simp; omega)]
  vc_for Cuts c 352 (fun i => compress 11 (add (nttInv (dot (matrix (ek.toList.drop 1536) · i) fun i => ntt (noise r.toList i)))
    (noise r.toList (4 + i)))) i
  · exact nofun
  · vc_for Rows A (matrix (ek.toList.drop 1536) · i) j
    · exact nofun
    · vc
      exact inv.step hi_j sz_A (by rw [h_kem_sample, ρ]; rfl) (sample_poly _)
    · have bA := inv.bnd sz_A
      vc
      refine inv_0.step (by omega) sz_c' ?_
      rw [h_kem_compress, h_kem_add.1, h_kem_noise.1, h_kem_intt.1, h_kem_dot.1, dot_congr inv.eq Y.eq]
  · vc_step 1
    have D := h_kem_decode
    have bD := D.bnd sz_A
    vc
    have cut : ∀ i, i < 4 → part A i = decode (ek.toList.drop (384 * i)) := fun i hi => by
      rw [D.eq i hi, toList_slice_zero, List.drop_take, decode_cut _ (by omega)]
    rw [toList_tail (by omega), show 1408 = 4 * 352 from rfl, inv.all, h_kem_compress, h_kem_add.1, h_kem_decompress.1,
      h_kem_add_0.1, h_kem_noise.1, h_kem_intt.1, h_kem_dot.1, dot_congr cut Y.eq, encrypt]

theorem kem_decrypt.spec (m s c : Vec) (h1 : m.size = 32) (h2 : s.size = 1536) (h3 : c.size = 1568) (b2 : Bnd s 256) (b3 : Bnd c 256) :
    kem_decrypt.Does O [] [m, s, c] fun _ out => (out 0).toList = decrypt s.toList c.toList ∧ Bnd (out 0) 256 := by
  vc_start
  vc_for Rows u (fun i => ntt (decompress 11 (c.toList.drop (352 * i)))) i
  · exact nofun
  · vc
    rw [splice_splice_same (by omega)]
    exact inv.step hi_i sz_u (by rw [h_kem_ntt.1, h_kem_decompress.1, toList_slice, decompress_cut _ (by omega)]) (ntt_poly _)
  · have bu := inv.bnd sz_u
    vc_step 1
    have D := h_kem_decode
    have bD := D.bnd sz_t
    vc
    refine ⟨?_, bnd_of_bytes (h_kem_compress ▸ compress_bytes _ _)⟩
    rw [h_kem_compress, h_kem_sub.1, h_kem_decompress.1, h_kem_intt.1, h_kem_dot.1, dot_congr D.eq inv.eq, toList_slice,
      decompress_cut _ (by omega), decrypt_eq]
end Threshold.KCode
