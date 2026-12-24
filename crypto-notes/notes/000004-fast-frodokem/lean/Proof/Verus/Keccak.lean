import Proof.Verus.Basic
import Proof.Frodo.Contracts

/-! # Keccak and the sponge of the Verus specification are those of `Spec/` -/

namespace FrodoAsm.Verus

variable [Unspecified]

omit [Unspecified] in
private theorem new_lanes {f : Int → BitVec 64} {g : Nat → BitVec 64}
    (h : ∀ i : Nat, i < 25 → f i = g i) : Seq.new LANES.toNat f = Keccak.lanes g :=
  new_eq (n := 25) h

/-! ## The step mappings -/

private theorem lane_eq {s : List (BitVec 64)} (hs : s.length = 25) {x y : Int} {i : Nat}
    (h : x + 5 * y = i) (hi : i < 25) : lane s x y = nth i s :=
  index_eq s h (by omega)

private theorem theta_c_eq {s : List (BitVec 64)} (hs : s.length = 25) {x : Int} {i : Nat}
    (h : x = i) (hi : i < 5) : theta_c s x = Keccak.theta_c s i := by
  rw [theta_c, lane_eq hs (i := i) (by omega) (by omega),
    lane_eq hs (i := i + 5) (by omega) (by omega), lane_eq hs (i := i + 10) (by omega) (by omega),
    lane_eq hs (i := i + 15) (by omega) (by omega), lane_eq hs (i := i + 20) (by omega) (by omega),
    Keccak.theta_c]

private theorem rotl64_eq (v : BitVec 64) {n : Nat} (hn : n < 64) : rotl64 v n = BitVec.rotateLeft v n := by
  rw [rotl64, Keccak.op_rol_eq v hn, asU_eq (n := n) rfl (by omega),
    asU_eq (n := 64 - n) (by omega) (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem theta_eq {s : List (BitVec 64)} (hs : s.length = 25) : theta s = Keccak.theta s :=
  new_lanes fun i hi => by
    rw [index_eq s rfl (by omega), theta_d, rotl64_eq _ (by omega),
      theta_c_eq hs (i := (i % 5 + 4) % 5) (by omega) (by omega),
      theta_c_eq hs (i := (i % 5 + 1) % 5) (by omega) (by omega), Keccak.theta_d]

private theorem rho_lane_eq (t : Nat) : rho_lane t = Keccak.rho_lane t := by
  induction t with
  | zero => rw [rho_lane]; rfl
  | succ t ih =>
    rw [rho_lane, ite_eq_right (by omega), asNat_eq (n := t) (by omega), ih, Keccak.rho_lane]
    show _ + _ = _
    omega

private theorem rho_offset_within_eq (i n : Nat) :
    rho_offset_within i n = Keccak.rho_offset_within i n := by
  induction n with
  | zero => rw [rho_offset_within]; rfl
  | succ n ih =>
    rw [rho_offset_within, ite_eq_right (by omega), asNat_eq (n := n) (by omega)]
    simp only [rho_lane_eq, ih, Keccak.rho_offset_within, Int.natCast_inj]

private theorem rho_eq {s : List (BitVec 64)} (hs : s.length = 25) : rho s = Keccak.rho s :=
  new_lanes fun i hi => by
    rw [index_eq s rfl (by omega), rho_offset, rho_offset_within_eq, ← Keccak.rho_offset,
      rotl64_eq _ (Keccak.rho_offset_lt i hi)]

private theorem pi_eq {s : List (BitVec 64)} (hs : s.length = 25) : pi s = Keccak.pi s :=
  new_lanes fun i hi =>
    index_eq s (by rw [pi_source, Keccak.pi_source]; omega) (by rw [Keccak.pi_source]; omega)

private theorem chi_eq {s : List (BitVec 64)} (hs : s.length = 25) : chi s = Keccak.chi s :=
  new_lanes fun i hi => by
    rw [index_eq s rfl (by omega),
      lane_eq hs (i := (i % 5 + 1) % 5 + 5 * (i / 5)) (by omega) (by omega),
      lane_eq hs (i := (i % 5 + 2) % 5 + 5 * (i / 5)) (by omega) (by omega)]

omit [Unspecified] in
private theorem low_bit : ∀ r : BitVec 8, (r &&& 1#8 = 1#8 ↔ r.getLsbD 0) ∧
    (r >>> 7 &&& 1#8 = 1#8 ↔ r.getLsbD 7) := by
  decide

private theorem rc_register_eq (n : Nat) : rc_register n = Keccak.rc_register n := by
  induction n with
  | zero => rw [rc_register]; rfl
  | succ n ih =>
    rw [rc_register, ite_eq_right (by omega), asNat_eq (n := n) (by omega), ih, Keccak.rc_register]
    simp only [(low_bit _).2]
    rfl

private theorem rc_bit_eq {x : Int} {t : Nat} (h : x = t) (z : BitVec 64) :
    rc_bit x z = Keccak.rc_bit t z.toNat := by
  simp only [rc_bit, rc, asNat_eq (x := x % 255) (n := t % 255) (by omega), rc_register_eq,
    (low_bit _).1, Keccak.rc_bit, Keccak.rc]
  rfl

private theorem round_constant_eq (ir : Nat) : round_constant ir = Keccak.round_constant ir := by
  rw [round_constant, rc_bit_eq (t := 7 * ir) (by omega), rc_bit_eq (t := 7 * ir + 1) (by omega),
    rc_bit_eq (t := 7 * ir + 2) (by omega), rc_bit_eq (t := 7 * ir + 3) (by omega),
    rc_bit_eq (t := 7 * ir + 4) (by omega), rc_bit_eq (t := 7 * ir + 5) (by omega),
    rc_bit_eq (t := 7 * ir + 6) (by omega)]
  rfl

private theorem keccak_round_eq {s : List (BitVec 64)} (hs : s.length = 25) (ir : Nat) :
    keccak_round s ir = Keccak.keccak_round s ir := by
  rw [keccak_round, theta_eq hs, rho_eq (s := Keccak.theta s) (Keccak.length_lanes _),
    pi_eq (s := Keccak.rho _) (Keccak.length_lanes _),
    chi_eq (s := Keccak.pi _) (Keccak.length_lanes _), iota, round_constant_eq,
    index_eq _ (x := 0) (i := 0) rfl (by rw [Keccak.chi, Keccak.length_lanes]; omega)]
  rfl

private theorem keccak_rounds_eq {s : List (BitVec 64)} (hs : s.length = 25) (n : Nat) :
    keccak_rounds s n = Keccak.keccak n s := by
  induction n with
  | zero => rw [keccak_rounds]; rfl
  | succ n ih =>
    have hn : ((n + 1 : Nat) : Int) - 1 = n := by omega
    rw [keccak_rounds, ite_eq_right (by omega), asNat_eq hn, hn, ih,
      keccak_round_eq (Keccak.length_keccak hs n), Keccak.keccak]

theorem keccak_p_eq {s : List (BitVec 64)} (hs : s.length = 25) :
    keccak_p s = Keccak.keccak_f s := by
  rw [← Frodo.lanes_nth (Frodo.length_keccak_f s)]
  refine new_lanes fun i hi => ?_
  rw [keccak_p_lane, keccak_f1600, keccak_rounds_eq hs, ← Keccak.keccak_f_eq,
    index_eq _ rfl (by rw [Frodo.length_keccak_f]; exact hi)]

omit [Unspecified] in
private theorem length_iter_p {s : List (BitVec 64)} (hs : s.length = 25) :
    ∀ k, (Frodo.iter_p s k).length = 25
  | 0 => hs
  | _ + 1 => Frodo.length_keccak_f _

theorem iter_p_eq {s : List (BitVec 64)} (hs : s.length = 25) (k : Nat) :
    iter_p s k = Frodo.iter_p s k := by
  induction k with
  | zero => rw [iter_p]; rfl
  | succ k ih =>
    rw [iter_p, ite_eq_right (by omega), asNat_eq (n := k) (by omega), ih,
      keccak_p_eq (length_iter_p hs k), Frodo.iter_p]

/-! ## Bytes of the state -/

private theorem asU_byte (b : BitVec 8) : asU 64 (b.toNat : Int) = b.setWidth 64 := by
  rw [asU_eq rfl (Nat.lt_trans b.isLt (by decide)), BitVec.ofNat_toNat]

private theorem le64_at_eq (b : List (BitVec 8)) {x : Int} {i : Nat} (h : x = i)
    (hi : i + 8 ≤ b.length) : le64_at b x = Frodo.le64_at b i := by
  simp only [le64_at, asU_byte]
  rw [index_eq b h (by omega), index_eq b (i := i + 1) (by omega) (by omega),
    index_eq b (i := i + 2) (by omega) (by omega), index_eq b (i := i + 3) (by omega) (by omega),
    index_eq b (i := i + 4) (by omega) (by omega), index_eq b (i := i + 5) (by omega) (by omega),
    index_eq b (i := i + 6) (by omega) (by omega), index_eq b (i := i + 7) (by omega) (by omega),
    Frodo.le64_at]

theorem lanes_eq {b : List (BitVec 8)} (hb : 200 ≤ b.length) : lanes b = Frodo.lanes_of b :=
  new_lanes (f := fun l => le64_at b (8 * l)) fun l hl => le64_at_eq b (by omega) (by omega)

theorem group_eq (s : List (BitVec 64)) {x : Int} {u : Nat} (hx : x = u)
    (hu : 25 * u + 25 ≤ s.length) : group s x = Frodo.group s u := by
  have h : LANES.toNat = 25 := rfl
  rw [group, h]
  exact subrange_eq s (by omega) (by omega) (by omega) hu

private theorem state_byte_eq {s : List (BitVec 64)} (hs : s.length = 25) {x : Int} {j : Nat}
    (h : x = j) (hj : j < 200) : state_byte s x = Frodo.state_byte s j := by
  have hlt (v : BitVec 64) : (v &&& 0xff#64).toNat < 2 ^ 8 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  rw [state_byte, asU_eq rfl (hlt _), BitVec.ofNat_toNat, byte_shift,
    asU_eq (n := 8 * (j % 8)) (by omega) (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), index_eq s (i := j / 8) (by omega) (by omega)]
  rfl

private theorem state_bytes_eq {s : List (BitVec 64)} (hs : s.length = 25) {n : Nat}
    (hn : n ≤ 200) : state_bytes s n = Frodo.state_bytes s n :=
  new_eq fun j hj => state_byte_eq hs rfl (by omega)

theorem squeezed_eq {s : List (BitVec 64)} (hs : s.length = 25) {rate : Nat} (h0 : 0 < rate)
    (hr : rate ≤ 200) (len : Nat) : squeezed s rate len = Frodo.squeezed s rate len :=
  new_eq fun t _ => by
    rw [div_eq h0, mod_eq h0, asNat_eq (x := _ + 1) (n := t / rate + 1) rfl, iter_p_eq hs,
      state_byte_eq (length_iter_p hs _) rfl (Nat.lt_of_lt_of_le (Nat.mod_lt t h0) hr)]

/-! ## The sponge -/

private theorem xor_block_eq {s : List (BitVec 64)} (hs : s.length = 25) (p : List (BitVec 8)) :
    xor_block s p = Frodo.xor_block s p :=
  new_lanes fun l hl => by
    rw [index_eq s rfl (by omega), Seq.len]
    by_cases h : 8 * l + 8 ≤ p.length
    · rw [ite_eq_left h, ite_eq_left (by omega), le64_at_eq p (i := 8 * l) (by omega) h]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem absorb_blocks_eq {s : List (BitVec 64)} (hs : s.length = 25) (p : List (BitVec 8))
    (r : Nat) : absorb_blocks s p r = Frodo.absorb_blocks s p r := by
  induction hn : p.length using Nat.strongRecOn generalizing s p with
  | _ n ih =>
    rw [absorb_blocks, Frodo.absorb_blocks_eq, Seq.len]
    split
    · rfl
    · have ht : Seq.take p r = p.take r :=
        subrange_eq p (i := 0) rfl rfl (by omega) (by omega)
      have hd : Seq.skip p r = p.drop r := by
        rw [Seq.skip, Seq.len, subrange_eq p rfl rfl (by omega) (Nat.le_refl _), Frodo.subrange,
          List.take_length]
      rw [ht, hd, xor_block_eq hs,
        keccak_p_eq (s := Frodo.xor_block _ _) (Keccak.length_lanes _)]
      exact ih _ (by rw [List.length_drop]; omega) (Frodo.length_keccak_f _) _ rfl

omit [Unspecified] in
private theorem length_absorb_steps (r : Nat) : ∀ (k : Nat) {s : List (BitVec 64)} (p),
    s.length = 25 → (Frodo.absorb_steps r k s p).length = 25
  | 0, _, _, hs => hs
  | k + 1, _, _, _ => length_absorb_steps r k _ (Frodo.length_keccak_f _)

private theorem squeeze_eq {r : Nat} (h0 : 0 < r) (hr : r ≤ 200) (outlen : Nat)
    {s : List (BitVec 64)} (hs : s.length = 25) :
    squeeze s r outlen = Frodo.squeeze s r outlen := by
  induction outlen using Nat.strongRecOn generalizing s with
  | _ n ih =>
    rw [squeeze, Frodo.squeeze_eq]
    split
    · exact state_bytes_eq hs (by omega)
    · rw [state_bytes_eq hs hr, asNat_eq (n := n - r) (by omega), keccak_p_eq hs,
        ih _ (by omega) (Frodo.length_keccak_f _), Seq.add]

private theorem pad_eq (m : List (BitVec 8)) {r : Nat} (h0 : 0 < r) (ds : BitVec 8) :
    pad m r ds = Frodo.pad m r ds := by
  have hlt : m.length % r < r := Nat.mod_lt _ h0
  simp only [pad, Frodo.pad, Seq.add, Seq.len, mod_eq h0]
  rw [asNat_eq (n := r - m.length % r) (by omega)]
  refine congrArg _ (new_eq fun i hi => ?_)
  have h1 : ((i : Int) = 0) = (i = 0) := by simp
  have h2 : ((i : Int) = r - (m.length % r : Nat) - 1) = (i = r - m.length % r - 1) :=
    propext (by omega)
  simp only [h1, h2]
  rfl

theorem sponge_eq (m : List (BitVec 8)) {r : Nat} (h0 : 0 < r) (hr : r ≤ 200) (ds : BitVec 8)
    (outlen : Nat) : sponge m r ds outlen = Frodo.sponge m r ds outlen := by
  have hz : zero_lanes = Frodo.zero_lanes := new_lanes fun _ _ => rfl
  have hl : Frodo.zero_lanes.length = 25 := Keccak.length_lanes _
  rw [sponge, hz, pad_eq m h0, absorb_blocks_eq hl,
    squeeze_eq h0 hr _ (s := Frodo.absorb_blocks _ _ _) (length_absorb_steps _ _ _ hl)]
  rfl

theorem shake128_eq (m : List (BitVec 8)) (outlen : Nat) :
    shake128 m outlen = Frodo.shake128 m outlen :=
  (sponge_eq m (by decide) (by decide) ..).trans (Frodo.shake128_eq ..).symm

theorem row_input_eq (seed : List (BitVec 8)) {x : Int} {i : Nat} (hx : x = i) (hi : i < 65536) :
    row_input seed x = Frodo.row_input seed i := by
  rw [row_input, asU_eq (n := i % 256) (by omega) (by omega),
    asU_eq (n := i / 256) (by omega) (by omega)]
  rfl

theorem permuted_iff (before after : List (BitVec 64)) :
    permuted before after ↔ Frodo.permuted before after := by
  rw [permuted, Frodo.permuted, forall_range]
  refine and_congr_right fun hlen => forall₂_congr fun u hu => ?_
  simp only [Seq.len] at hlen hu
  rw [group_eq after rfl (by omega), group_eq before rfl (by omega),
    keccak_p_eq (s := Frodo.group _ _) (Frodo.length_subrange (by omega))]

end FrodoAsm.Verus
