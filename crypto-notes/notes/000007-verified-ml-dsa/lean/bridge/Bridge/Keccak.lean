import Bridge.Base
import Lang.MachineFacts
import Sponge.Keccak
import Proof.Twin.Sponge
/-! SHAKE on lanes and bytes as numbers is SHAKE on bit vectors. -/
namespace Bridge
open MlDsa PQ.Spec PQ.Spec.Keccak

def st (a : State) : _root_.Keccak.State := (a.map BitVec.toNat).toArray

theorem getD_st (a : State) (i : Nat) : (st a).getD i 0 = (a.getD i 0).toNat := by
  simp only [st, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases a[i]? <;> rfl
theorem lane_st (a : State) (x y : Nat) : _root_.Keccak.lane (st a) x y = (lane a x y).toNat := getD_st ..
theorem lanes_st {f : Nat → Nat → Nat} {g : Nat → Nat → Lane} (h : ∀ x < 5, ∀ y < 5, f x y = (g x y).toNat) :
    _root_.Keccak.lanes f = st (build g) := by
  refine Array.ext (by simp [_root_.Keccak.lanes, st, build]) fun i h1 _ => ?_
  have : i < 25 := by simpa [_root_.Keccak.lanes] using h1
  simp [_root_.Keccak.lanes, st, build, h (i % 5) (by omega) (i / 5) (by omega)]
theorem rotl_eq (v : Lane) {n : Nat} (h : n < 64) : _root_.Keccak.rotl v.toNat n = (v.rotateLeft n).toNat := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]; rfl
theorem getD_range {α : Type} (f : Nat → α) (d : α) {n i : Nat} (h : i < n) : ((List.range n).map f).getD i d = f i := by simp [h]

theorem theta_st (a : State) : _root_.Keccak.theta (st a) = st (theta a) := by
  unfold _root_.Keccak.theta theta
  refine lanes_st fun x hx y _ => ?_
  have m (x y : Nat) : lane a (x % 5) y = lane a x y := by simp only [lane, Nat.mod_mod]
  rw [getD_range _ _ hx, getD_range _ _ (Nat.mod_lt _ (by decide)), getD_range _ _ (Nat.mod_lt _ (by decide))]
  simp only [lane_st, m, ← BitVec.toNat_xor, rotl_eq _ (show 1 < 64 by decide)]
theorem offsets_eq : ∀ x < 5, ∀ y < 5, _root_.Keccak.lane _root_.Keccak.offsets x y = offsets.getD (x + 5 * y) 0 ∧
    offsets.getD (x + 5 * y) 0 < 64 := by decide +kernel
theorem rho_st (a : State) : _root_.Keccak.rho (st a) = st (rho a) := lanes_st fun x hx y hy => by
  rw [lane_st, (offsets_eq x hx y hy).1, rotl_eq _ (offsets_eq x hx y hy).2]
theorem pi_st (a : State) : _root_.Keccak.pi (st a) = st (pi a) := lanes_st fun _ _ _ _ => lane_st ..
theorem chi_st (a : State) : _root_.Keccak.chi (st a) = st (chi a) := lanes_st fun x _ y _ => by
  rw [BitVec.toNat_xor, BitVec.toNat_and, ← BitVec.xor_allOnes, BitVec.toNat_xor, BitVec.toNat_allOnes, lane_st, lane_st, lane_st]
theorem iota_st (a : State) {i : Nat} {c : Lane} (h : _root_.Keccak.roundConstant i = c.toNat) :
    _root_.Keccak.iota i (st a) = st (iota c a) := lanes_st fun x _ y _ => by
  split <;> simp only [lane_st, h, BitVec.toNat_xor]

theorem f_st (a : State) : _root_.Keccak.f (st a) = st (permute a) := by
  have c : roundConstants = (List.range 24).map (roundConstants.getD · 0) ∧
      ∀ i ∈ List.range 24, _root_.Keccak.roundConstant i = (roundConstants.getD i 0).toNat := by decide +kernel
  rw [PQ.Twin.permute_real, c.1, List.foldl_map, _root_.Keccak.f]
  replace c := c.2
  generalize List.range 24 = l at c
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih _ fun j hj => c j (.tail _ hj), _root_.Keccak.round, theta_st, rho_st, pi_st, chi_st,
      iota_st _ (c i (.head _))]
    rfl

theorem length_permute (a : State) : (permute a).length = 25 := by
  rw [permute, show roundConstants = roundConstants.take 23 ++ [0x8000000080008008] from rfl, List.foldl_append]
  exact PQ.Perm.length ..
theorem byte_st (a : State) (p : Nat) : _root_.Keccak.byte (st a) p = (byte a p).toNat := by
  rw [_root_.Keccak.byte, getD_st]; rfl
theorem lanes_of {a : State} (h : a.length = 25) : Sponge.Lanes (st a) :=
  ⟨by simp [st, h], fun j => by rw [getD_st]; exact BitVec.isLt _⟩

theorem byte_lanes (B : Bytes) {p : Nat} (hp : p < 200) : _root_.Keccak.byte (st (lanes (byt B))) p = B.getD p 0 % 256 := by
  have l := little_lt (((byt B).drop (8 * (p / 8))).take 8)
  have : 2 ^ (8 * (((byt B).drop (8 * (p / 8))).take 8).length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by simp; omega)
  have d := digit_join (c := 8) (l := nat (((byt B).drop (8 * (p / 8))).take 8))
    (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt) (p % 8)
  rw [_root_.Keccak.byte, getD_st, lanes, getD_range _ _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le l this),
    Nat.shiftRight_eq_div_pow, little_eq]
  refine d.trans ?_
  simp only [nat, byt, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, List.getElem?_map,
    if_pos (Nat.mod_lt p (show 0 < 8 by decide)), Nat.div_add_mod]
  cases B[p]? <;> simp

theorem xorBlock_st {a : State} (h : a.length = 25) {B : Bytes} (hB : B.length ≤ 200) :
    _root_.Keccak.xorBlock (st a) B = st (List.zipWith (· ^^^ ·) a (lanes (byt B))) := by
  have l : (lanes (byt B)).length = 25 := by simp [lanes]
  refine Sponge.lanes_ext ((lanes_of h).xorBlock B) (lanes_of (by simp [h, l])) fun p hp => ?_
  rw [Sponge.byte_xorBlock (lanes_of h).1 hB, ← byte_lanes B hp]
  generalize lanes (byt B) = b at l
  have : p / 8 < 25 := by omega
  simp only [_root_.Keccak.byte, getD_st]
  simp [h, l, this, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow (n := 8)]

theorem absorb_st {r : Nat} (hr : r ≤ 200) (n : Nat) (a : State) (h : a.length = 25) (M : Bytes) : _root_.Keccak.absorb r n (st a) M =
    st ((List.range n).foldl (fun a i => absorbBlock a (((byt M).drop (r * i)).take r)) a) := by
  induction n generalizing a M with
  | zero => rfl
  | succ n ih =>
    rw [_root_.Keccak.absorb, xorBlock_st h (by simp; omega), f_st, ih _ (length_permute _), List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map]
    simp only [byt, List.map_take, List.map_drop, List.drop_drop, Nat.mul_succ, Nat.add_comm r, absorbBlock, Nat.mul_zero, List.drop_zero]

theorem pad_eq {r : Nat} (h0 : 0 < r) (M : Bytes) : byt (_root_.Keccak.pad r 0x1F M) = pad r 0x1f (byt M) := by
  have := Nat.mod_lt M.length h0
  simp only [_root_.Keccak.pad_eq h0 (d := 0x1F) (by decide), pad, byt_append, length_byt]
  split
  · rw [if_pos (by omega)]; rfl
  · rw [if_neg (by omega), show r - 1 - M.length % r - 1 = r - M.length % r - 2 by omega]; simp [byt]

theorem sponge_eq {r : Nat} (h0 : 0 < r) (hr : r ≤ 200) (M : Bytes) (p : Nat) :
    _root_.Keccak.sponge r 0x1F M p = (sponge r 0x1f (byt M) p).toNat := by
  have rep (n : Nat) (a : State) : Nat.repeat _root_.Keccak.f n (st a) = st (Nat.repeat permute n a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, ih, f_st, Nat.repeat]
  simp only [_root_.Keccak.sponge, sponge, squeeze, absorb, ← pad_eq h0, length_byt]
  rw [show Array.replicate 25 0 = st zero from rfl, absorb_st hr _ _ rfl, rep, byte_st]

theorem gives_hash {d : Dom} {x : Bytes} {s : Nat → Byte} (h : ∀ p, _root_.Keccak.stream d x p = (s p).toNat) (n : Nat) (y : Bytes) :
    Gives keccakOracle (hash d x n) y ↔ y = nat (take s n) := by
  have all (k : Nat) : ((List.range k).flatMap fun j => (keccakOracle (d, x, j)).bytes) = nat (take s (64 * k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, take, take, List.range_add, List.map_append, nat_append, List.flatMap_singleton]
      congr 1
      refine List.ext_getElem (by simp [Chunk.bytes]) fun i _ _ => ?_
      simp [Chunk.bytes, keccakOracle_eq, nat, h, Nat.mod_eq_of_lt (s _).isLt]
  have e : Lang.stream keccakOracle d x n = nat (take s n) := by
    rw [Lang.stream, all, take_nat, take, take, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  have g := Lang.hash_gives keccakOracle d x n
  rw [e] at g
  exact ⟨fun k => k.unique g, fun k => k ▸ g⟩

theorem hash128 (x : Bytes) (n : Nat) (y : Bytes) :
    Gives keccakOracle (hash .shake128 x n) y ↔ y = nat (take (shake128 (byt x)) n) :=
  gives_hash (d := .shake128) (sponge_eq (r := 168) (by decide) (by decide) x) n y
theorem hash256 (x : Bytes) (n : Nat) (y : Bytes) :
    Gives keccakOracle (hash .shake256 x n) y ↔ y = nat (Dsa.H (byt x) n) :=
  gives_hash (d := .shake256) (sponge_eq (r := 136) (by decide) (by decide) x) n y

end Bridge
