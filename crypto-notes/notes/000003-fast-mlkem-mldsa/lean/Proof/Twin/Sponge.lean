import Forms.Keccak
import Proof.Twin.Fips202
/-! # The sponge on lanes and bytes is that of note 000014, for any round function -/
namespace PQ.Twin
open Standards Standards.Fips202 Agree.Keccak
open Spec (take shake128Take shake256Take sha3)
namespace N
export PQ.Spec.Keccak (State lane build theta rho pi chi iota round roundConstants permute permutation sponge pad zero lanes squeeze byte
  toArray ofArray real onLanes)
end N

def view (a : N.State) : Cube := fun x y z => (N.lane a x y).getLsbD z

theorem arr_view (a : N.State) : arr (view a) = N.toArray a :=
  StateArray.ext fun x y z => by rw [get_arr, N.toArray, get_array, view, N.lane, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

theorem lane_build (f) {x y : Nat} (hx : x < 5) (hy : y < 5) : N.lane (N.build f) x y = f x y := by
  have : x + 5 * y < 25 := by omega
  simp [N.lane, N.build, Nat.mod_eq_of_lt, hx, hy, this, Nat.add_mul_div_left, Nat.div_eq_of_lt hx]

theorem lane_bit (X : Vector Bool 64) (i : Nat) (hi : i < 64) : (BitVec.ofNat 64 (natOfBitsLsb X.toList)).getLsbD i = X[i] := by
  have (l : Bits) (i : Nat) : (natOfBitsLsb l).testBit i = l.getD i false := by
    induction l generalizing i with
    | nil => simp [natOfBitsLsb]
    | cons b l ih =>
      rw [show natOfBitsLsb (b :: l) = 2 ^ 1 * natOfBitsLsb l + b.toNat from by simp [natOfBitsLsb]; omega,
        Nat.testBit_two_pow_mul_add _ (by cases b <;> simp)]
      cases i <;> cases b <;> simp [ih]
  rw [BitVec.getLsbD_ofNat, this]; simp [hi]

theorem getD_table (f : Fin 5 → Fin 5 → BitVec 64) (x y : Fin 5) :
    ((List.finRange 5).flatMap fun y => (List.finRange 5).map fun x => f x y).getD (x + 5 * y) 0 = f x y := by
  revert x y; simp only [Fin.forall_fin_succ]; refine ⟨?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem toArray_ofArray (A : StateArray 1600) : N.toArray (N.ofArray A) = A :=
  StateArray.ext fun x y z => by
    rw [N.toArray, get_array, N.ofArray, getD_table]
    exact (lane_bit _ z z.isLt).trans (Vector.getElem_ofFn ..)

theorem ofArray_toArray {a : N.State} (h : a.length = 25) : N.ofArray (N.toArray a) = a := by
  have e (x y : Fin 5) : BitVec.ofNat 64 (natOfBitsLsb (Fips202.Lane (N.toArray a) x y).toList) = a.getD (x + 5 * y) 0 :=
    BitVec.eq_of_getLsbD_eq fun z hz => (lane_bit _ z hz).trans ((Vector.getElem_ofFn ..).trans (get_array ..))
  rw [N.ofArray, funext fun y => congrArg (List.map · _) (funext (e · y))]; clear e
  match a, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem steps (a : N.State) : N.toArray (N.chi (N.pi (N.rho (N.theta a)))) = χ (π (ρ (θ (N.toArray a)))) := by
  have m (a x y) : N.lane a (x % 5) y = N.lane a x y := by simp [N.lane]
  have c (f : Nat → BitVec 64) {x} (h : x < 5) : ((List.range 5).map f).getD x 0 = f x := by simp [h]
  have θ (a) : arr (view (N.theta a)) = θ (arr (view a)) := theta_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp only [view, N.theta, lane_build _ hx hy, c _ hx, c _ (Nat.mod_lt _ (by decide)), BitVec.getLsbD_xor,
      getLsbD_rotateLeft _ (by decide : 1 < 64) hz]; rfl
  have ρ (a) : arr (view (N.rho a)) = ρ (arr (view a)) := rho_eq _ ▸ arr_congr fun x hx y hy z hz => by
    rw [view, N.rho, lane_build _ hx hy]; exact getLsbD_rotateLeft _ (offsets_lt _ (by omega)) hz
  have π (a) : arr (view (N.pi a)) = π (arr (view a)) := pi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp only [view, N.pi, lane_build _ hx hy, pi, m]
  have χ (a) : arr (view (N.chi a)) = χ (arr (view a)) := chi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp [view, N.chi, lane_build _ hx hy, chi, m, hz, -BitVec.getLsbD_eq_getElem]
  rw [← arr_view, ← arr_view, ← θ, ← ρ, ← π, ← χ]

/-- The round of the standard is the round on lanes. -/
theorem real_round (a rc) : @Perm.round N.real a rc = N.round a rc := by
  show (N.ofArray _).modify 0 _ = _
  rw [← steps, ofArray_toArray (by simp [N.chi, N.build]), N.round]
  generalize hb : N.chi _ = b
  match b, show b.length = 25 by simp [← hb, N.chi, N.build] with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

@[csimp] theorem real_eq : @N.real = @N.onLanes := by
  have : @Perm.round N.real = N.round := funext fun a => funext (real_round a)
  unfold N.onLanes; revert this; generalize N.real = p; cases p; rintro rfl; rfl

theorem permute_real (a) : @N.permute N.real a = N.roundConstants.foldl N.round a := by rw [real_eq]; rfl

theorem round_eq (a : N.State) {i : Nat} (hi : i < 24) :
    arr (view (N.round a (.ofNat 64 (constants.getD i 0)))) = Rnd (arr (view a)) i := by
  rw [Rnd, arr_view a, ← steps, ← arr_view (N.chi _), ← iota_eq _ hi]
  refine arr_congr fun x hx y hy z hz => ?_
  simp only [view, N.round, N.iota, lane_build _ hx hy, iota]
  split
  next h => simp [h.1, h.2, hz, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem]
  next => rfl

theorem getElem_view (a : N.State) (i : Nat) (h : i < 1600) :
    (string (view a))[i] = (a.getD (i / 64) 0).getLsbD (i % 64) := by
  rw [getElem_string, view, N.lane]; congr 2; omega

theorem permutation_real : @N.permutation N.real = KECCAK_p 1600 24 := funext fun S => by
  have := (rounds_eq view (fun _ => True) (fun a i => N.round a (.ofNat 64 (constants.getD i 0)))
    (fun a _ _ hi => ⟨trivial, round_eq a hi⟩) (Nat.le_refl 24) (N.ofArray (toStateArray S)) trivial).2
  rw [string_eq, string_eq, arr_view, arr_view, toArray_ofArray, toBitString_toStateArray] at this
  refine Eq.trans ?_ this
  rw [@Spec.Keccak.permutation.eq_1 N.real, permute_real, show N.roundConstants = constants.map (.ofNat 64) by decide, foldl_constants]

variable [Perm]

theorem permute_eq {a : N.State} (h : a.length = 25) : string (view (N.permute a)) = N.permutation (string (view a)) := by
  rw [N.permutation, string_eq, string_eq, toStateArray_toBitString, arr_view, arr_view, ofArray_toArray h]

theorem sponge_eq {r : Nat} (hr : 0 < r ∧ r < 200) {d : Byte} {t : Bits} (h : Suffix d t) (m : Bytes) (n : Nat) :
    take (N.sponge r d m) n =
      (bytesOfBitsLsb (SPONGE N.permutation pad10s1 (8 * r) (bitsOfBytesLsb m ++ t) (8 * n))).toList := by
  refine take_eq _ _ fun i hi j hj => ?_
  have hm := Nat.mod_lt i hr.1
  have len (a) : (N.permute a).length = 25 := by
    rw [N.permute, show N.roundConstants = N.roundConstants.take 23 ++ [0x8000000080008008] by decide,
      List.foldl_append]
    exact PQ.Perm.length ..
  have p : (N.pad r d m).map id = pad r d m := by
    have := Nat.mod_lt m.length hr.1
    rw [List.map_id, N.pad, pad]
    split <;> split <;> first | omega | simp [show r - 1 - m.length % r - 1 = r - m.length % r - 2 by omega]
  have add (a : N.State) (ha : a.length = 25) (X : Bytes) (i) (hi : i < 1600) :
      (string (view (List.zipWith (· ^^^ ·) a (N.lanes X))))[i] =
        ((string (view a))[i] ^^ ((X.map id).getD (i / 8) 0).getLsbD (i % 8)) := by
    have := testBit_natOfBytesLE ((X.drop (8 * (i / 64))).take 8) (i % 64)
    rw [show i % 64 % 8 = i % 8 by omega, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, show 8 * (i / 64) + i % 64 / 8 = i / 8 by omega] at this
    simpa [getElem_view, N.lanes, ha, show i / 64 < 25 by omega, BitVec.getLsbD_ofNat,
      show i % 64 < 64 by omega, show PQ.Spec.Keccak.little = natOfBytesLE from rfl,
      -BitVec.getLsbD_eq_getElem] using this
  have zero : string (view N.zero) = zeros 1600 := by
    ext i hi; simp [getElem_view, N.zero, List.getElem?_replicate, show i / 64 < 25 by omega, -List.reduceReplicate]
  rw [← (Agree.Keccak.sponge_eq hr id (fun a => string (view a)) (·.length = 25) ⟨rfl, zero⟩
    (fun a ha => ⟨len a, permute_eq ha⟩) (fun a ha X _ => ⟨by simp [ha, N.lanes], add a ha X⟩) h m _ p i).2 n hi j hj,
    getElem_view, N.sponge, N.squeeze, N.byte, BitVec.getLsbD_ofNat,
    Nat.testBit_shiftRight, decide_eq_true hj, show (8 * (i % r) + j) / 64 = i % r / 8 by omega,
    show (8 * (i % r) + j) % 64 = 8 * (i % r % 8) + j by omega]
  rfl

theorem shake128Take_eq (m : Bytes) (n : Nat) :
    shake128Take m n = (bytesOfBitsLsb (Functions.SHAKE128 (bitsOfBytesLsb m) (8 * n))).toList :=
  sponge_eq (r := 168) (by decide) (by decide) m n

theorem shake256Take_eq (m : Bytes) (n : Nat) :
    shake256Take m n = (bytesOfBitsLsb (Functions.SHAKE256 (bitsOfBytesLsb m) (8 * n))).toList :=
  sponge_eq (r := 136) (by decide) (by decide) m n

theorem sha3_eq (m : Bytes) :
    sha3 32 m = (bytesOfBitsLsb (n := 32) (Functions.SHA3_256 (bitsOfBytesLsb m))).toList ∧
    sha3 64 m = (bytesOfBitsLsb (n := 64) (Functions.SHA3_512 (bitsOfBytesLsb m))).toList :=
  ⟨sponge_eq (by decide) (by decide) m _, sponge_eq (by decide) (by decide) m _⟩

omit [Perm] in
theorem functions_real : @Spec.functions N.real = Functions.text := by
  simp only [Spec.functions, Spec.keccak, permutation_real]; rfl

end PQ.Twin
