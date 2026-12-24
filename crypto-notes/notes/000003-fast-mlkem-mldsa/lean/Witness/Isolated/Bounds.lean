import Witness.Claims.Signer
/-! # The strings on which the reasons to fail in ML-DSA depend -/
namespace PQ.Isolated.Bounds
open Spec Spec.Keccak Spec.Dsa Math.Dsa PQ.Dsa Tells

def ones : State := List.replicate 25 (-1)
def bytes (x : Byte) (n : Nat) : Bytes := List.replicate n x

/-- A function on states that tells the strings below apart by single lanes of the state after their last block.
For the matrix (SHAKE128, under 160 bytes) it gives zeros if the first eight bytes are zero, and otherwise bytes 255, which the sampler refuses.
For SHAKE256 it gives bytes 0x55, except zeros for the seed of the masks when rnd begins with eight bytes 255, for the masks from a seed of zeros,
and for strings of 72 bytes after blocks of zeros. Lane 24 keeps `ones` and `blank` fixed. -/
@[reducible] def split : Perm := rounds (fun a =>
  if a.getD 24 0 = -1 ∨ a.getD 20 0 = 0x8000000000000000 ∧ a.getD 0 0 ≠ 0 then ones
  else if a.getD 20 0 = 0x8000000000000000 ∨ a.getD 24 0 = 1 ∨ a.getD 4 0 = -1 ∨ a.getD 9 0 = 0x555555555555554a ∨
    a.getD 0 0 = 0 ∧ a.getD 16 0 = 0x8000000000000000 then blank else fives) fun a => by
    repeat' split
    all_goals rfl

attribute [local instance] split

theorem stays {h : Hash} {a : State} (e : absorb h.1 (pad h.1 h.2.1 h.2.2) = a) (k : permute a = a) : h.states = fun _ => a := funext fun n => by
  rw [Hash.states, e]
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, ih, k]

theorem gives : Gives 2560 :=
  ⟨fun r hr s hs => stays ((by decide +kernel : ∀ r < 4, ∀ s < 4,
      absorb 168 (pad 168 0x1f (zeros 32 ++ integerToBytes s 1 ++ integerToBytes r 1)) = blank) r hr s hs) (by decide +kernel),
    fun m hm => stays ((by decide +kernel : ∀ m ∈ [part (key 2560) 32 32 ++ zeros 32 ++ zeros 64, zeros 64 ++ zeros 768, bytes55 32, []],
      absorb 136 (pad 136 0x1f m) = fives) m hm) (by decide +kernel), by decide +kernel⟩

theorem spot : 2560 ∈ spots := by decide

/-- The matrix cannot be sampled from a string that begins with bytes 0xaa. -/
theorem short {x : Bytes} (h : part x 0 32 = bytes 0xaa 32) : ¬FullA mldsa44 (part x 0 32) := fun f => by
  have := f 0 (by decide) 0 (by decide)
  have e := stays (h := (168, 0x1f, bytes 0xaa 32 ++ integerToBytes 0 1 ++ integerToBytes 0 1)) (a := ones) (by decide +kernel) (by decide +kernel)
  rw [h, show shake128 _ = fun i => byte ones (i % 168) from funext fun i => congrArg (byte · _) (congrFun e _)] at this
  revert this; decide +kernel

/-- The round function does not read the lane that holds the counter. -/
theorem counted (a b : Byte) : absorb 136 (pad 136 0x1f (zeros 64 ++ [a, b])) = blank := by
  let B (a b : Byte) := zeros 64 ++ [a, b] ++ [0x1f] ++ List.replicate 68 0 ++ [0x80]
  have p : pad 136 0x1f (zeros 64 ++ [a, b]) = B a b := by simp only [pad, zeros, List.length_append, List.length_replicate]; rfl
  have n : (B a b).length = 136 := by simp only [B, zeros, List.length_append, List.length_replicate]; rfl
  have l (i) (h : i ≠ 8) : (List.zipWith (· ^^^ ·) zero (lanes (B a b))).getD i 0 = (List.zipWith (· ^^^ ·) zero (lanes (B 0 0))).getD i 0 := by
    have : ((B a b).drop (8 * i)).take 8 = ((B 0 0).drop (8 * i)).take 8 := List.ext_getElem? fun j => by
      simp only [B, zeros, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      split_ifs <;> first | rfl | omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, lanes, List.getElem?_map]
    by_cases c : i < 25
    · simp only [List.getElem?_range c, Option.map_some, this]
    · simp only [List.getElem?_eq_none (l := List.range 25) (by simpa using c), Option.map_none]
  rw [p, absorb, n, show List.range (136 / 136) = [0] from rfl, List.foldl_cons, List.foldl_nil, Nat.mul_zero, List.drop_zero,
    List.take_of_length_le n.le, absorbBlock, permute_rounds, l 0 (by decide), l 4 (by decide), l 9 (by decide), l 16 (by decide), l 20 (by decide),
    l 24 (by decide)]
  decide +kernel

/-- A seed of zeros gives masks of zeros. -/
theorem masked (κ) : H (zeros 64 ++ integerToBytes κ 2) 576 = zeros 576 := by
  have e := stays (h := (136, 0x1f, zeros 64 ++ integerToBytes κ 2)) (a := blank) (counted ..) (by decide +kernel)
  rw [H, shake256Take, show shake256 _ = fun i => byte blank (i % 136) from funext fun i => congrArg (byte · _) (congrFun e _)]
  decide +kernel

/-- Under masks of zeros, y is γ₁ and z is out of range in every attempt. -/
theorem rejected {x} (h : H x 64 = zeros 64) : ∀ m < 1024, attempt mldsa44 (skDecode mldsa44 (key 2560)) nil (zeros 64) (H x 64) (m * mldsa44.l) = some none := by
  intro m hm
  obtain ⟨a, -⟩ := attempted spot gives
  have ball := sampleInBall_eq (P := mldsa44) (ρ := bytes55 32) (n := 272) (by decide) (by decide)
    (by rw [shake_fives (gives.other _ (by simp))]; exact numbers.1)
  have y : expandMask mldsa44 (zeros 64) (m * 4) = (List.range 4).map fun _ => poly fun _ => 131072 :=
    List.map_congr_left fun j _ => poly_ext fun k hk => by
      rw [bitUnpack_at _ _ _ hk, at_poly _ hk, show 32 * (1 + bitlen (mldsa44.γ1 - 1)) = 576 by decide, masked,
        show little (zeros 576) = 0 by decide +kernel]
      simp [digit]; rfl
  let b : Attempt mldsa44 (skDecode mldsa44 (key 2560)) nil (zeros 64) (zeros 64) (m * 4) :=
    { a with
      y _ := poly fun _ => 131072, w _ := 0, os := os, hy := y
      smally j _ k hk := by rw [at_poly _ hk]; decide
      hw := product_nil (by rw [y, List.length_map, List.length_map, List.length_range])
      ball := (congrArg _ (committed gives)).trans ball.1
      count := ball.2.1
      range := ball.2.2.1 }
  rw [h]
  refine b.result.trans (congrArg some (ite_eq_right fun c => ?_))
  have := windowSum_le (b.small1 0 (by decide)) (k := 0) (by decide) b.os b.range
  have z := c.1.2 0 (by decide) 0 (by decide)
  rw [Attempt.z, at_map2 _ _ _ (by decide), show b.y 0 = poly fun _ => 131072 from rfl, at_poly _ (by decide), show mldsa44.γ1 - mldsa44.β = 130994 by decide] at z
  rw [b.count, show mldsa44.τ * mldsa44.η = 78 by decide] at this
  omega

attribute [local irreducible] attempt commitHash FullA FullC InRange expandA

/-- Signing can reach the bound on attempts. -/
theorem gives_up : GivesUp mldsa44 (key 2560) (zeros 64) (bytes 255 32) :=
  ⟨nil, 1024, (matrix_nil spot gives).1, rejected (by decide +kernel), .inl rfl⟩

theorem goes_on {rnd} (h : H (part (key 2560) 32 32 ++ rnd ++ zeros 64) 64 = bytes55 64) : ¬GivesUp mldsa44 (key 2560) (zeros 64) rnd := by
  rw [GivesUp, h]
  rintro ⟨A, n, a, b, c⟩
  cases (matrix_nil spot gives).1.symm.trans a
  cases n with
  | zero => exact c.elim nofun fun c => c (by rw [Nat.zero_mul, (sampled spot gives).1]; exact (sampled spot gives).2)
  | succ n => have := b 0 (by omega); rw [Nat.zero_mul, accepted spot gives] at this; cases this

/-- With other random bytes, the same key and μ leave no reason to give up. -/
theorem other_rnd : ¬GivesUp mldsa44 (key 2560) (zeros 64) (bytes 0xaa 32) := goes_on (by decide +kernel)

/-- The matrix is sampled from the key, not from the random bytes. -/
theorem signs : ¬Refuses mldsa44 (key 2560) (zeros 64) (bytes 0xaa 32) :=
  fun h => h.elim (· (inRange spot)) fun h => h.elim (· (matrix_nil spot gives).2) other_rnd

/-- Nor from the signature. -/
theorem verifies : ¬Returns mldsa44 (some true) (key 2560) (bytes 0xaa 2420) 0 := by
  rintro (h | ⟨-, h | h | h⟩)
  · cases h.1
  · exact h rfl
  · exact h (matrix_nil spot gives).2
  · have e := stays (h := (136, 0x1f, part (bytes 0xaa 2420) 0 32)) (a := fives) (by decide +kernel) (by decide +kernel)
    refine h ?_
    unfold FullC
    rw [show mldsa44.lam / 4 = 32 from rfl, shake_fives e]; exact numbers.2.1

/-- With a key from which the matrix cannot be sampled, both may fail. -/
theorem twins (μ rnd σ) : Refuses mldsa44 (bytes 0xaa 2560) μ rnd ∧ Returns mldsa44 (some true) (bytes 0xaa 1312) σ 0 :=
  ⟨.inr (.inl (short (by decide +kernel))), .inr ⟨rfl, .inr (.inl (short (by decide +kernel)))⟩⟩

end PQ.Isolated.Bounds
