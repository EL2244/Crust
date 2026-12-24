import Sylvanite.Spec.Lemmas.Math.Fips202.IncrementalMore
import Sylvanite.Spec.Hash
import Sylvanite.Spec.Lemmas.Eqns.Spec.Hash
/-!
64-bit word/byte conversion, injectivity of hash query encodings (size-bounded tags and frames, Fiat-Shamir, node and
stream inputs), SHAKE256 output length, splitting into digests.
-/
namespace Sylvanite.Hash
open Fips202

/-! ## Words and bytes -/

theorem getLsbD_bytesOfLane (w : Word) (k z : ℕ) (hk : k < 8) (hz : z < 8) :
    ((bytesOfLane w).getD k 0#8).getLsbD z = w.getLsbD (8 * k + z) := by
  unfold bytesOfLane
  rw [getD_map_range, if_pos hk]
  simp [hz]

theorem laneOfBytes_bytesOfLane (w : Word) : laneOfBytes (bytesOfLane w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_laneOfBytes _ _ hz (length_bytesOfLane w).le,
    getLsbD_bytesOfLane _ _ _ (by omega) (by omega)]
  congr 1; omega

theorem bytesOfLane_laneOfBytes {b : List Byte} (h : b.length = 8) :
    bytesOfLane (laneOfBytes b) = b := by
  apply ext_getD 0#8 (by rw [length_bytesOfLane, h])
  intro k hk
  rw [length_bytesOfLane] at hk
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  rw [getLsbD_bytesOfLane _ _ _ hk hz, getLsbD_laneOfBytes _ _ (by omega) h.le]
  congr 2 <;> omega

theorem bytesOfLane_injective : Function.Injective bytesOfLane :=
  Function.LeftInverse.injective laneOfBytes_bytesOfLane

@[simp] theorem length_bytes (ws : List Word) : (bytes ws).length = 8 * ws.length :=
  length_flatMap_const _ 8 length_bytesOfLane ws

@[simp] theorem bytes_nil : bytes [] = [] := rfl

theorem bytes_cons (w : Word) (ws : List Word) : bytes (w :: ws) = bytesOfLane w ++ bytes ws := rfl

theorem bytes_append (a b : List Word) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.flatMap_append

theorem wordAt_zero (w : Word) (r : List Byte) : wordAt (bytesOfLane w ++ r) 0 = w := by
  simp [wordAt, List.take_left' (length_bytesOfLane w), laneOfBytes_bytesOfLane]

theorem wordAt_succ {a : List Byte} (h : a.length = 8) (r : List Byte) (i : ℕ) :
    wordAt (a ++ r) (i + 1) = wordAt r i := by
  unfold wordAt
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, ← List.drop_drop, List.drop_left' h]

theorem wordAt_bytes (ws : List Word) (i : ℕ) : wordAt (bytes ws) i = ws.getD i 0 := by
  induction ws generalizing i with
  | nil => simp [wordAt, laneOfBytes]
  | cons w ws ih =>
    rw [bytes_cons]
    cases i with
    | zero => exact wordAt_zero ..
    | succ i => rw [wordAt_succ (length_bytesOfLane w), ih]; rfl

/-- The first `n` words of a byte string are its first `8 n` bytes. -/
theorem bytes_wordAt (n : ℕ) (b : List Byte) (h : 8 * n ≤ b.length) :
    bytes (List.ofFn fun i : Fin n => wordAt b i) = b.take (8 * n) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have h8 : (b.take 8).length = 8 := by rw [List.length_take]; omega
    have e : ∀ i, wordAt b (i + 1) = wordAt (b.drop 8) i := fun i => by
      conv_lhs => rw [← List.take_append_drop 8 b]
      exact wordAt_succ h8 ..
    rw [List.ofFn_succ, bytes_cons]
    simp only [Fin.val_succ, e]
    rw [ih _ (by rw [List.length_drop]; omega), show 8 * (n + 1) = 8 + 8 * n by omega,
      List.take_add]
    congr 1
    simpa [wordAt] using bytesOfLane_laneOfBytes h8

theorem bytes_injective : Function.Injective bytes := by
  intro a b h
  apply ext_getD 0
  · have := congrArg List.length h
    simp only [length_bytes] at this
    omega
  · intro i _; rw [← wordAt_bytes, h, wordAt_bytes]

/-! ## Queries -/

theorem hashIn_inj {t t' : Word} {m m' : List Word} (h : hashIn t m = hashIn t' m') :
    t = t' ∧ m = m' := List.cons.inj (bytes_injective h)

theorem digest_append_inj {a a' : Digest} {m m' : List Word}
    (h : List.ofFn a ++ m = List.ofFn a' ++ m') : a = a' ∧ m = m' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨List.ofFn_injective h1, h2⟩

/-- The query of a Fiat-Shamir step fixes the tag, the state and the message. -/
theorem fsIn_inj {t t' : Word} {a a' : Digest} {m m' : List Word}
    (h : hashIn t (List.ofFn a ++ m) = hashIn t' (List.ofFn a' ++ m')) :
    t = t' ∧ a = a' ∧ m = m' :=
  ⟨(hashIn_inj h).1, digest_append_inj (hashIn_inj h).2⟩

/-- The query of a node fixes the tag and both children. -/
theorem nodeIn_inj {t t' : Word} {a a' b b' : Digest}
    (h : hashIn t (List.ofFn a ++ List.ofFn b) = hashIn t' (List.ofFn a' ++ List.ofFn b')) :
    t = t' ∧ a = a' ∧ b = b' :=
  ⟨(fsIn_inj h).1, (fsIn_inj h).2.1, List.ofFn_injective (fsIn_inj h).2.2⟩

theorem streamIn_inj {t t' : Word} {s s' : Digest} {i i' j j' : Word}
    (h : streamIn t s i j = streamIn t' s' i' j') : t = t' ∧ s = s' ∧ i = i' ∧ j = j' := by
  obtain ⟨h1, h2, h3⟩ := fsIn_inj h
  exact ⟨h1, h2, by simpa using h3⟩

theorem ofNat_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem frame_inj {t t' : Word} {f f' : List (List Byte)} (hf : ∀ x ∈ f, x.length < 2 ^ 64)
    (hf' : ∀ x ∈ f', x.length < 2 ^ 64) (h : frame t f = frame t' f') : t = t' ∧ f = f' := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_bytesOfLane])
  refine ⟨bytesOfLane_injective h1, ?_⟩
  clear h h1
  induction f generalizing f' with
  | nil =>
    cases f' with
    | nil => rfl
    | cons y f' =>
      have := congrArg List.length h2
      simp [length_bytesOfLane] at this
      omega
  | cons x f ih =>
    cases f' with
    | nil =>
      have := congrArg List.length h2
      simp [length_bytesOfLane] at this
    | cons y f' =>
      simp only [List.flatMap_cons, List.append_assoc] at h2
      obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [length_bytesOfLane])
      obtain ⟨rfl, h6⟩ := List.append_inj h4
        (ofNat_inj (hf x (by simp)) (hf' y (by simp)) (bytesOfLane_injective h3))
      rw [ih (fun z hz => hf z (by simp [hz])) (fun z hz => hf' z (by simp [hz])) h6]

/-- Every query starts with its tag. -/
theorem wordAt_hashIn (t : Word) (m : List Word) : wordAt (hashIn t m) 0 = t := wordAt_zero ..
theorem wordAt_streamIn (t : Word) (s : Digest) (i j : Word) : wordAt (streamIn t s i j) 0 = t :=
  wordAt_zero ..
theorem tag_inj {d d' i i' : ℕ} (hd : d < 2 ^ 32) (hd' : d' < 2 ^ 32) (hi : i < 2 ^ 32)
    (hi' : i' < 2 ^ 32) (h : tag d i = tag d' i') : d = d' ∧ i = i' := by
  have := ofNat_inj (by omega) (by omega) h
  omega

/-! ## SHAKE256 -/

theorem length_shake256 (m : List Byte) (n : ℕ) : (shake256 m n).length = n := by
  rw [shake256, Vector.length_toList]

theorem bytes_shakeBlock (m : List Byte) : bytes (List.ofFn (shakeBlock m)) = shake256 m 136 := by
  unfold shakeBlock
  rw [bytes_wordAt 17 _ (by rw [length_shake256]), List.take_of_length_le (by rw [length_shake256])]

/-- The form that the kernel evaluates. -/
theorem shakeBlock_lanes : shakeBlock = fun m (i : Fin 17) => wordAt (sponge 136 0x1f#8 m 136) i :=
  funext fun m => funext fun i => by rw [shakeBlock, shake256_eq]

/-! ## Digest strings -/

@[simp] theorem digests_nil : digests [] = [] := rfl

theorem digests_cons (d : Digest) (ws : List Word) :
    digests (List.ofFn d ++ ws) = d :: digests ws := by
  unfold digests
  rw [show (List.ofFn d ++ ws).length / num(digestWords) = ws.length / num(digestWords) + 1 by simp; omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · funext i
    rw [getD_append_lt _ (by simp), getD_of_lt _ (by simp), List.getElem_ofFn]
    simp
  · refine List.map_congr_left fun k _ => ?_
    funext i
    simp only [Function.comp]
    rw [getD_append_ge _ (by simp; omega)]
    congr 1
    simp; omega

theorem digests_flatMap (ds : List Digest) : digests (ds.flatMap List.ofFn) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.flatMap_cons, digests_cons, ih]

end Sylvanite.Hash
