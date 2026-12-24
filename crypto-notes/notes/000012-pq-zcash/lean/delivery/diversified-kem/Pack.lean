/- c = Pack_11(u) || Pack_5(v) || x as a bit string: comparing fields is comparing bits. -/
import Joint
set_option linter.deprecated false
namespace DiversifiedKem

/-- Pack_B writes values in order at B bits each, little-endian -/
def pack (B : ℕ) (a : ℕ → ℕ) (n : ℕ) : Bool := (a (n / B)).testBit (n % B)
def unpack (B : ℕ) (s : ℕ → Bool) (j : ℕ) : ℕ := Nat.ofBits (fun t : Fin B => s (B * j + t))
theorem pack_unpack (B : ℕ) (hB : 0 < B) (s : ℕ → Bool) (n : ℕ) : pack B (unpack B s) n = s n := by
  unfold pack unpack
  rw [Nat.testBit_ofBits_lt _ _ (Nat.mod_lt n hB)]
  exact congrArg s (Nat.div_add_mod n B)
theorem unpack_of (B : ℕ) (s : ℕ → Bool) (j v : ℕ) (hv : v < 2 ^ B)
    (h : ∀ t, t < B → s (B * j + t) = v.testBit t) : unpack B s j = v := by
  apply Nat.eq_of_testBit_eq; intro t
  unfold unpack
  by_cases e : t < B
  · rw [Nat.testBit_ofBits_lt _ _ e]; exact h t e
  · rw [Nat.testBit_ofBits_ge _ _ (by omega)]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- value 4i + j of a list of 1024 is coefficient i of entry j -/
def flat (u : Fin 4 → P) (m : ℕ) : ℕ := (u (Fin.ofNat 4 m) (Fin.ofNat 256 (m / 4))).toNat
def ser (c : Ct) (n : ℕ) : Bool :=
  if n < 8 * 1408 then pack 11 (flat c.u) n
  else if n < 8 * 1568 then pack 5 (fun i => (c.v (Fin.ofNat 256 i)).toNat) (n - 8 * 1408)
  else c.x.getLsbD (n - 8 * 1568)
def parse (s : ℕ → Bool) : Ct :=
  ⟨fun k i => unpack 11 s (4 * i + k), fun i => unpack 5 (fun n => s (8 * 1408 + n)) i,
    BitVec.ofNat 128 (unpack 128 (fun n => s (8 * 1568 + n)) 0)⟩

theorem ser_parse (s : ℕ → Bool) (n : ℕ) (hn : n < 8 * 1584) : ser (parse s) n = s n := by
  unfold ser
  split_ifs with h1 h2
  · rw [← pack_unpack 11 (by omega) s n]
    unfold pack flat parse
    simp only [Int.toNat_natCast, Fin.val_ofNat]
    congr 2; omega
  · have := pack_unpack 5 (by omega) (fun n => s (8 * 1408 + n)) (n - 8 * 1408)
    rw [show 8 * 1408 + (n - 8 * 1408) = n by omega] at this
    rw [← this]
    unfold pack parse
    simp only [Int.toNat_natCast, Fin.val_ofNat]
    congr 2; omega
  · simp only [parse, BitVec.getLsbD_ofNat, unpack]
    rw [Nat.testBit_ofBits_lt _ _ (by omega), decide_eq_true (by omega), Bool.true_and]
    exact congrArg s (by simp only; omega)

theorem parse_of (c : Ct) (hu : ∀ k i, 0 ≤ c.u k i ∧ c.u k i < 2 ^ 11)
    (hv : ∀ i, 0 ≤ c.v i ∧ c.v i < 32) (s : ℕ → Bool) (h : ∀ n, n < 8 * 1584 → ser c n = s n) :
    parse s = c := by
  obtain ⟨u, v, x⟩ := c
  simp only [parse, Ct.mk.injEq] at hu hv ⊢
  refine ⟨?_, ?_, ?_⟩
  · funext k i
    have := hu k i; have hi := i.2; have hk := k.2
    rw [unpack_of 11 s _ (u k i).toNat (by omega) (fun t ht => ?_)]
    · omega
    · rw [← h _ (by omega)]
      unfold ser; rw [if_pos (by omega)]
      unfold pack flat
      have e1 : Fin.ofNat 4 ((11 * (4 * i + k) + t) / 11) = k := Fin.ext (by rw [Fin.val_ofNat]; omega)
      have e2 : Fin.ofNat 256 ((11 * (4 * i + k) + t) / 11 / 4) = i := Fin.ext (by rw [Fin.val_ofNat]; omega)
      rw [e1, e2]; congr 1; omega
  · funext i
    have := hv i; have hi := i.2
    rw [unpack_of 5 _ _ (v i).toNat (by omega) (fun t ht => ?_)]
    · omega
    · rw [← h _ (by omega)]
      unfold ser; rw [if_neg (by omega), if_pos (by omega)]
      unfold pack
      have e2 : Fin.ofNat 256 ((8 * 1408 + (5 * i + t) - 8 * 1408) / 5) = i :=
        Fin.ext (by rw [Fin.val_ofNat]; omega)
      simp only [e2]; exact congrArg _ (by omega)
  · rw [unpack_of 128 _ 0 x.toNat x.isLt (fun t ht => ?_)]
    · simp
    · rw [← h _ (by omega)]
      unfold ser; rw [if_neg (by omega), if_neg (by omega)]
      exact congrArg x.toNat.testBit (by omega)

/-- "Enc gives c" on the 1584 bytes is the field comparison that Dec makes on the parsed string -/
theorem bytes_iff {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq)) (O : Ora R) (a : Address)
    (mu : Seed) (ad : W) (cx : Option W) (s : ℕ → Bool) :
    (∀ n, n < 8 * 1584 → ser (Enc co O a mu ad cx).1 n = s n) ↔ (Enc co O a mu ad cx).1 = parse s :=
  ⟨fun h => (parse_of _ (ranges co O 0 0 a mu ad cx).2.1 (ranges co O 0 0 a mu ad cx).2.2 s h).symm,
    fun h n hn => by rw [h, ser_parse s n hn]⟩

/-- on bytes: parsing the serialised ciphertext of any encryption gives it back -/
theorem parse_ser {R : Type} [CommRing R] (co : R ≃+ (Fin 256 → Zq)) (O : Ora R) (a : Address)
    (mu : Seed) (ad : W) (cx : Option W) :
    parse (ser (Enc co O a mu ad cx).1) = (Enc co O a mu ad cx).1 :=
  ((bytes_iff co O a mu ad cx _).mp (fun _ _ => rfl)).symm

#print axioms bytes_iff
#print axioms parse_ser
end DiversifiedKem
