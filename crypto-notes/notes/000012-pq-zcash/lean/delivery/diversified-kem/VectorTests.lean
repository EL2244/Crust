/- The packing, the decoder and the narrow sampler on test vectors of the prototype. -/
import Vector
import Pack
import Sampler
import SharpSlack
namespace DiversifiedKem.Vector

theorem ct_fields : (∀ k : Fin 4, ∀ i : Fin 256, unpack 11 ct.testBit (4 * i + k) = dig (2 ^ 11) u (4 * i + k)) ∧
    (∀ i : Fin 256, unpack 5 (fun n => ct.testBit (8 * 1408 + n)) i = dig (2 ^ 5) v i) ∧
    BitVec.ofNat 128 (unpack 128 (fun n => ct.testBit (8 * 1568 + n)) 0) = .ofNat 128 d ^^^ .ofNat 128 mask := by
  decide +kernel

/-- Enc gives the 1,584 bytes of the vector's ciphertext -/
theorem ciphertext {O : Ora Rq} {dk : W} (ad : W) (cx : Option W)
    (h : Returns O dk (.ofNat 128 d) (coins coq O dk (.ofNat 128 d) seed ad)) (hM : O.M seed ad = .ofNat 128 mask) :
    ∀ n, n < 8 * 1584 → ser (Enc coq O (Addr coq O dk (.ofNat 128 d)) seed ad cx).1 n = ct.testBit n := by
  obtain ⟨-, hu, hv⟩ := bytes ad cx h
  have hx : (Enc coq O (Addr coq O dk (.ofNat 128 d)) seed ad cx).1.x = .ofNat 128 d ^^^ O.M seed ad := rfl
  rw [bytes_iff]
  generalize (Enc coq O (Addr coq O dk (.ofNat 128 d)) seed ad cx).1 = c at hu hv hx
  obtain ⟨a, b, x⟩ := c
  simp only [parse, Ct.mk.injEq, ct_fields.1, ct_fields.2.1, ct_fields.2.2]
  exact ⟨funext fun k => funext (hu k), funext hv, hM ▸ hx⟩

/-- the input of the line "decode m": small moduli give many zeros and ties -/
def input (m i : ℕ) : ℤ := ((i ^ 3 / 11 + i / 3) * (if m > 2000 then 9973 else 1) % m : ℕ) - (m / 2 : ℕ)
/-- packs a pair of dec's outputs into one number for decN, which evaluates the output of each level once: bits in places 0 to 255, the word from place 256 -/
def both (r : (ℕ → Bool) × (ℕ → Bool)) : ℕ := Nat.ofBits fun j : Fin 512 => if j.1 < 256 then r.1 j else r.2 (j - 256)
def decN : ℕ → (ℕ → ℤ) → ℕ
  | 0, L => both (dec 0 L)
  | k + 1, L => force (decN k (down (len k) L)) fun c =>
    force (Nat.ofBits fun i : Fin (len k) => gDec (len k) L (fun i => c.testBit (256 + i)) i) fun g =>
      both (fun j => if pos k ≤ j ∧ j < pos k + len k - 1 then g.testBit (j - pos k) else c.testBit j,
        step (len k) (fun i => c.testBit (256 + i)) g.testBit)
theorem argmin_congr {y z : ℕ → ℤ} : ∀ m, (∀ i, i ≤ m → y i = z i) → argmin y m = argmin z m
  | 0, _ => rfl
  | m + 1, h => by
    have e := argmin_congr m fun i hi => h i (by omega)
    have := (argmin_spec z m).1
    simp only [argmin, e, h (m + 1) le_rfl, h (argmin z m) (by omega)]
theorem gDec_congr {n : ℕ} (L : ℕ → ℤ) {w w' : ℕ → Bool} (h : ∀ i, i < n → w i = w' i) (i : ℕ) (hi : i < n) :
    gDec n L w i = gDec n L w' i := by
  have x := xr_congr (f := fun i => decide (L (n + i) + sg (w i) (L i) < 0)) (g := fun i => decide (L (n + i) + sg (w' i) (L i) < 0))
    n fun i hi => by simp only [h i hi]
  have a := argmin_congr (y := fun i => L (n + i) + sg (w i) (L i)) (z := fun i => L (n + i) + sg (w' i) (L i))
    (n - 1) fun i hi => by simp only [h i (by omega)]
  simp only [gDec, x, a, h i hi]
theorem both_lo (r) (j : ℕ) (h : j < 256) : (both r).testBit j = r.1 j := by
  rw [both, Nat.testBit_ofBits_lt _ _ (by omega)]; exact if_pos h
theorem both_hi (r) (i : ℕ) (h : i < 256) : (both r).testBit (256 + i) = r.2 i := by
  rw [both, Nat.testBit_ofBits_lt _ _ (by omega)]
  simp only [show ¬ 256 + i < 256 by omega, if_false, Nat.add_sub_cancel_left]
theorem decN_eq : ∀ (k : ℕ) (L : ℕ → ℤ), len k ≤ 256 → (∀ j, j < 256 → (decN k L).testBit j = (dec k L).1 j) ∧
    ∀ i, i < len k → (decN k L).testBit (256 + i) = (dec k L).2 i
  | 0, L, h => ⟨both_lo _, fun i hi => both_hi _ i (by omega)⟩
  | k + 1, L, h => by
    have hl := len_succ k
    obtain ⟨a, b⟩ := decN_eq k (down (len k) L) (by omega)
    have g : ∀ i, i < len k → (Nat.ofBits fun i : Fin (len k) =>
        gDec (len k) L (fun i => (decN k (down (len k) L)).testBit (256 + i)) i).testBit i
        = gDec (len k) L (dec k (down (len k) L)).2 i := fun i hi => by
      rw [Nat.testBit_ofBits_lt _ _ hi]; exact gDec_congr L b i hi
    have e : (dec (k + 1) L).2 = step (len k) (dec k (down (len k) L)).2 (gDec (len k) L (dec k (down (len k) L)).2) := rfl
    simp only [decN, force_eq]
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · rw [both_lo _ j hj, dec_bits]
      dsimp only
      split_ifs with c
      · exact g _ (by omega)
      · exact a j hj
    · rw [both_hi _ i (by omega), e]
      simp only [step]
      split_ifs with c
      · rw [b i c, g i c]
      · exact g _ (by omega)
theorem decoder : ∀ x ∈ decodes, ∀ j < 256, (dec 6 (input x.1)).1 j = x.2.testBit j := fun x hx j hj => by
  have h : ∀ x ∈ decodes, decN 6 (input x.1) % 2 ^ 256 = x.2 := by decide +kernel
  rw [← (decN_eq 6 _ (by decide)).1 j hj, ← h x hx, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

/-- a run with more than sixteen escapes -/
theorem sampler : (∀ j : Fin 4, ∀ i : Fin 256,
      nar (lim C1) (dig (2 ^ 192) C2) (lim words) (dig (2 ^ 192) spares) j i = cen (lim draws (4 * i + j))) ∧
    16 < ((Finset.range 1024).filter fun i => cnt 32 (lim C1) (lim words i / 2) = 32).card := by decide +kernel

#print axioms ciphertext
#print axioms decoder
#print axioms sampler
end DiversifiedKem.Vector
