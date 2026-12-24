import Model.Sign.Lists
import Fips.Set
/-! The encodings of FIPS 204 at ML-DSA-65, and their forms on lists of numbers. -/
namespace Sig.Encode
export OnLists (w1Encode sigEncode sigC sigZ sigH)

theorem w1Encode_rows (w1 : Nat → Nat → Int) :
    w1Encode w1 = (List.range 6).flatMap (fun i => simpleBitPack 4 (fun j => (w1 i j).toNat)) :=
  (OnLists.w1Encode_eq w1).trans (flatMap_congr' fun _ _ => simpleBitPack_mod 4 _)

theorem w1Encode_congr {a b : Nat → Nat → Int} (h : ∀ i j, i < 6 → j < 256 → a i j = b i j) :
    w1Encode a = w1Encode b := OnLists.w1Encode_congr h

theorem w1Encode_inj {a b : Nat → Nat → Int} (ha : ∀ i j, 0 ≤ a i j ∧ a i j < 16) (hb : ∀ i j, 0 ≤ b i j ∧ b i j < 16)
    (h : w1Encode a = w1Encode b) : ∀ i j, i < 6 → j < 256 → a i j = b i j := by
  intro i j hi hj
  have rd : ∀ a : Nat → Nat → Int, simpleBitUnpack 4 (((w1Encode a ++ []).drop (i * 128)).take 128) j
      = (a i j).toNat % 16 := by
    intro a
    rw [w1Encode_rows, block_of_flatMap (List.range 6) _ 128 (fun _ => length_simpleBitPack 4 _) [] i (by simpa using hi),
      List.getElem_range, simpleBitUnpack_pack _ _ _ hj]
  have e1 := rd a
  have e2 := rd b
  rw [h, e2] at e1
  have := ha i j; have := hb i j
  omega

/-- Algorithm 20, outer loop over the first n rows: after each row, y[ω + i] ← Index. -/
def packRows (h : Nat → Nat → Bool) : Nat → Bytes × Nat
  | 0 => (List.replicate 61 0, 0)
  | i + 1 => let st := packRow (h i) (packRows h i); (st.1.set (55 + i) st.2, st.2)
def hintBitPack (h : Nat → Nat → Bool) : Bytes := (packRows h 6).1

/-- The number of ones of h. -/
@[irreducible] def weight (h : Nat → Nat → Bool) : Nat := Standards.Fips204.ones (OnLists.rows 6 h)
theorem weight_eq (h : Nat → Nat → Bool) : weight h = weightTo h 6 := by
  rw [weight]; exact (OnLists.ones_rows h).trans (sum_ones h 6)

theorem ones_le {h : Nat → Nat → Bool} (hw : weight h ≤ 55) : Standards.Fips204.ones (OnLists.rows 6 h) ≤ 55 := by
  rwa [weight] at hw

theorem sigEncode_rows {ct : Bytes} (hc : ct.length = 48) (hb : IsBytes ct) (z : Nat → Nat → Int) {h : Nat → Nat → Bool}
    (hw : weight h ≤ 55) :
    sigEncode ct z h = ct ++ ((List.range 5).flatMap (fun i => bitPack 20 524288 (z i)) ++ hintBitPack h) := by
  have b := (rows_bytes (y := packRows h) rfl (fun _ => rfl) Standards.Fips204.k).2 (Nat.lt_of_le_of_lt (weight_eq h ▸ hw) (by decide))
  rw [OnLists.sigEncode_eq hc hb z (ones_le hw), OnLists.hintBitPack_eq h _ (packRows h) rfl fun _ => rfl,
    ← OnLists.nats_bytes_mod, OnLists.nats_bytes b]
  rfl

theorem length_sigEncode (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (hw : weight h ≤ 55) : (sigEncode ct z h).length = 3309 := OnLists.length_sigEncode ct z (ones_le hw)

theorem sig_roundtrip (ct : Bytes) (z : Nat → Nat → Int) (h : Nat → Nat → Bool) (hc : ct.length = 48) (hb : IsBytes ct)
    (hw : weight h ≤ 55) :
    sigC (sigEncode ct z h) = ct ∧
    (∀ i j, i < 5 → j < 256 → (sigZ (sigEncode ct z h) i j = z i j ↔ (-524288 < z i j ∧ z i j ≤ 524288))) ∧
    ∃ h', sigH (sigEncode ct z h) = some h' ∧ ∀ i j, i < 6 → j < 256 → h' i j = h i j :=
  OnLists.sig_roundtrip hc hb z (ones_le hw)

theorem sig_canonical (σ : Bytes) (hl : σ.length = 3309) (hσ : IsBytes σ) (h : Nat → Nat → Bool)
    (e : sigH σ = some h) : sigEncode (sigC σ) (sigZ σ) h = σ := OnLists.sig_canonical hl hσ e

theorem sigEncode_congr (ct : Bytes) {z z' : Nat → Nat → Int} {h h' : Nat → Nat → Bool}
    (ez : ∀ l j, l < 5 → j < 256 → z l j = z' l j) (eh : ∀ i j, i < 6 → j < 256 → h i j = h' i j) :
    sigEncode ct z h = sigEncode ct z' h' := OnLists.sigEncode_congr ct ez eh

theorem sigC_take {σ : Bytes} (l : 48 ≤ σ.length) (b : IsBytes (σ.take 48)) : sigC σ = σ.take 48 := OnLists.sigC_take l b

theorem sigC_congr {σ σ' : Bytes} (h : σ.take 48 = σ'.take 48) : sigC σ = sigC σ' := by
  rw [OnLists.sigC_eq, OnLists.sigC_eq, OnLists.fit_congr (n := Standards.Fips204.lam / 4) h]

theorem sigZ_eq (σ : Bytes) {i j : Nat} (hi : i < 5) (hj : j < 256) :
    sigZ σ i j = bitUnpack 20 524288 (((σ.drop 48).drop (i * 640)).take 640) j := OnLists.sigZ_eq σ hi hj

theorem sigZ_range (σ : Bytes) (i j : Nat) : -524288 < sigZ σ i j ∧ sigZ σ i j ≤ 524288 := by
  by_cases h : i < 5 ∧ j < 256
  · have := simpleBitUnpack_lt 20 (((σ.drop 48).drop (i * 640)).take 640) j
    rw [sigZ_eq σ h.1 h.2, bitUnpack]; omega
  · rw [OnLists.sigZ, OnLists.cell_out _ _ h]; decide

end Sig.Encode
