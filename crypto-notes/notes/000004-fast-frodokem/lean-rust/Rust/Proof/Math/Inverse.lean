import Rust.Proof.Math.Facts
import Rust.Proof.Math.Bits
import Rust.Proof.Math.Message
import Rust.Proof.Math.Packing
import Rust.Proof.Math.Params
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::inverse. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_unpack_pack (set : ParamSet) (c : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : over_zq (params set) c n1 n2)
    (h2 : n1 * n2 % 8 = 0) :
    Seq.len (pack (params set) c n1 n2) = (params set).log_q * n1 * n2 / 8 ∧
    unpack (params set) (pack (params set) c n1 n2) n1 n2 = c := by
  have h3 := lemma_unpack_of_pack (params set) c n1 n2 (by assumption) (by assumption)
  refine ⟨?_, ?_⟩
  · omega
  · grind

theorem lemma_pack_unpack (set : ParamSet) (o : Seq u8) (n1 n2 : Nat)
    (h1 : 8 * Seq.len o = (params set).log_q * n1 * n2) :
    over_zq (params set) (unpack (params set) o n1 n2) n1 n2 ∧
    pack (params set) (unpack (params set) o n1 n2) n1 n2 = o := by
  have h2 := lemma_pack_of_unpack (params set) o n1 n2 (by assumption)
  refine ⟨?_, ?_⟩
  · grind
  · grind

theorem lemma_decode_entry (set : ParamSet) (u : Seq u8) (noise : Int) (m : Seq (Seq Int)) (i j k : Int)
    (h1 : (Seq.len u : Int) = times_b set 8)
    (h2 : 0 ≤ i ∧ i < 8)
    (h3 : 0 ≤ j ∧ j < 8)
    (h4 : 0 ≤ k ∧ k < ((params set).b : Int))
    (h5 : in_margin (params set) noise)
    (h6 : Seq.index (Seq.index m i) j = mod (Seq.index (Seq.index (encode (params set) (bits u)) i) j + noise) (q (params set))) :
    Seq.index (decode (params set) m) (times_b set (8 * i + j) + k) = Seq.index (bits u) (times_b set (8 * i + j) + k) := by
  let p : Params := params set
  have hf := facts set p rfl
  let at_ : Int := times_b set (8 * i + j)
  have h7 := lemma_params set
  have h9 : ∀ (r : Int), 0 ≤ r ∧ r < (p.b : Int) → 0 ≤ Seq.index (bits u) (at_ + r) ∧ Seq.index (bits u) (at_ + r) ≤ 1 := by
    intro r h8
    have h10 := lemma_bits_index u ((at_ + r) / 8) ((at_ + r) % 8) (by grind [cut, times_b, column]) (by omega)
    grind [vd]
  obtain ⟨val, h11⟩ := lemma_value_at set (bits u) at_ (by assumption)
  have h12 := lemma_encode_entry set (bits u) i j val (by assumption) (by assumption) (by omega) (by grind)
  let x : Int := Seq.index (Seq.index (encode p (bits u)) i) j + noise
  have h13 := lemma_dc set x
  have h14 := pow2_values
  let w : Int := (pow2 (p.b + 1) : Int)
  let half : Int := column set.level 4096 4096 2048
  let qq : Int := q p
  have h15 : (0 - half ≤ noise ∧ noise < half) := by
    have h16 : 0 - qq ≤ noise * w ∧ noise * w < qq := by assumption
    have h17 : qq = 32768 ∧ w = 8 ∧ half = 4096 ∨ qq = 65536 ∧ w = 16 ∧ half = 4096 ∨ qq = 65536 ∧ w = 32 ∧ half = 2048 := by grind [cut, times_b, column]
    grind
  have h18 : dc p (Seq.index (Seq.index m i) j) = val := by grind [cut, times_b, column]
  have h19 := lemma_decode_bit set m i j k (by assumption) (by assumption) (by assumption)
  have h20 : Seq.index (bits u) (at_ + k) = bit val k := by grind
  grind

theorem lemma_decode_encode (set : ParamSet) (u : Seq u8) (noise : Int → Int → Int) (m : Seq (Seq Int))
    (h1 : Seq.len u = (params set).len_sec / 8)
    (h2 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin (params set) (noise i j))
    (h3 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → Seq.index (Seq.index m i) j = mod (Seq.index (Seq.index (encode (params set) (bits u)) i) j + noise i j) (q (params set))) :
    bytes (decode (params set) m) = u := by
  let p : Params := params set
  have hf := facts set p rfl
  let d : Seq Int := decode p m
  have h4 := lemma_params set
  have h5 := lemma_decode_len set m
  have h6 := lemma_bytes_len d
  have h8 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len u : Int) → Seq.index (bytes d) t = Seq.index u t := by
    intro t h7
    have h10 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index d (8 * t + k) = bit ((Seq.index u t).toNat : Int) k := by
      intro k h9
      have h11 := lemma_bits_index u t k (by assumption) (by assumption)
      let s : Int := 8 * t + k
      let e : Int := column set.level (s / 2) (s / 3) (s / 4)
      let i : Int := e / 8
      let j : Int := e % 8
      have h12 := lemma_decode_entry set u (noise i j) m i j (s - times_b set e) (by clear h2 h3; by_level) (by clear h2 h3; by_level) (by omega) (by clear h2 h3; by_level) (by apply h2; clear h2 h3; by_level) (by apply h3; clear h2 h3; by_level)
      grind
    have h13 := lemma_byte d t (Seq.index u t) (by omega) (by clear h2 h3 h10; by_level) (by assumption)
    assumption
  have h14 : bytes d = u := by exact Seq.ext (by clear h2 h3 h8; by_level) fun t a b => h8 t ⟨a, by clear h2 h3 h8; by_level⟩
  assumption

theorem lemma_off_margin (level : Level) (val noise : Int)
    (h1 : 0 ≤ val ∧ val < column level 4 8 16) :
    (level = Level.N640 ∧ ¬((0 : Int) - 4096 ≤ (noise + 16384) % 32768 - 16384 ∧ (noise + 16384) % 32768 - 16384 < 4096) → (8192 * val + noise + 4096) / 8192 % 4 ≠ val) ∧
    (level = Level.N976 ∧ ¬((0 : Int) - 4096 ≤ (noise + 32768) % 65536 - 32768 ∧ (noise + 32768) % 65536 - 32768 < 4096) → (8192 * val + noise + 4096) / 8192 % 8 ≠ val) ∧
    (level = Level.N1344 ∧ ¬((0 : Int) - 2048 ≤ (noise + 32768) % 65536 - 32768 ∧ (noise + 32768) % 65536 - 32768 < 2048) → (4096 * val + noise + 2048) / 4096 % 16 ≠ val) := by
  let wrap : Int → Int → Int := fun (y b : Int) => if y < 0 then (0 : Int) - 1 else if y < b then 0 else 1
  match h2 : level with
  | .N640 =>
    let t : Int := (noise + 16384) / 32768
    let c : Int := (noise + 16384) % 32768 - 16384
    let e : Int := (c + 4096) / 8192
    let r : Int := (c + 4096) % 8192
    let k : Int := wrap (val + e) 4
    have h3 := Div.div_mod_unique (8192 * val + noise + 4096) 8192 (val + e + 4 * t) r (by grind) (by omega) (by omega)
    have h4 := Div.div_mod_unique (val + e + 4 * t) 4 (t + k) (val + e - 4 * k) (by grind) (by grind [vd]) (by grind [vd])
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  | .N976 =>
    let t : Int := (noise + 32768) / 65536
    let c : Int := (noise + 32768) % 65536 - 32768
    let e : Int := (c + 4096) / 8192
    let r : Int := (c + 4096) % 8192
    let k : Int := wrap (val + e) 8
    have h5 := Div.div_mod_unique (8192 * val + noise + 4096) 8192 (val + e + 8 * t) r (by grind) (by omega) (by omega)
    have h6 := Div.div_mod_unique (val + e + 8 * t) 8 (t + k) (val + e - 8 * k) (by grind) (by grind [vd]) (by grind [vd])
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega
  | .N1344 =>
    let t : Int := (noise + 32768) / 65536
    let c : Int := (noise + 32768) % 65536 - 32768
    let e : Int := (c + 2048) / 4096
    let r : Int := (c + 2048) % 4096
    let k : Int := wrap (val + e) 16
    have h7 := Div.div_mod_unique (4096 * val + noise + 2048) 4096 (val + e + 16 * t) r (by grind) (by omega) (by omega)
    have h8 := Div.div_mod_unique (val + e + 16 * t) 16 (t + k) (val + e - 16 * k) (by grind) (by grind [vd]) (by grind [vd])
    refine ⟨?_, ?_, ?_⟩
    · omega
    · omega
    · omega

theorem lemma_bit_of_bytes (d : Seq Int) (t k : Int)
    (h1 : 0 ≤ t)
    (h2 : 8 * t + 8 ≤ (Seq.len d : Int))
    (h3 : 0 ≤ k ∧ k < 8)
    (h4 : ∀ (s : Int), 0 ≤ s ∧ s < 8 → 0 ≤ Seq.index d (8 * t + s) ∧ Seq.index d (8 * t + s) ≤ 1) :
    bit ((Seq.index (bytes d) t).toNat : Int) k = Seq.index d (8 * t + k) := by
  have h5 := pow2_values
  let b0 : Int := Seq.index d (8 * t + 0)
  let b1 : Int := Seq.index d (8 * t + 1)
  let b2 : Int := Seq.index d (8 * t + 2)
  let b3 : Int := Seq.index d (8 * t + 3)
  let b4 : Int := Seq.index d (8 * t + 4)
  let b5 : Int := Seq.index d (8 * t + 5)
  let b6 : Int := Seq.index d (8 * t + 6)
  let b7 : Int := Seq.index d (8 * t + 7)
  let x : Int := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7
  have h6 : x / 1 % 2 = b0 ∧ x / 2 % 2 = b1 ∧ x / 4 % 2 = b2 ∧ x / 8 % 2 = b3 := by have := h4 0; have := h4 1; have := h4 2; have := h4 3; have := h4 4; have := h4 5; have := h4 6; have := h4 7; omega
  have h7 : x / 16 % 2 = b4 ∧ x / 32 % 2 = b5 ∧ x / 64 % 2 = b6 ∧ x / 128 % 2 = b7 := by grind
  have h9 : ∀ (s : Int), 0 ≤ s ∧ s < 8 → Seq.index d (8 * t + s) = bit ((asU 8 x).toNat : Int) s := by
    intro s h8
    have h10 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    have hx : ((asU 8 x).toNat : Int) = x := asU8_toNat x (by have := h4 0; have := h4 1; have := h4 2; have := h4 3; have := h4 4; have := h4 5; have := h4 6; have := h4 7; omega) (by have := h4 0; have := h4 1; have := h4 2; have := h4 3; have := h4 4; have := h4 5; have := h4 6; have := h4 7; omega)
    rw [hx]
    rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h6.1.symm.trans (bit_of_nat x 0).symm
    · exact h6.2.1.symm.trans (bit_of_nat x 1).symm
    · exact h6.2.2.1.symm.trans (bit_of_nat x 2).symm
    · exact h6.2.2.2.symm.trans (bit_of_nat x 3).symm
    · exact h7.1.symm.trans (bit_of_nat x 4).symm
    · exact h7.2.1.symm.trans (bit_of_nat x 5).symm
    · exact h7.2.2.1.symm.trans (bit_of_nat x 6).symm
    · exact h7.2.2.2.symm.trans (bit_of_nat x 7).symm
  have h11 := lemma_byte d t (asU 8 x) (by assumption) (by assumption) (by assumption)
  grind

theorem lemma_decode_outside_margin (set : ParamSet) (u : Seq u8) (noise : Int) (m : Seq (Seq Int)) (i j : Int)
    (h1 : Seq.len u = (params set).len_sec / 8)
    (h2 : 0 ≤ i ∧ i < 8)
    (h3 : 0 ≤ j ∧ j < 8)
    (h4 : ¬in_margin (params set) (centered (params set) noise))
    (h5 : Seq.index (Seq.index m i) j = mod (Seq.index (Seq.index (encode (params set) (bits u)) i) j + noise) (q (params set))) :
    bytes (decode (params set) m) ≠ u := by
  let p : Params := params set
  have hf := facts set p rfl
  let at_ : Int := times_b set (8 * i + j)
  let d : Seq Int := decode p m
  have h6 := lemma_params set
  have h8 : ∀ (r : Int), 0 ≤ r ∧ r < (p.b : Int) → 0 ≤ Seq.index (bits u) (at_ + r) ∧ Seq.index (bits u) (at_ + r) ≤ 1 := by
    intro r h7
    have h9 := lemma_bits_index u ((at_ + r) / 8) ((at_ + r) % 8) (by grind [cut, times_b, column]) (by omega)
    grind [vd]
  obtain ⟨val, h10⟩ := lemma_value_at set (bits u) at_ (by assumption)
  have h11 := lemma_encode_entry set (bits u) i j val (by assumption) (by assumption) (by omega) (by grind)
  have h12 := lemma_dc set (Seq.index (Seq.index (encode p (bits u)) i) j + noise)
  have h13 := pow2_values
  let w : Int := (pow2 (p.b + 1) : Int)
  let c : Int := centered p noise
  let qq : Int := q p
  let half : Int := column set.level 4096 4096 2048
  have h14 : ¬(0 - half ≤ c ∧ c < half) := by
    have h15 : ¬(0 - qq ≤ c * w ∧ c * w < qq) := by assumption
    have h16 : qq = 32768 ∧ w = 8 ∧ half = 4096 ∨ qq = 65536 ∧ w = 16 ∧ half = 4096 ∨ qq = 65536 ∧ w = 32 ∧ half = 2048 := by grind [cut, times_b, column]
    grind
  let got : Int := dc p (Seq.index (Seq.index m i) j)
  have h17 : got ≠ val ∧ 0 ≤ got ∧ got < (pow2 p.b : Int) := by
    have h18 := lemma_off_margin set.level val noise (by grind [cut, times_b, column])
    simp only [got, h5]
    rcases hf.2.2.2.2.2.2 with ⟨hl, hf'⟩ | ⟨hl, hf'⟩ | ⟨hl, hf'⟩ <;>
      simp +zetaDelta only [h12, h11, hl, column, centered, hf'.2.2.2.1, hf'.2.2.1, pow2_eq, mod_ne, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at h12 h14 h18 ⊢ <;> omega
  by_cases h19 : bytes d = u
  · have h20 := lemma_decode_len set m
    have h22 : ∀ (k : Int), 0 ≤ k ∧ k < (p.b : Int) → bit got k = bit val k := by
      intro k h21
      let t : Int := (at_ + k) / 8
      let r : Int := (at_ + k) % 8
      have h24 : ∀ (s : Int), 0 ≤ s ∧ s < 8 → 0 ≤ Seq.index d (8 * t + s) ∧ Seq.index d (8 * t + s) ≤ 1 := by
        intro s h23
        simp only [d, decode]; rw [Seq.index_new _ _ (by clear h8 h12 h11; by_level) (by rw [hf.1]; clear h8 h12 h11; by_level)]; exact bit_le_one _ _
      have h25 := lemma_bit_of_bytes d t r (by clear h8 h12 h11 h24; by_level) (by clear h8 h12 h11 h24; by_level) (by omega) (by assumption)
      have h26 := lemma_bits_index u t r (by clear h8 h12 h11 h24; by_level) (by omega)
      have h27 := lemma_decode_bit set m i j k (by assumption) (by assumption) (by assumption)
      grind
    let f : Int → Int := fun (k : Int) => bit val k * (pow2 (asNat k) : Int)
    have h28 := lemma_sum_of_bits val p.b f (by grind)
    have h29 := lemma_sum_of_bits got p.b f (by grind)
    have h30 := lemma_sum_of_bits got p.b f fun k hk => by rw [h22 k hk]
    have hp := pow2_pos p.b
    rw [mod_ne (by omega), Int.emod_eq_of_lt h10.1.1 h10.1.2] at h28
    rw [mod_ne (by omega), Int.emod_eq_of_lt h17.2.1 h17.2.2] at h30
    omega
  · assumption

end FrodoAsm.Verus.Kem
