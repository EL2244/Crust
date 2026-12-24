import Rust.Proof.Math.Bits
import Rust.Proof.Math.BitLemmas
import Rust.Proof.Math.Params
import Rust.Proof.Math.Division
import Rust.Proof.Math.Words

/-! The lemmas of the Verus module frodo::math::message. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_bit32 (x : u32) (k : Int)
    (h1 : 0 ≤ k ∧ k < 32) :
    bit32 x k = bit (x.toNat : Int) k := by
  let s : u32 := asU 32 k
  have h2 := shiftRight_eq_div _ x s.toNat
  let y : u32 := x >>> s.toNat
  have h3 : (y &&& 1#32).toNat = y.toNat % 2 := by
    exact and1_32 y
  grind [vd]

theorem lemma_bits_index (o : Seq u8) (j k : Int)
    (h1 : 0 ≤ j ∧ j < (Seq.len o : Int))
    (h2 : 0 ≤ k ∧ k < 8) :
    Seq.len (bits o) = 8 * Seq.len o ∧
    Seq.index (bits o) (8 * j + k) = bit ((Seq.index o j).toNat : Int) k := by
  have h3 : (8 * j + k) / 8 = j ∧ (8 * j + k) % 8 = k := by omega
  refine ⟨?_, ?_⟩
  · grind [bits]
  · grind [bits]

theorem lemma_byte (d : Seq Int) (j : Int) (x : u8)
    (h1 : 0 ≤ j)
    (h2 : 8 * j + 8 ≤ (Seq.len d : Int))
    (h3 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index d (8 * j + k) = bit (x.toNat : Int) k) :
    Seq.index (bytes d) j = x := by
  have h4 := pow2_values
  let f : Int → Int := fun (k : Int) => Seq.index d (8 * j + k) * (pow2 (asNat k) : Int)
  have h6 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → f k = bit (x.toNat : Int) k * (pow2 (asNat k) : Int) := by
    intro k h5
    grind [bytes]
  have h7 := lemma_sum_of_bits (x.toNat : Int) 8 f (by assumption)
  have h8 : Seq.index (bytes d) j = asU 8 (sum 8 f) := by grind [bytes]
  have := x.isLt
  rw [h8, h7, mod_ne (by rw [pow2_eq]; decide), pow2_eq, Int.emod_eq_of_lt (by omega) (by omega), asU8_of_toNat]

theorem lemma_bytes_len (d : Seq Int) :
    Seq.len (bytes d) = Seq.len d / 8 := by
  grind [bytes]

theorem lemma_position (set : ParamSet) (i j k : Int)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8)
    (h3 : 0 ≤ k ∧ k < ((params set).b : Int)) :
    (i * ((params set).n_hat : Int) + j) * ((params set).b : Int) = times_b set (8 * i + j) ∧
    div (times_b set (8 * i + j) + k) ((params set).b : Int) = 8 * i + j ∧
    mod (times_b set (8 * i + j) + k) ((params set).b : Int) = k := by
  let b : Int := ((params set).b : Int)
  let e : Int := 8 * i + j
  have h4 : i * ((params set).n_hat : Int) = 8 * i := by
    have h5 : (params set).n_hat = 8 := by (simp only [vdef] at *; grind)
    grind
  have h6 : e * b = times_b set e := by
    have h7 : b = 2 ∧ times_b set e = 2 * e ∨ b = 3 ∧ times_b set e = 3 * e ∨ b = 4 ∧ times_b set e = 4 * e := by 
      rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> simp [b, hb, times_b, column, hl]
    grind
  have h8 := Div.div_mod_unique (e * b + k) b e k (by grind) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · grind
  · grind
  · grind

theorem lemma_encode_entry (set : ParamSet) (b : Seq Int) (i j val : Int)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8)
    (h3 : 0 ≤ val ∧ val < (pow2 (params set).b : Int))
    (h4 : ∀ (k : Int), 0 ≤ k ∧ k < ((params set).b : Int) → Seq.index b (times_b set (8 * i + j) + k) = bit val k) :
    Seq.index (Seq.index (encode (params set) b) i) j = column set.level (8192 * val) (8192 * val) (4096 * val) := by
  let p : Params := params set
  have h5 := lemma_params set
  have h6 := lemma_position set i j 0 (by assumption) (by assumption) (by have := params_facts set; omega)
  let f : Int → Int := fun (k : Int) => Seq.index b ((i * (p.n_hat : Int) + j) * (p.b : Int) + k) * (pow2 (asNat k) : Int)
  have h8 : ∀ (k : Int), 0 ≤ k ∧ k < (p.b : Int) → f k = bit val k * (pow2 (asNat k) : Int) := by
    intro k h7
    grind [encode]
  have h9 := lemma_sum_of_bits val p.b f (by assumption)
  have h10 := Div.mod_eq_of_lt ((asNat val : Nat) : Int) ((pow2 p.b : Nat) : Int) (by omega) (by exact_mod_cast (by grind [encode] : (asNat val) < (pow2 p.b)))
  have h11 : Seq.index (Seq.index (encode p b) i) j = ec p (sum p.b f) := by 
    have hh : p.n_hat = 8 := (params_facts set).1
    rw [encode, index_matrix _ _ _ (by omega) (by omega)]
  let qq : Int := q p
  let pb : Int := (pow2 p.b : Int)
  let r : Int := column set.level (8192 * val) (8192 * val) (4096 * val)
  have h12 : val * qq = r * pb + 0 := by
    have h13 : qq = 32768 ∧ pb = 4 ∧ r = 8192 * val ∨ qq = 65536 ∧ pb = 8 ∧ r = 8192 * val ∨ qq = 65536 ∧ pb = 16 ∧ r = 4096 * val := by 
      rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> simp [qq, pb, r, p, hq, hp, column, hl]
    grind
  have h14 := Div.div_mod_unique (val * qq) pb r 0 (by grind) (by omega) (by grind [encode])
  grind [vd, encode]

theorem lemma_decode_len (set : ParamSet) (c : Seq (Seq Int)) :
    (Seq.len (decode (params set) c) : Int) = times_b set 64 := by
  let p : Params := params set
  have h1 : p.b * (p.n_hat * p.n_hat) = 64 * p.b := by
    have h2 : p.n_hat = 8 := by exact (params_facts set).1
    grind
  rw [decode, Seq.len_new, h1]
  rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> simp [p, hb, times_b, column, hl]

theorem lemma_decode_bit (set : ParamSet) (c : Seq (Seq Int)) (i j k : Int)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8)
    (h3 : 0 ≤ k ∧ k < ((params set).b : Int)) :
    Seq.index (decode (params set) c) (times_b set (8 * i + j) + k) = bit (dc (params set) (Seq.index (Seq.index c i) j)) k := by
  have h4 := lemma_decode_len set c
  have h5 := lemma_position set i j k (by assumption) (by assumption) (by assumption)
  have h6 : (8 * i + j) / 8 = i ∧ (8 * i + j) % 8 = j := by omega
  have hh : (params set).n_hat = 8 := (params_facts set).1
  have hr : 0 ≤ times_b set (8 * i + j) + k ∧ times_b set (8 * i + j) + k < times_b set 64 := by
    rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> simp only [times_b, column, hl, hb] at h3 ⊢ <;> omega
  rw [decode, Seq.len_new] at h4
  rw [decode, Seq.index_new _ _ hr.1 (by omega)]
  simp only [h5.2.1, h5.2.2, hh]
  rw [div_ne (by decide), mod_ne (by decide)]
  simp only [Nat.cast_ofNat, h6.1, h6.2]

theorem lemma_round (x qq pb w : Int)
    (h1 : 0 < pb)
    (h2 : 0 < w)
    (h3 : w % 2 = 0)
    (h4 : qq = pb * w) :
    mod (div (2 * (pb * mod x qq) + qq) (2 * qq)) pb = mod (div (x + w / 2) w) pb := by
  have h5 : qq > 0 := by
    have h6 : 0 < pb := by assumption
    have h7 : 0 < w := by assumption
    have h8 : qq = pb * w := by assumption
    nlinarith
  let t : Int := div x qq
  let m : Int := mod x qq
  let h : Int := w / 2
  have h9 := Div.mul_div_add_mod x qq (by omega)
  let a : Int := div (m + h) w
  let r : Int := mod (m + h) w
  have h10 := Div.mul_div_add_mod (m + h) w (by omega)
  have h11 := Div.mod_range (m + h) w (by assumption)
  have h12 : (2 * (pb * m) + qq = a * (2 * qq) + 2 * (pb * r) ∧ 0 ≤ 2 * (pb * r) ∧ 2 * (pb * r) < 2 * qq) := by
    have h13 : m + h = w * a + r := Eq.symm (by assumption)
    have h14 : w = 2 * h := by omega
    have h15 : qq = pb * w := by assumption
    have h16 : 0 ≤ r ∧ r < w := by assumption
    have h17 : 0 < pb := by assumption
    have e : m = w * a + r - h := by omega
    refine ⟨by rw [e, h15, h14]; rw [← h14]; nlinarith, by nlinarith, ?_⟩
    rw [h15]; nlinarith
  have h18 := Div.div_mod_unique (2 * (pb * m) + qq) (2 * qq) a (2 * (pb * r)) (by grind) (by omega) (by omega)
  have h19 : x + h = (pb * t + a) * w + r := by
    have h20 : m + h = w * a + r := Eq.symm (by assumption)
    have h21 : x = qq * t + m := Eq.symm (by assumption)
    have h22 : qq = pb * w := by assumption
    grind
  have h23 := Div.div_mod_unique (x + h) w (pb * t + a) r (by grind) (by omega) (by omega)
  have h24 := Div.mul_add_mod_self_left a pb t (by assumption)
  grind

theorem lemma_dc (set : ParamSet) (x : Int) :
    dc (params set) (mod x (q (params set))) = (match set.level with
    | .N640 => (x + 4096) / 8192 % 4
    | .N976 => (x + 4096) / 8192 % 8
    | .N1344 => (x + 2048) / 4096 % 16 : Int) := by
  let p : Params := params set
  have h1 := lemma_params set
  let m : Int := mod x (q p)
  let pb : Int := (pow2 p.b : Int)
  match h2 : set.level with
  | .N640 =>
    have h3 : m * pb = 4 * m := by
      have h4 : pb = 4 := by grind [vd]
      grind
    have h5 := lemma_round x 32768 4 8192 (by omega) (by omega) (by omega) (by omega)
    grind [vd]
  | .N976 =>
    have h6 : m * pb = 8 * m := by
      have h7 : pb = 8 := by grind [vd]
      grind
    have h8 := lemma_round x 65536 8 8192 (by omega) (by omega) (by omega) (by omega)
    grind [vd]
  | .N1344 =>
    have h9 : m * pb = 16 * m := by
      have h10 : pb = 16 := by grind [vd]
      grind
    have h11 := lemma_round x 65536 16 4096 (by omega) (by omega) (by omega) (by omega)
    grind [vd]

theorem lemma_entry8 (set : ParamSet) (m : Seq u8) (i j : Int)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8) :
    Seq.index (Seq.index (mat (params set) m 8 8) i) j = mod (word m (8 * i + j)) (q (params set)) ∧
    Seq.index (Seq.index (smat m 8 8) i) j = signed_word (word m (8 * i + j)) := by
  refine ⟨?_, ?_⟩
  · grind [vd, mat, smat]
  · grind [vd, mat, smat]

theorem lemma_add_entry (qq v e x : Int)
    (h1 : qq = 32768 ∨ qq = 65536) :
    mod ((v + e + x) % 65536) qq = mod (mod (mod v qq + signed_word e) qq + x) qq := by
  let k : Int := if qq = 32768 then 2 else 1
  let s : Int := signed_word e
  let t : Int := if e < 32768 then 0 else k
  have h2 : (qq * k = 65536 ∧ qq * t = e - s) := by
    have h3 : qq = 32768 ∧ k = 2 ∨ qq = 65536 ∧ k = 1 := by grind
    have h4 : t = 0 ∧ s = e ∨ t = k ∧ s = e - 65536 := by grind [vd]
    grind
  have h5 := Div.mod_mul_mod (v + e + x) qq k (by omega) (by omega)
  have h6 := Div.add_mod_mod s v qq (by omega)
  have h7 := Div.add_mod_mod x (s + v) qq (by omega)
  have h8 := Div.mul_add_mod_self_left (x + (s + v)) qq t (by omega)
  grind

theorem lemma_add_message (set : ParamSet) (c vt e2 u : Seq u8)
    (h1 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → message_added set c vt e2 u i j) :
    mat (params set) c 8 8 = mat_add (params set) (mat_add (params set) (transpose (mat (params set) vt 8 8)) (smat e2 8 8)) (encode (params set) (bits u)) := by
  let p : Params := params set
  have hc := lemma_mat p c 8 8
  have hv := lemma_mat p vt 8 8
  have ht := lemma_transpose (mat p vt 8 8) 8 8 (by omega) hv.1
  have hi := lemma_mat_add p (transpose (mat p vt 8 8)) (smat e2 8 8) 8 8 (by omega) ht.1
  have hr := lemma_mat_add p (mat_add p (transpose (mat p vt 8 8)) (smat e2 8 8)) (encode p (bits u)) 8 8 (by omega) hi.1
  refine lemma_matrix_eq _ _ 8 8 hc.1 hr.1 fun i j h => ?_
  have h12 : message_added set c vt e2 u i j := h1 i j (by omega)
  have h18 := lemma_add_entry (q p) (word vt (8 * j + i)) (word e2 (8 * i + j))
    (Seq.index (Seq.index (encode p (bits u)) i) j) (q_cases set)
  rw [hr.2.2.1 i j h, hi.2.2.1 i j h, ht.2 i j h, hc.2 i j h, hv.2 j i (by omega), (lemma_smat e2 8 8).2 i j h,
    show i * ((8 : Nat) : Int) + j = 8 * i + j by omega, show j * ((8 : Nat) : Int) + i = 8 * j + i by omega, h12, h18]

theorem lemma_sub_entry (qq a b : Int)
    (h1 : qq = 32768 ∨ qq = 65536) :
    mod (mod a qq - mod b qq) qq = mod (65536 + a - b) qq := by
  let k : Int := if qq = 32768 then 2 else 1
  have h2 : qq * k = 65536 := by
    have h3 : qq = 32768 ∧ k = 2 ∨ qq = 65536 ∧ k = 1 := by grind
    grind
  have h4 := Div.sub_mod a b qq (by omega)
  have h5 := Div.mul_add_mod_self_left (a - b) qq k (by omega)
  grind

theorem lemma_difference_entry (set : ParamSet) (c m : Seq u8) (i j : Int)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8) :
    Seq.index (Seq.index (mat_sub (params set) (mat (params set) c 8 8) (mat (params set) m 8 8)) i) j = mod (65536 + word c (8 * i + j) - word m (8 * i + j)) (q (params set)) := by
  let p : Params := params set
  have h3 := lemma_params set
  have h4 := lemma_entry8 set c i j (by assumption) (by assumption)
  have h5 := lemma_entry8 set m i j (by assumption) (by assumption)
  let x : Seq (Seq Int) := mat p c 8 8
  have h6 : Seq.len x = 8 ∧ Seq.len (Seq.index x 0) = 8 := by
    grind [vd, mat]
  have h7 := lemma_sub_entry (q p) (word c (8 * i + j)) (word m (8 * i + j)) (by bound_fact)
  grind [vd, mat_sub]

theorem lemma_agree (set : ParamSet) (x y : Seq u8) (i : Int) :
    (message_agree set x y i ↔ Seq.index x (2 * i) = Seq.index y (2 * i) ∧ (if set.level = Level.N640 then Seq.index x (2 * i + 1) &&& 0x7f#8 = Seq.index y (2 * i + 1) &&& 0x7f#8 else Seq.index x (2 * i + 1) = Seq.index y (2 * i + 1))) := by
  have h1 := lemma_params set
  let a : u8 := Seq.index x (2 * i)
  let b : u8 := Seq.index x (2 * i + 1)
  let c : u8 := Seq.index y (2 * i)
  let d : u8 := Seq.index y (2 * i + 1)
  by_cases h2 : set.level = Level.N640
  · have h3 : ((b &&& 0x7f#8).toNat = b.toNat % 128 ∧ (d &&& 0x7f#8).toNat = d.toNat % 128) := by
      exact ⟨and_mask_toNat b 7 _ rfl, and_mask_toNat d 7 _ rfl⟩
    have h4 : ((a.toNat : Int) + 256 * (b.toNat : Int)) % 32768 = (a.toNat : Int) + 256 * ((b.toNat % 128 : Nat) : Int) := by omega
    have h5 : ((c.toNat : Int) + 256 * (d.toNat : Int)) % 32768 = (c.toNat : Int) + 256 * ((d.toNat % 128 : Nat) : Int) := by omega
    have hq : q (params set) = 32768 := by have := params_facts set; grind
    have := a.isLt; have := c.isLt
    rw [message_agree, hq, mod_ne (by decide), mod_ne (by decide), if_pos h2, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
    change (a.toNat + 256 * b.toNat : Int) % 32768 = (c.toNat + 256 * d.toNat : Int) % 32768 ↔
      a.toNat = c.toNat ∧ (b &&& 0x7f#8).toNat = (d &&& 0x7f#8).toNat
    omega
  · have h6 : ((a.toNat : Int) + 256 * (b.toNat : Int)) % 65536 = (a.toNat : Int) + 256 * (b.toNat : Int) := by omega
    have h7 : ((c.toNat : Int) + 256 * (d.toNat : Int)) % 65536 = (c.toNat : Int) + 256 * (d.toNat : Int) := by omega
    have hq : q (params set) = 65536 := by have := params_facts set; grind
    have := a.isLt; have := c.isLt
    rw [message_agree, hq, mod_ne (by decide), mod_ne (by decide), if_neg h2, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
    change (a.toNat + 256 * b.toNat : Int) % 65536 = (c.toNat + 256 * d.toNat : Int) % 65536 ↔
      a.toNat = c.toNat ∧ b.toNat = d.toNat
    omega

theorem lemma_all_agree (set : ParamSet) (x y : Seq u8) :
    all_agree set x y 0 ∧
    (all_agree set x y ((Seq.len x / 2 : Nat) : Int) ↔ (∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len x / 2 : Nat) : Int) → mod (word x i) (q (params set)) = mod (word y i) (q (params set)))) := by
  by_cases h1 : all_agree set x y ((Seq.len x / 2 : Nat) : Int)
  · have h3 : ∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len x / 2 : Nat) : Int) → mod (word x i) (q (params set)) = mod (word y i) (q (params set)) := by
      intro i h2
      have h4 : message_agree set x y i := by grind [all_agree, message_agree]
      assumption
    refine ⟨?_, ?_⟩
    · grind [all_agree, message_agree]
    · grind [all_agree, message_agree]
  · refine ⟨?_, ?_⟩
    · grind [all_agree, message_agree]
    · grind [all_agree, message_agree]

theorem mask4_toNat (x : u64) : (x &&& 0x7fff7fff7fff7fff#64).toNat = x.toNat % 32768 +
    65536 * (x.toNat / 65536 % 32768) + 4294967296 * (x.toNat / 4294967296 % 32768) +
    281474976710656 * (x.toNat / 281474976710656 % 32768) := by
  have e (y : u64) (k : Nat) (h : y >>> k &&& 0xffff#64 = (x >>> k &&& 0x7fff#64) &&& 0xffff#64) :
      y.toNat / 2 ^ k % 65536 = x.toNat / 2 ^ k % 32768 := by
    have := congrArg BitVec.toNat h
    rw [and16_64, and16_64, and15_64, shr_toNat, shr_toNat] at this
    rw [this]; exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have d (y : Nat) (h : y < 2 ^ 64) : y = y / 2 ^ 0 % 65536 + 65536 * (y / 2 ^ 16 % 65536) +
      4294967296 * (y / 2 ^ 32 % 65536) + 281474976710656 * (y / 2 ^ 48 % 65536) := by omega
  have h0 := e (x &&& 0x7fff7fff7fff7fff#64) 0 (by low_bits 16)
  have h1 := e (x &&& 0x7fff7fff7fff7fff#64) 16 (by low_bits 16)
  have h2 := e (x &&& 0x7fff7fff7fff7fff#64) 32 (by low_bits 16)
  have h3 := e (x &&& 0x7fff7fff7fff7fff#64) 48 (by low_bits 16)
  have h := d _ (x &&& 0x7fff7fff7fff7fff#64).isLt
  rw [h0, h1, h2, h3, Nat.pow_zero, Nat.div_one] at h
  exact h

theorem mask4_le64 (m : Seq u8) (a : Int) : (le64_at m a &&& 0x7fff7fff7fff7fff#64).toNat =
    (Seq.index m a).toNat + 256 * ((Seq.index m (a + 1)).toNat % 128) +
      65536 * (Seq.index m (a + 2)).toNat + 16777216 * ((Seq.index m (a + 3)).toNat % 128) +
      4294967296 * (Seq.index m (a + 4)).toNat + 1099511627776 * ((Seq.index m (a + 5)).toNat % 128) +
      281474976710656 * (Seq.index m (a + 6)).toNat + 72057594037927936 * ((Seq.index m (a + 7)).toNat % 128) := by
  have hl := le64_toNat m a
  have := (Seq.index m a).isLt; have := (Seq.index m (a + 1)).isLt; have := (Seq.index m (a + 2)).isLt
  have := (Seq.index m (a + 3)).isLt; have := (Seq.index m (a + 4)).isLt; have := (Seq.index m (a + 5)).isLt
  have := (Seq.index m (a + 6)).isLt; have := (Seq.index m (a + 7)).isLt
  rw [mask4_toNat,
    show (le64_at m a).toNat % 32768 = (Seq.index m a).toNat + 256 * ((Seq.index m (a + 1)).toNat % 128) by omega,
    show (le64_at m a).toNat / 65536 % 32768 =
      (Seq.index m (a + 2)).toNat + 256 * ((Seq.index m (a + 3)).toNat % 128) by omega,
    show (le64_at m a).toNat / 4294967296 % 32768 =
      (Seq.index m (a + 4)).toNat + 256 * ((Seq.index m (a + 5)).toNat % 128) by omega,
    show (le64_at m a).toNat / 281474976710656 % 32768 =
      (Seq.index m (a + 6)).toNat + 256 * ((Seq.index m (a + 7)).toNat % 128) by omega]
  omega

theorem digits_eq {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (ha : a0 < 256 ∧ a1 < 256 ∧ a2 < 256 ∧ a3 < 256 ∧ a4 < 256 ∧ a5 < 256 ∧ a6 < 256)
    (hb : b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ b4 < 256 ∧ b5 < 256 ∧ b6 < 256) :
    a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 + 4294967296 * a4 + 1099511627776 * a5 + 281474976710656 * a6 +
      72057594037927936 * a7 = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 + 1099511627776 * b5 +
      281474976710656 * b6 + 72057594037927936 * b7 ↔
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, _, _, _, _⟩ => by simp only [*]⟩
  obtain rfl : a0 = b0 := by omega
  obtain rfl : a1 = b1 := by omega
  obtain rfl : a2 = b2 := by omega
  obtain rfl : a3 = b3 := by omega
  obtain rfl : a4 = b4 := by omega
  obtain rfl : a5 = b5 := by omega
  obtain rfl : a6 = b6 := by omega
  omega

theorem lemma_lane_difference (set : ParamSet) (x y : Seq u8) (i : Int) (xs ys : Seq u8) (at_ : Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index xs (at_ + k) = Seq.index x (2 * i + k))
    (h2 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index ys (at_ + k) = Seq.index y (2 * i + k)) :
    (((le64_at xs at_ ^^^ le64_at ys at_) &&& in_use set).toNat = 0 ↔ message_agree set x y i ∧ message_agree set x y (i + 1) ∧ message_agree set x y (i + 2) ∧ message_agree set x y (i + 3)) := by
  have h3 := lemma_agree set x y i
  have h4 := lemma_agree set x y (i + 1)
  have h5 := lemma_agree set x y (i + 2)
  have h6 := lemma_agree set x y (i + 3)
  let a0 : u8 := Seq.index xs (at_ + 0)
  let a1 : u8 := Seq.index xs (at_ + 1)
  let a2 : u8 := Seq.index xs (at_ + 2)
  let a3 : u8 := Seq.index xs (at_ + 3)
  let a4 : u8 := Seq.index xs (at_ + 4)
  let a5 : u8 := Seq.index xs (at_ + 5)
  let a6 : u8 := Seq.index xs (at_ + 6)
  let a7 : u8 := Seq.index xs (at_ + 7)
  let b0 : u8 := Seq.index ys (at_ + 0)
  let b1 : u8 := Seq.index ys (at_ + 1)
  let b2 : u8 := Seq.index ys (at_ + 2)
  let b3 : u8 := Seq.index ys (at_ + 3)
  let b4 : u8 := Seq.index ys (at_ + 4)
  let b5 : u8 := Seq.index ys (at_ + 5)
  let b6 : u8 := Seq.index ys (at_ + 6)
  let b7 : u8 := Seq.index ys (at_ + 7)
  let u : u64 := le64_at xs at_
  let v : u64 := le64_at ys at_
  have h7 : ((((u ^^^ v) &&& 0x7fff7fff7fff7fff#64).toNat = 0 ↔ a0 = b0 ∧ a1 &&& 0x7f#8 = b1 &&& 0x7f#8 ∧ a2 = b2 ∧ a3 &&& 0x7f#8 = b3 &&& 0x7f#8 ∧ a4 = b4 ∧ a5 &&& 0x7f#8 = b5 &&& 0x7f#8 ∧ a6 = b6 ∧ a7 &&& 0x7f#8 = b7 &&& 0x7f#8) ∧ (((u ^^^ v) &&& 0xffffffffffffffff#64).toNat = 0 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7)) := by
    have h8 : u = asU 64 (a0.toNat : Int) ||| asU 64 (a1.toNat : Int) <<< 8 ||| asU 64 (a2.toNat : Int) <<< 16 ||| asU 64 (a3.toNat : Int) <<< 24 ||| asU 64 (a4.toNat : Int) <<< 32 ||| asU 64 (a5.toNat : Int) <<< 40 ||| asU 64 (a6.toNat : Int) <<< 48 ||| asU 64 (a7.toNat : Int) <<< 56 := by grind [vd]
    have h9 : v = asU 64 (b0.toNat : Int) ||| asU 64 (b1.toNat : Int) <<< 8 ||| asU 64 (b2.toNat : Int) <<< 16 ||| asU 64 (b3.toNat : Int) <<< 24 ||| asU 64 (b4.toNat : Int) <<< 32 ||| asU 64 (b5.toNat : Int) <<< 40 ||| asU 64 (b6.toNat : Int) <<< 48 ||| asU 64 (b7.toNat : Int) <<< 56 := by grind [vd]
    have e (b : u8) : (b &&& 0x7f#8).toNat = b.toNat % 128 := and_mask_toNat b 7 _ rfl
    have l (b : u8) : b.toNat < 256 := b.isLt
    have l' (b : u8) : b.toNat % 128 < 256 := by omega
    constructor
    · rw [toNat_eq_zero, show ∀ x y z : u64, (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) from fun x y z => by ext; simp [Bool.and_xor_distrib_right], BitVec.xor_eq_zero_iff, ← BitVec.toNat_inj, mask4_le64, mask4_le64,
        digits_eq ⟨l _, l' _, l _, l' _, l _, l' _, l _⟩ ⟨l _, l' _, l _, l' _, l _, l' _, l _⟩]
      simp only [← BitVec.toNat_inj, e, a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, Int.add_zero]
    · rw [show 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, toNat_eq_zero, BitVec.xor_eq_zero_iff,
        ← BitVec.toNat_inj, le64_toNat, le64_toNat,
        digits_eq ⟨l _, l _, l _, l _, l _, l _, l _⟩ ⟨l _, l _, l _, l _, l _, l _, l _⟩]
      simp only [← BitVec.toNat_inj, a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, Int.add_zero]
  have x0 := h1 0 (by omega); have x1 := h1 1 (by omega); have x2 := h1 2 (by omega); have x3 := h1 3 (by omega)
  have x4 := h1 4 (by omega); have x5 := h1 5 (by omega); have x6 := h1 6 (by omega); have x7 := h1 7 (by omega)
  have y0 := h2 0 (by omega); have y1 := h2 1 (by omega); have y2 := h2 2 (by omega); have y3 := h2 3 (by omega)
  have y4 := h2 4 (by omega); have y5 := h2 5 (by omega); have y6 := h2 6 (by omega); have y7 := h2 7 (by omega)
  rw [show 2 * (i + 1) + 1 = 2 * i + 3 by omega, show 2 * (i + 1) = 2 * i + 2 by omega] at h4
  rw [show 2 * (i + 2) + 1 = 2 * i + 5 by omega, show 2 * (i + 2) = 2 * i + 4 by omega] at h5
  rw [show 2 * (i + 3) + 1 = 2 * i + 7 by omega, show 2 * (i + 3) = 2 * i + 6 by omega] at h6
  simp only [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7, x0, x1, x2, x3, x4, x5, x6, x7,
    y0, y1, y2, y3, y4, y5, y6, y7, Int.add_zero (2 * i), u, v] at h7
  rw [h3, h4, h5, h6, in_use]
  cases hl : set.level <;> simp only [column, reduceCtorEq, ↓reduceIte, and_assoc]
  · exact h7.1
  · exact h7.2
  · exact h7.2

theorem lemma_difference_step (set : ParamSet) (x y : Seq u8) (l : Int) (acc : u64)
    (h1 : 0 ≤ l)
    (h2 : (acc &&& in_use set).toNat = 0 ↔ all_agree set x y (4 * l)) :
    (((acc ||| le64_at x (8 * l) ^^^ le64_at y (8 * l)) &&& in_use set).toNat = 0 ↔ all_agree set x y (4 * (l + 1))) := by
  let i : Int := 4 * l
  let d : u64 := le64_at x (8 * l) ^^^ le64_at y (8 * l)
  let mask : u64 := in_use set
  have h3 := lemma_lane_difference set x y i x y (8 * l) (by grind [all_agree]) (by grind [all_agree])
  have h4 : (((acc ||| d) &&& mask).toNat = 0 ↔ (acc &&& mask).toNat = 0 ∧ (d &&& mask).toNat = 0) := by
    simp only [toNat_eq_zero, BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]
  by_cases h5 : (d &&& mask).toNat = 0
  · have h7 : ∀ (k : Int), i ≤ k ∧ k < i + 4 → message_agree set x y k := by
      intro k h6
      have h8 : k = i ∨ k = i + 1 ∨ k = i + 2 ∨ k = i + 3 := by omega
      grind [all_agree]
    grind [all_agree]
  · grind [all_agree]

theorem lemma_same_matrix (set : ParamSet) (x y : Seq u8) (n1 n2 : Nat)
    (h1 : Seq.len x = 2 * (n1 * n2))
    (h2 : Seq.len y = Seq.len x)
    (h3 : Seq.len x % 32 = 0) :
    8 * (Seq.len x / 8) = Seq.len x ∧
    all_agree set x y 0 ∧
    (all_agree set x y (4 * ((Seq.len x / 8 : Nat) : Int)) ↔ mat (params set) x n1 n2 = mat (params set) y n1 n2) := by
  have h4 := lemma_all_agree set x y
  have h5 := lemma_mat_eq set x y n1 n2 (by assumption) (by assumption)
  let len : Int := (Seq.len x : Int)
  let h : Int := (Seq.len x : Int) / 32
  have h6 := Div.div_mod_unique len 8 (4 * h) 0 (by grind) (by omega) (by omega)
  have h7 := Div.div_mod_unique len 2 (16 * h) 0 (by grind) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · omega
  · grind
  · grind

theorem lemma_word_bytes (m : Seq u8) (a : Int) :
    (∀ (j : Int), a ≤ j ∧ j < a + 8 → Seq.index m j = asU 8 ((le64_at m a >>> (asU 64 (8 * (j - a))).toNat &&& 0xff#64).toNat : Int)) := by
  intro j hj
  have hl := le64_toNat m a
  have := (Seq.index m a).isLt; have := (Seq.index m (a + 1)).isLt; have := (Seq.index m (a + 2)).isLt
  have := (Seq.index m (a + 3)).isLt; have := (Seq.index m (a + 4)).isLt; have := (Seq.index m (a + 5)).isLt
  have := (Seq.index m (a + 6)).isLt; have := (Seq.index m (a + 7)).isLt
  obtain ⟨k, rfl, hk⟩ : ∃ k : Nat, j = a + k ∧ k < 8 := ⟨(j - a).toNat, by omega, by omega⟩
  rw [and8_64, shr_toNat, asU64_toNat' _ (8 * k) (by omega) (by omega), ← asU8_of_toNat (Seq.index m (a + k))]
  congr 2
  interval_cases k <;> simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.add_zero] <;> omega

theorem shr_zero_lt (x : u32) (k : Nat) : (asU 64 (x.toNat : Int) >>> k).toNat = 0 ↔ x.toNat < 2 ^ k := by
  have := x.isLt
  rw [shr_toNat, asU64_toNat' _ x.toNat rfl (by omega), Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)]

theorem lemma_append (row val to_ n : u32)
    (h1 : (to_.toNat : Int) + (n.toNat : Int) ≤ 32)
    (h2 : 0 < n.toNat)
    (h3 : (asU 64 (row.toNat : Int) >>> to_.toNat).toNat = 0)
    (h4 : (asU 64 (val.toNat : Int) >>> n.toNat).toNat = 0) :
    (asU 64 ((row ||| val <<< to_.toNat).toNat : Int) >>> (asU 32 ((to_.toNat : Int) + (n.toNat : Int))).toNat).toNat = 0 ∧
    (∀ (s : Int), 0 ≤ s ∧ s < (to_.toNat : Int) → bit32 (row ||| val <<< to_.toNat) s = bit32 row s) ∧
    (∀ (s : Int), (to_.toNat : Int) ≤ s ∧ s < (to_.toNat : Int) + (n.toNat : Int) → bit32 (row ||| val <<< to_.toNat) s = bit32 val (s - (to_.toNat : Int))) := by
  let end_ : u32 := asU 32 ((to_.toNat : Int) + (n.toNat : Int))
  let next : u32 := row ||| val <<< to_.toNat
  have h5 : (asU 64 (next.toNat : Int) >>> end_.toNat).toNat = 0 := by
    have h6 : to_.toNat ≤ 32 := by omega
    have h7 : 0 < n.toNat ∧ n.toNat ≤ 32 := by omega
    have h8 : (end_.toNat : Int) = (to_.toNat : Int) + (n.toNat : Int) := by grind
    have h9 : end_.toNat ≤ 32 := by omega
    have h10 : next = row ||| val <<< to_.toNat := by grind
    have h11 : (asU 64 (row.toNat : Int) >>> to_.toNat).toNat = 0 := by omega
    have h12 : (asU 64 (val.toNat : Int) >>> n.toNat).toNat = 0 := by omega
    rw [shr_zero_lt] at h11 h12 ⊢
    rw [h10, show end_.toNat = to_.toNat + n.toNat by omega, BitVec.toNat_or]
    refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le h11 (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_comm (2 ^ to_.toNat)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.mul_lt_mul_of_pos_right h12 (Nat.two_pow_pos _))
  have h14 : ∀ (s : Int), 0 ≤ s ∧ s < (to_.toNat : Int) → bit32 next s = bit32 row s := by
    intro s h13
    let t : u32 := asU 32 s
    have h15 : next >>> t.toNat &&& 1#32 = row >>> t.toNat &&& 1#32 := by
      have h16 : t.toNat < to_.toNat := by grind
      have h17 : to_.toNat < 32 := by omega
      have h18 : next = row ||| val <<< to_.toNat := by grind
      apply shr_and1_eq
      rw [h18, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]; simp [h16]
    grind [vd]
  have h20 : ∀ (s : Int), (to_.toNat : Int) ≤ s ∧ s < (to_.toNat : Int) + (n.toNat : Int) → bit32 next s = bit32 val (s - (to_.toNat : Int)) := by
    intro s h19
    let t : u32 := asU 32 s
    let k : u32 := asU 32 (s - (to_.toNat : Int))
    have h21 : next >>> t.toNat &&& 1#32 = val >>> k.toNat &&& 1#32 := by
      have h22 : k.toNat < 32 := by grind
      have h23 : to_.toNat < 32 := by omega
      have h24 : t.toNat < 32 := by grind
      have h25 : (t.toNat : Int) = (to_.toNat : Int) + (k.toNat : Int) := by grind
      have h26 : next = row ||| val <<< to_.toNat := by grind
      have h27 : (asU 64 (row.toNat : Int) >>> to_.toNat).toNat = 0 := by omega
      apply shr_and1_eq
      rw [shr_zero_lt] at h27
      rw [h26, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_of_lt row h27 (by omega),
        show t.toNat - to_.toNat = k.toNat by omega]
      simp [h24, show ¬t.toNat < to_.toNat by omega]
    grind [vd]
  refine ⟨?_, ?_, ?_⟩
  · assumption
  · assumption
  · assumption

theorem lemma_field (set : ParamSet) (u : Seq u8) (row : u32) (i j : Int) (from_ mask shift val : u32)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8)
    (h3 : (from_.toNat : Int) = times_b set j)
    (h4 : shift = column set.level 0xd#32 0xd#32 0xc#32)
    (h5 : mask = column set.level 3#32 7#32 0xf#32)
    (h6 : val = row >>> from_.toNat &&& mask)
    (h7 : ∀ (s : Int), 0 ≤ s ∧ s < ((8 * (params set).b : Nat) : Int) → bit32 row s = Seq.index (bits u) (8 * times_b set i + s)) :
    ((val <<< shift.toNat).toNat : Int) = Seq.index (Seq.index (encode (params set) (bits u)) i) j ∧
    (val <<< shift.toNat).toNat < 65536 := by
  have h9 : val.toNat ≤ mask.toNat := by rw [h6, BitVec.toNat_and]; exact Nat.and_le_right
  have hc : (params set).b = 2 ∧ mask.toNat = 3 ∧ pow2 (params set).b = 4 ∧ (∀ x, times_b set x = 2 * x) ∨
      (params set).b = 3 ∧ mask.toNat = 7 ∧ pow2 (params set).b = 8 ∧ (∀ x, times_b set x = 3 * x) ∨
      (params set).b = 4 ∧ mask.toNat = 15 ∧ pow2 (params set).b = 16 ∧ (∀ x, times_b set x = 4 * x) := by
    rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> simp [h5, hb, times_b, column, hl, pow2_eq]
  have h12 : ∀ (k : Int), 0 ≤ k ∧ k < ((params set).b : Int) →
      Seq.index (bits u) (times_b set (8 * i + j) + k) = bit (val.toNat : Int) k := by
    intro k h11
    have hm : mask.toNat = 2 ^ (params set).b - 1 := by rcases hc with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> simp [a, b]
    have hf : from_.toNat + k < 8 * (params set).b ∧ (params set).b ≤ 4 ∧
        times_b set (8 * i + j) = 8 * times_b set i + from_.toNat := by
      rcases hc with ⟨a, -, -, t⟩ | ⟨a, -, -, t⟩ | ⟨a, -, -, t⟩ <;> simp only [t] at h3 ⊢ <;> omega
    have ht := asU32_toNat k (by omega) (by omega)
    have hs := asU32_toNat (from_.toNat + k) (by omega) (by omega)
    rw [← lemma_bit32 val k (by omega), hf.2.2, Int.add_assoc, ← h7 _ (by omega), bit32, bit32]
    congr 2
    apply shr_and1_eq
    rw [h6, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask_bit mask _ hm,
      show (asU 32 (from_.toNat + k)).toNat = from_.toNat + (asU 32 k).toNat by omega]
    simp [show (asU 32 k).toNat < (params set).b by omega]
  have h22 := lemma_encode_entry set (bits u) i j (val.toNat : Int) h1 h2 (by omega) h12
  have h24 : val.toNat ≤ 15 := by omega
  rw [h22, h4, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [h5] at h9
  cases hl : set.level <;> simp only [column, hl, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h9 ⊢ <;> omega

theorem lemma_decoded_field (set : ParamSet) (c m : Seq u8) (i j : Int) (x half shift mask val : u32)
    (h1 : 0 ≤ i ∧ i < 8)
    (h2 : 0 ≤ j ∧ j < 8)
    (h3 : (x.toNat : Int) = 65536 + word c (8 * i + j) - word m (8 * i + j))
    (h4 : shift = column set.level 0xd#32 0xd#32 0xc#32)
    (h5 : mask = column set.level 3#32 7#32 0xf#32)
    (h6 : half = column set.level 0x1000#32 0x1000#32 0x800#32)
    (h7 : val = asU 32 ((x.toNat : Int) + (half.toNat : Int)) >>> shift.toNat &&& mask) :
    (asU 64 (val.toNat : Int) >>> (asU 32 ((params set).b : Int)).toNat).toNat = 0 ∧
    (∀ (k : Int), 0 ≤ k ∧ k < ((params set).b : Int) → bit32 val k = Seq.index (decode (params set) (mat_sub (params set) (mat (params set) c 8 8) (mat (params set) m 8 8))) (times_b set (8 * i + j) + k)) := by
  let p : Params := params set
  let diff : Seq (Seq Int) := mat_sub p (mat p c 8 8) (mat p m 8 8)
  have h8 := lemma_difference_entry set c m i j (by assumption) (by assumption)
  have h9 := lemma_dc set (x.toNat : Int)
  let y : u32 := asU 32 ((x.toNat : Int) + (half.toNat : Int))
  have h10 : ((y >>> 13 &&& 3#32).toNat = y.toNat / 8192 % 4 ∧ (y >>> 13 &&& 7#32).toNat = y.toNat / 8192 % 8 ∧ (y >>> 12 &&& 0xf#32).toNat = y.toNat / 4096 % 16) := by
    rw [and_mask_toNat _ 2 _ rfl, and_mask_toNat _ 3 _ rfl, and_mask_toNat _ 4 _ rfl, shr_toNat, shr_toNat]; omega
  have h11 : (val.toNat : Int) = dc p (Seq.index (Seq.index diff i) j) := by 
    have wc := word_bound c (8 * i + j); have wm := word_bound m (8 * i + j)
    have hh : half.toNat ≤ 4096 := by rw [h6]; cases set.level <;> simp [column]
    have hy : (y.toNat : Int) = x.toNat + half.toNat := asU32_toNat _ (by omega) (by omega)
    have hv : val = y >>> shift.toNat &&& mask := h7
    rw [← h3] at h8
    change _ = dc (params set) (Seq.index (Seq.index (mat_sub (params set) (mat (params set) c 8 8) (mat (params set) m 8 8)) i) j)
    rw [h8, h9, hv, h4, h5]
    rw [h6] at hy
    cases hl : set.level <;> simp only [column, hl, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hy ⊢ <;> omega
  let n : u32 := asU 32 (p.b : Int)
  have h12 : (asU 64 (val.toNat : Int) >>> n.toNat).toNat = 0 := by
    have h13 : val = y >>> shift.toNat &&& mask := by assumption
    have h14 : n.toNat = 2 ∧ mask.toNat = 3 ∨ n.toNat = 3 ∧ mask.toNat = 7 ∨ n.toNat = 4 ∧ mask.toNat = 15 := by grind [vd]
    have : val.toNat ≤ mask.toNat := by rw [h13, BitVec.toNat_and]; exact Nat.and_le_right
    rw [shr_zero_lt]
    rcases h14 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> omega
  have h16 : ∀ (k : Int), 0 ≤ k ∧ k < (p.b : Int) → bit32 val k = Seq.index (decode p diff) (times_b set (8 * i + j) + k) := by
    intro k h15
    have h17 := lemma_bit32 val k (by grind [vd])
    have h18 := lemma_decode_bit set diff i j k (by assumption) (by assumption) (by assumption)
    grind
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

theorem lemma_row_byte (d : Seq Int) (row : u32) (at_ : Int) (t : u32) (byte : u8)
    (h1 : 0 ≤ at_)
    (h2 : t.toNat < 4)
    (h3 : 8 * (at_ + (t.toNat : Int)) + 8 ≤ (Seq.len d : Int))
    (h4 : byte = asU 8 ((row >>> (asU 32 (8 * (t.toNat : Int))).toNat &&& 0xff#32).toNat : Int))
    (h5 : ∀ (s : Int), 8 * (t.toNat : Int) ≤ s ∧ s < 8 * (t.toNat : Int) + 8 → bit32 row s = Seq.index d (8 * at_ + s)) :
    Seq.index (bytes d) (at_ + (t.toNat : Int)) = byte := by
  have h7 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index d (8 * (at_ + (t.toNat : Int)) + k) = bit (byte.toNat : Int) k := by
    intro k h6
    let wide : u32 := asU 32 (byte.toNat : Int)
    let from_ : u32 := asU 32 (8 * (t.toNat : Int))
    let r : u32 := asU 32 k
    let s : u32 := asU 32 (8 * (t.toNat : Int) + k)
    have h8 := lemma_bit32 wide k (by omega)
    have h9 : wide >>> r.toNat &&& 1#32 = row >>> s.toNat &&& 1#32 := by
      have h10 : byte = asU 8 ((row >>> from_.toNat &&& 0xff#32).toNat : Int) := by assumption
      have h11 : wide = asU 32 (byte.toNat : Int) := by grind
      have h12 : r.toNat < 8 := by grind
      have h13 : from_.toNat ≤ 24 := by grind
      have h14 : (s.toNat : Int) = (from_.toNat : Int) + (r.toNat : Int) := by grind
      apply shr_and1_eq
      have hb : byte = (row >>> from_.toNat &&& 0xff#32).setWidth 8 := by
        rw [h10, asU_toNat_eq _ _ (by rw [and8_32]; omega)]
      rw [h11, asU32_u8, hb, show s.toNat = from_.toNat + r.toNat by omega]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask_bit 0xff#32 8 rfl]
      simp [h12, show r.toNat < 32 by omega]
    have h15 : bit32 row (8 * (t.toNat : Int) + k) = Seq.index d (8 * at_ + (8 * (t.toNat : Int) + k)) := by grind
    have hw : wide.toNat = byte.toNat := by
      have := byte.isLt; have := asU32_toNat (byte.toNat : Int) (by omega) (by omega); simp only [wide]; omega
    rw [show 8 * (at_ + (t.toNat : Int)) + k = 8 * at_ + (8 * (t.toNat : Int) + k) by omega, ← h15, ← hw, ← h8]
    exact congrArg (fun z : u32 => (z.toNat : Int)) h9.symm
  have h16 := lemma_byte d (at_ + (t.toNat : Int)) byte (by omega) (by assumption) (by assumption)
  assumption

theorem lemma_value_at (set : ParamSet) (b : Seq Int) (at_ : Int)
    (h1 : ∀ (k : Int), 0 ≤ k ∧ k < ((params set).b : Int) → 0 ≤ Seq.index b (at_ + k) ∧ Seq.index b (at_ + k) ≤ 1) :
    ∃ (val : Int), (0 ≤ val ∧ val < (pow2 (params set).b : Int)) ∧
    (∀ (k : Int), 0 ≤ k ∧ k < ((params set).b : Int) → Seq.index b (at_ + k) = bit val k) := by
  have g (k : Int) (hk : 0 ≤ k ∧ k < (params set).b) := h1 k hk
  rcases (params_facts set).2.2 with ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ | ⟨hl, -, -, hb, -, -, hq, hp⟩ <;> rw [hp] <;> simp only [hb] at g ⊢
  · have := g 0 (by omega); have := g 1 (by omega)
    refine ⟨Seq.index b (at_ + 0) + 2 * Seq.index b (at_ + 1), by omega, fun k hk => ?_⟩
    rw [bit_eq _ _ hk.1]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp only [Int.reduceToNat, Int.reducePow]; omega
  · have := g 0 (by omega); have := g 1 (by omega); have := g 2 (by omega)
    refine ⟨Seq.index b (at_ + 0) + 2 * Seq.index b (at_ + 1) + 4 * Seq.index b (at_ + 2), by omega, fun k hk => ?_⟩
    rw [bit_eq _ _ hk.1]
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals simp only [Int.reduceToNat, Int.reducePow]; omega
  · have := g 0 (by omega); have := g 1 (by omega); have := g 2 (by omega); have := g 3 (by omega)
    refine ⟨Seq.index b (at_ + 0) + 2 * Seq.index b (at_ + 1) + 4 * Seq.index b (at_ + 2) +
      8 * Seq.index b (at_ + 3), by omega, fun k hk => ?_⟩
    rw [bit_eq _ _ hk.1]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals simp only [Int.reduceToNat, Int.reducePow]; omega

end FrodoAsm.Verus.Kem
