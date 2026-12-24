import Rust.Proof.Math.BitLemmas
import Rust.Proof.Math.Matrix
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Words

/-! The lemmas of the Verus module frodo::math::support. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_excess_start (m : Seq u8) (d : Int) :
    all_within m d 0 ∧
    (0#64 &&& 0x8000800080008000#64).toNat = 0 := by
  have h1 : (0#64 &&& 0x8000800080008000#64).toNat = 0 := by
    grind
  refine ⟨?_, ?_⟩
  · grind [all_within]
  · assumption

/-- Four 16-bit lanes. -/
def lanes4 (a b c d : u16) : u64 := d ++ c ++ b ++ a

theorem lanes4_toNat (a b c d : u16) :
    (lanes4 a b c d).toNat = a.toNat + b.toNat * 65536 + c.toNat * 4294967296 + d.toNat * 281474976710656 := by
  simp only [lanes4, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt c.isLt, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt a.isLt]
  simp only [Nat.shiftLeft_eq]; omega

theorem lanes4_and (a b c d e f g h : u16) :
    lanes4 a b c d &&& lanes4 e f g h = lanes4 (a &&& e) (b &&& f) (c &&& g) (d &&& h) := by
  simp only [lanes4]; rw [BitVec.and_append, BitVec.and_append, BitVec.and_append]
theorem lanes4_or (a b c d e f g h : u16) :
    lanes4 a b c d ||| lanes4 e f g h = lanes4 (a ||| e) (b ||| f) (c ||| g) (d ||| h) := by
  simp only [lanes4]; rw [BitVec.or_append, BitVec.or_append, BitVec.or_append]
theorem lanes4_xor (a b c d e f g h : u16) :
    lanes4 a b c d ^^^ lanes4 e f g h = lanes4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  simp only [lanes4]; rw [BitVec.xor_append, BitVec.xor_append, BitVec.xor_append]
theorem lanes4_not (a b c d : u16) : ~~~lanes4 a b c d = lanes4 (~~~a) (~~~b) (~~~c) (~~~d) := by
  simp only [lanes4]; rw [BitVec.not_append, BitVec.not_append, BitVec.not_append]
theorem lanes4_add (a b c d e f g h : u16) (h1 : a.toNat + e.toNat < 65536) (h2 : b.toNat + f.toNat < 65536)
    (h3 : c.toNat + g.toNat < 65536) (h4 : d.toNat + h.toNat < 65536) :
    lanes4 a b c d + lanes4 e f g h = lanes4 (a + e) (b + f) (c + g) (d + h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, lanes4_toNat]; omega

theorem lanes4_eq (a b c d : u16) :
    asU 64 (a.toNat : Int) ||| asU 64 (b.toNat : Int) <<< 16 ||| asU 64 (c.toNat : Int) <<< 32 |||
      asU 64 (d.toNat : Int) <<< 48 = lanes4 a b c d := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
  apply BitVec.eq_of_toNat_eq
  rw [asU_toNat_eq _ a (by omega), asU_toNat_eq _ b (by omega), asU_toNat_eq _ c (by omega),
    asU_toNat_eq _ d (by omega), lanes4_toNat]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := c.toNat) (by omega), Nat.mod_eq_of_lt (a := d.toNat) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat <<< 16) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := c.toNat <<< 32) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.mod_eq_of_lt (a := d.toNat <<< 48) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm a.toNat, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.or_comm _ (c.toNat <<< 32), ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm _ (d.toNat <<< 48), ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]; omega

theorem low15_toNat (w : u16) : (w &&& 0x7fff#16).toNat = w.toNat % 32768 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 15

theorem sign_zero (y : u16) : (y &&& 0x8000#16).toNat = 0 ↔ y.msb = false := by
  have : 0x8000#16 = BitVec.twoPow 16 15 := by decide
  rw [this, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  cases y.getLsbD 15 <;> simp

theorem flip_toNat (e : u16) (h : e.toNat ≤ 12) : (0x7fff#16 ^^^ e).toNat = 32767 - e.toNat := by
  have : ∀ k : Fin 13, (0x7fff#16 ^^^ BitVec.ofNat 16 k).toNat = 32767 - k := by decide
  have := this ⟨e.toNat, by omega⟩
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem lane_outside (w e : u16) (h : e.toNat ≤ 12) :
    ((((w &&& 0x7fff#16) + (0x7fff#16 ^^^ e)) &&& ~~~w ||| w &&& ~~~((w &&& 0x7fff#16) + e)) &&& 0x8000#16).toNat = 0 ↔
      within (w.toNat : Int) (e.toNat : Int) := by
  have h1 := low15_toNat w; have h2 := flip_toNat e h; have hw := w.isLt
  rw [sign_zero]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_add, h1, h2, within]
  simp
  omega

theorem support_lemma_outside (x d : u64) (e w0 w1 w2 w3 : u16)
    (h1 : e.toNat ≤ 12)
    (h2 : d = asU 64 (e.toNat : Int) ||| asU 64 (e.toNat : Int) <<< 16 ||| asU 64 (e.toNat : Int) <<< 32 ||| asU 64 (e.toNat : Int) <<< 48)
    (h3 : x = asU 64 (w0.toNat : Int) ||| asU 64 (w1.toNat : Int) <<< 16 ||| asU 64 (w2.toNat : Int) <<< 32 ||| asU 64 (w3.toNat : Int) <<< 48) :
    ((outside x d &&& 0x8000800080008000#64).toNat = 0 ↔ within (w0.toNat : Int) (e.toNat : Int) ∧ within (w1.toNat : Int) (e.toNat : Int) ∧ within (w2.toNat : Int) (e.toNat : Int) ∧ within (w3.toNat : Int) (e.toNat : Int)) := by
  rw [lanes4_eq] at h2 h3
  have m1 : 0x8000800080008000#64 = lanes4 0x8000#16 0x8000#16 0x8000#16 0x8000#16 := by decide
  have m2 : ~~~0x8000800080008000#64 = lanes4 0x7fff#16 0x7fff#16 0x7fff#16 0x7fff#16 := by decide
  have f := flip_toNat e h1
  have l0 := low15_toNat w0; have l1 := low15_toNat w1; have l2 := low15_toNat w2; have l3 := low15_toNat w3
  simp only [outside, h2, h3, m2]
  rw [m1, lanes4_and, lanes4_xor, lanes4_add _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega),
    lanes4_add _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp only [lanes4_not, lanes4_and, lanes4_or, lanes4_toNat, ← lane_outside _ _ h1]
  omega

theorem lemma_excess_step (set : ParamSet) (m : Seq u8) (l : Int) (acc : u64)
    (h1 : 0 ≤ l)
    (h2 : (acc &&& 0x8000800080008000#64).toNat = 0 ↔ all_within m ((params set).d : Int) (4 * l)) :
    (((acc ||| outside (le64_at m (8 * l)) (four set)) &&& 0x8000800080008000#64).toNat = 0 ↔ all_within m ((params set).d : Int) (4 * (l + 1))) := by
  have hw : ∀ k : Int, ((asU 16 (word m k)).toNat : Int) = word m k := fun k =>
    asU_toNat 16 _ (word_bound m k).1 (word_bound m k).2
  have hd : (params set).d ≤ 12 ∧ ((asU 16 ((params set).d : Int)).toNat : Int) = (params set).d ∧
      four set = lanes4 (asU 16 (params set).d) (asU 16 (params set).d) (asU 16 (params set).d) (asU 16 (params set).d) := by
    have k : ∀ n : Nat, n < 100 → asU 16 (n : Int) = BitVec.ofNat 16 n := fun n h => by
      rw [asU, if_pos ⟨by omega, by omega⟩]; rfl
    simp only [four, params]; cases set.level <;> simp only [column] <;> rw [k _ (by decide)] <;> decide
  have hx : le64_at m (8 * l) = lanes4 (asU 16 (word m (4 * l))) (asU 16 (word m (4 * l + 1)))
      (asU 16 (word m (4 * l + 2))) (asU 16 (word m (4 * l + 3))) := by
    apply BitVec.eq_of_toNat_eq
    have a0 := hw (4 * l); have a1 := hw (4 * l + 1); have a2 := hw (4 * l + 2); have a3 := hw (4 * l + 3)
    rw [lanes4_toNat, le64_toNat]
    generalize (asU 16 (word m (4 * l))).toNat = x0 at *
    generalize (asU 16 (word m (4 * l + 1))).toNat = x1 at *
    generalize (asU 16 (word m (4 * l + 2))).toNat = x2 at *
    generalize (asU 16 (word m (4 * l + 3))).toNat = x3 at *
    simp only [word, show 2 * (4 * l) = 8 * l by omega, show 2 * (4 * l + 1) = 8 * l + 2 by omega,
      show 2 * (4 * l + 2) = 8 * l + 4 by omega, show 2 * (4 * l + 3) = 8 * l + 6 by omega,
      show 8 * l + 2 + 1 = 8 * l + 3 by omega, show 8 * l + 4 + 1 = 8 * l + 5 by omega,
      show 8 * l + 6 + 1 = 8 * l + 7 by omega] at a0 a1 a2 a3
    omega
  have h11 := support_lemma_outside _ _ _ _ _ _ _ (by omega) (hd.2.2.trans (lanes4_eq ..).symm)
    (hx.trans (lanes4_eq ..).symm)
  simp only [hw, hd.2.1] at h11
  have h12 : ∀ a o c : u64, ((a ||| o) &&& c).toNat = 0 ↔ (a &&& c).toNat = 0 ∧ (o &&& c).toNat = 0 := by
    intro a o c
    rw [BitVec.and_or_distrib_right, BitVec.toNat_or, Nat.or_eq_zero_iff]
  rw [h12, h2, h11]
  simp only [all_within]
  refine ⟨fun ⟨g, g0, g1, g2, g3⟩ k hk => ?_, fun g => ⟨fun k hk => g k (by omega), g _ (by omega), g _ (by omega),
    g _ (by omega), g _ (by omega)⟩⟩
  by_cases hk4 : k < 4 * l
  · exact g k (by omega)
  · have : k = 4 * l ∨ k = 4 * l + 1 ∨ k = 4 * l + 2 ∨ k = 4 * l + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem lemma_support_words (set : ParamSet) (st : Seq u8)
    (h1 : Seq.len st = 16 * (params set).n) :
    (in_support (params set) (st_from_bytes (params set) st) ↔ all_within st ((params set).d : Int) (8 * ((params set).n : Int))) ∧
    (in_support (params set) (st_from_bytes (params set) st) → all_small st) := by
  have h2 := lemma_st_bytes set st h1
  have h3 := lemma_smat st 8 (params set).n
  have hn : (params set).n_hat = 8 := by simp only [params]; cases set.level <;> rfl
  have hd : (params set).d ≤ 12 := by simp only [params]; cases set.level <;> simp [column]
  have hp : 0 < (params set).n := by simp only [params]; cases set.level <;> simp [column]
  have key : in_support (params set) (st_from_bytes (params set) st) ↔
      all_within st ((params set).d : Int) (8 * ((params set).n : Int)) := by
    rw [h2.2]
    simp only [in_support, all_within, hn]
    constructor
    · intro h e he
      have h7 := lemma_row_column e 8 (params set).n (by omega) hp
      have h8 : Seq.index (Seq.index (smat st 8 (params set).n) (div e ((params set).n : Int))) (mod e ((params set).n : Int)) =
          signed_word (word st e) := by grind
      have := h (div e (params set).n) (mod e (params set).n) (by omega)
      have hb := word_bound st e
      rw [h8] at this
      simp only [signed_word, within] at *
      split at this <;> omega
    · intro h i j hij
      have h12 := sums_lemma_index i j 8 (params set).n (by omega) (by omega)
      have := h (i * (params set).n + j) (by omega)
      have h8 : Seq.index (Seq.index (smat st 8 (params set).n) i) j = signed_word (word st (i * (params set).n + j)) := by
        grind
      have hb := word_bound st (i * (params set).n + j)
      rw [h8]
      simp only [signed_word, within] at *
      split <;> omega
  refine ⟨key, fun h => ?_⟩
  have := key.1 h
  simp only [all_within, all_small, within, small] at *
  intro i hi
  have := this i (by omega)
  omega

theorem lemma_key_in_support (p : Params) (seed_se : Seq u8) :
    in_support p (key_matrices p seed_se).1 := by
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x5f#8) seed_se) (32 * p.n * p.n_hat)))
  have h1 := lemma_sample_matrix p (Seq.subrange r 0 ((p.n * p.n_hat : Nat) : Int)) p.n_hat p.n
  grind [vd, in_support]

end FrodoAsm.Verus.Kem
