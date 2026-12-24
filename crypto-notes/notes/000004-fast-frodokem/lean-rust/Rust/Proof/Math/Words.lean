import Rust.Proof.Math.Bits
import Rust.Proof.Math.BitLemmas
import Rust.Proof.Math.Matrix
import Rust.Proof.Math.Params
import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::words. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_samples_of (table raw : Seq u8) :
    samples table raw (samples_of table raw) ∧
    Seq.len (samples_of table raw) = Seq.len raw := by
  let s : Seq u8 := samples_of table raw
  have h2 : ∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len raw / 2 : Nat) : Int) → word s i = sample_word table (word raw i) % 65536 := by
    intro i h1
    have h3 : 2 * i / 2 = i ∧ (2 * i + 1) / 2 = i ∧ 2 * i % 2 = 0 ∧ (2 * i + 1) % 2 = 1 := by omega
    grind [vd, samples, samples_of]
  refine ⟨?_, ?_⟩
  · grind [samples, samples_of]
  · grind [samples, samples_of]

theorem lemma_mat (p : Params) (m : Seq u8) (n1 n2 : Nat) :
    shaped (mat p m n1 n2) n1 n2 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (mat p m n1 n2) i) j = mod (word m (i * (n2 : Int) + j)) (q p)) := by
  refine ⟨?_, ?_⟩
  · grind [vd, mat]
  · grind [vd, mat]

theorem lemma_smat (m : Seq u8) (n1 n2 : Nat) :
    shaped (smat m n1 n2) n1 n2 ∧
    (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (smat m n1 n2) i) j = signed_word (word m (i * (n2 : Int) + j))) := by
  refine ⟨?_, ?_⟩
  · grind [vd, smat]
  · grind [vd, smat]

theorem lemma_signed_word (set : ParamSet) (w : Int) :
    mod (signed_word w) (q (params set)) = mod w (q (params set)) ∧
    mod (mod w (q (params set))) (q (params set)) = mod w (q (params set)) := by
  have h1 := lemma_params set
  have h2 := lemma_mod_word w (q (params set)) (by bound_fact)
  refine ⟨?_, ?_⟩
  · grind [vd]
  · omega

theorem lemma_sum_entry (set : ParamSet) (e d : Int) :
    mod ((e + d) % 65536) (q (params set)) = mod (mod d (q (params set)) + signed_word e) (q (params set)) := by
  let m : Int := q (params set)
  have h1 := lemma_params set
  have h2 := lemma_mod_word (e + d) m (by bound_fact)
  have h3 := lemma_mod_word d m (by bound_fact)
  have h4 := lemma_signed_word set e
  have h5 := lemma_add_cong (mod d m) d (signed_word e) e m (by omega) (by omega) (by grind)
  grind

theorem lemma_sample_word (set : ParamSet) (table : Seq u8) (w : Int)
    (h1 : is_table set table)
    (h2 : 0 ≤ w ∧ w < 65536) :
    sample (params set) (string16 w) = sample_word table w ∧
    ((0 : Int) - 12 ≤ sample_word table w ∧ sample_word table w ≤ 12) := by
  let p : Params := params set
  let r : Seq Int := string16 w
  have h3 := pow2_values
  let f : Int → Int := fun (k : Int) => Seq.index r (k + 1) * (pow2 (asNat k) : Int)
  have h5 : ∀ (k : Int), 0 ≤ k ∧ k < 15 → f k = bit (w / 2) k * (pow2 (asNat k) : Int) := by
    intro k h4
    have h6 := lemma_bit_of_quotient w 1 k (by omega) (by omega)
    have h7 : Seq.index r (k + 1) = bit (w / 2) k := by grind [vd, sample_word]
    grind [sample_word]
  have h8 := lemma_sum_of_bits (w / 2) 15 f (by assumption)
  let t : Int := sum 15 f
  have h9 : t = w / 2 % 32768 := by grind [sample_word]
  have h10 : t = w / 2 := by omega
  let g : Int → Int := fun (i : Int) => if t > Seq.index p.t_x i then 1 else 0
  let h : Int → Int := fun (i : Int) => if w / 2 > word table i then 1 else 0
  have h11 := lemma_sum_zero_tail p.d 12 h (by have := params_facts set; grind) (by 
    intro k hk
    have := h1.2.1 k (by omega)
    rw [if_neg (by simp only [p] at hk; omega)] at this
    simp only [h, this]; rw [if_neg (by omega)])
  have h12 := lemma_sum_ext p.d g h (by 
    intro k hk
    have hd : (params set).d ≤ 12 := by have := params_facts set; omega
    have := h1.2.1 k (by simp only [p] at hk; omega)
    rw [if_pos hk.2] at this
    simp only [g, h, this, h10, p])
  have h13 := lemma_sum_count 12 h (by grind [sample_word])
  have h14 : Seq.index r 0 = w / 1 % 2 := by 
    simp only [r, string16]; rw [Seq.index_new _ _ (by omega) (by omega), bit_eq _ _ (by omega)]; rfl
  refine ⟨?_, ?_⟩
  · change (if Seq.index r 0 = 0 then sum p.d g else 0 - sum p.d g) =
      (if w % 2 = 0 then sum 12 h else 0 - sum 12 h)
    rw [h12, h14, Int.ediv_one]; grind
  · grind [sample_word]

theorem lemma_generate_aes (p : Params) (seed_a : Seq u8) (i j : Int)
    (h1 : Seq.len seed_a = 16)
    (h2 : 0 ≤ i ∧ i < (p.n : Int))
    (h3 : 0 ≤ j ∧ j < (p.n : Int)) :
    Seq.index (Seq.index (gen_aes p seed_a) i) j = mod (aes_entry (schedule_128 seed_a) i j) (q p) := by
  let c : Seq u8 := aes seed_a (aes_input i (j - j % 8))
  have h4 : c = cipher (aes_input i (j - j % 8)) 10 (schedule_128 seed_a) := by grind [vd, aes_entry]
  have h5 : Seq.index (Seq.index (gen_aes p seed_a) i) j = mod (((Seq.index c (2 * (j % 8) + 1)).toNat : Int) * 256 + ((Seq.index c (2 * (j % 8))).toNat : Int)) (q p) := by grind [vd, aes_entry]
  grind [vd, aes_entry]

theorem lemma_shake128_len (x : Seq u8) (len : Nat) :
    Seq.len (shake128 x len) = len := by
  have h1 := lemma_squeeze_is_stream (finalized x 168 SHAKE_PAD) 168 len (by omega)
  grind [vd]

theorem lemma_generate_shake (p : Params) (seed_a : Seq u8) (i j : Int)
    (h1 : 0 ≤ i ∧ i < (p.n : Int) ∧ p.n ≤ 65536)
    (h2 : 0 ≤ j ∧ j < (p.n : Int)) :
    Seq.index (Seq.index (gen_shake p seed_a) i) j = mod (shake_entry seed_a p.n i j) (q p) := by
  have h3 := lemma_bytes_of_string16 i (by omega)
  let b : Seq u8 := row_input seed_a i
  let row : Seq u8 := shake128 b (2 * p.n)
  have h4 := lemma_shake128_len b (2 * p.n)
  have h5 := lemma_strings_of_words row j (by omega) (by grind [shake_entry])
  have h6 := lemma_string16_value (word row j) (by bound_fact)
  have h7 : 16 * p.n / 8 = 2 * p.n := by omega
  grind [vd, shake_entry]

theorem lemma_generate (set : ParamSet) (seed_a : Seq u8) (i j : Int)
    (h1 : Seq.len seed_a = 16)
    (h2 : 0 ≤ i ∧ i < ((params set).n : Int))
    (h3 : 0 ≤ j ∧ j < ((params set).n : Int)) :
    mod (Seq.index (Seq.index (generate (params set) seed_a) i) j) (q (params set)) = mod ((entries set seed_a) i j) (q (params set)) := by
  let p : Params := params set
  have h4 := lemma_signed_word set ((entries set seed_a) i j)
  match h5 : set.prg with
  | .Aes =>
    have h6 := lemma_generate_aes p seed_a i j (by assumption) (by assumption) (by assumption)
    have e : p.prg = .Aes := h5
    have e1 : generate p seed_a = gen_aes p seed_a := by rw [generate, e]
    have e2 : entries set seed_a i j = aes_entry (schedule_128 seed_a) i j := by rw [entries, h5]; rfl
    rw [e2] at h4 ⊢; rw [e1, h6]; exact h4.2
  | .Shake =>
    have h7 := lemma_generate_shake p seed_a i j (by have := params_facts set; grind) (by assumption)
    have e : p.prg = .Shake := h5
    have e1 : generate p seed_a = gen_shake p seed_a := by rw [generate, e]
    have e2 : entries set seed_a i j = shake_entry seed_a p.n i j := by rw [entries, h5]; rfl
    rw [e2] at h4 ⊢; rw [e1, h7]; exact h4.2

theorem lemma_sampled_part (set : ParamSet) (table raw part : Seq u8) (at_ n1 n2 : Nat)
    (h1 : is_table set table)
    (h2 : Seq.len raw % 2 = 0)
    (h3 : 2 * (at_ + n1 * n2) ≤ Seq.len raw)
    (h4 : samples table (Seq.subrange raw (2 * (at_ : Int)) ((2 * (at_ + n1 * n2) : Nat) : Int)) part) :
    smat part n1 n2 = sample_matrix (params set) (Seq.subrange (strings16 (bits raw)) (at_ : Int) ((at_ + n1 * n2 : Nat) : Int)) n1 n2 ∧
    all_small part := by
  let p : Params := params set
  let count : Nat := n1 * n2
  let before : Seq u8 := Seq.subrange raw (2 * (at_ : Int)) ((2 * (at_ + count) : Nat) : Int)
  let r : Seq (Seq Int) := Seq.subrange (strings16 (bits raw)) (at_ : Int) ((at_ + count : Nat) : Int)
  have h5 := lemma_strings_len raw
  have h6 : Seq.len part = 2 * count := by
    grind [vd, samples]
  have h8 : ∀ (e : Int), 0 ≤ e ∧ e < (count : Int) → signed_word (word part e) = sample p (Seq.index r e) ∧ small (word part e) := by
    intro e h7
    let w : Int := word raw ((at_ : Int) + e)
    have h9 := lemma_strings_of_words raw ((at_ : Int) + e) (by omega) (by omega)
    have h10 := lemma_sample_word set table w (by assumption) (by bound_fact)
    have h11 : word before e = w := by grind [vd]
    have h12 : word part e = sample_word table w % 65536 := by
      grind [samples]
    grind [vd]
  have h13 : all_small part := by
    grind [all_small]
  have h14 := lemma_smat part n1 n2
  have h15 := lemma_sample_matrix p r n1 n2
  have h17 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → Seq.index (Seq.index (smat part n1 n2) i) j = Seq.index (Seq.index (sample_matrix p r n1 n2) i) j := by
    intro i j h16
    have h18 := sums_lemma_index i j n1 n2 (by omega) (by omega)
    grind
  have h19 := lemma_matrix_eq (smat part n1 n2) (sample_matrix p r n1 n2) n1 n2 (by grind) (by grind) (by assumption)
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

theorem lemma_as (set : ParamSet) (seed_a st e b : Seq u8)
    (h1 : Seq.len seed_a = 16)
    (h2 : Seq.len st = 16 * (params set).n)
    (h3 : Seq.len e = Seq.len st)
    (h4 : Seq.len b = Seq.len st)
    (h5 : adds_as (params set).n (entries set seed_a) st e b) :
    mat (params set) b (params set).n 8 = mat_add (params set) (mat_mul (params set) (generate (params set) seed_a) (transpose (smat st 8 (params set).n))) (smat e (params set).n 8) := by
  let p : Params := params set
  let n : Nat := p.n
  let a : Int → Int → Int := entries set seed_a
  let big_a : Seq (Seq Int) := generate p seed_a
  let big_st : Seq (Seq Int) := smat st 8 n
  let big_e : Seq (Seq Int) := smat e n 8
  let big_s : Seq (Seq Int) := transpose big_st
  let product : Seq (Seq Int) := mat_mul p big_a big_s
  have h6 := lemma_params set
  have h7 := lemma_generate_shape p seed_a
  have h8 := lemma_smat st 8 n
  have h9 := lemma_smat e n 8
  have h10 := lemma_mat p b n 8
  have h11 := lemma_transpose big_st 8 n (by omega) (by grind)
  have h12 := lemma_mat_mul p big_a big_s n n 8 (by bound_fact) (by bound_fact) (by assumption) (by grind)
  have h13 := lemma_mat_add p product big_e n 8 (by bound_fact) (by grind)
  have h15 : ∀ (i k : Int), 0 ≤ i ∧ i < (n : Int) ∧ 0 ≤ k ∧ k < 8 → Seq.index (Seq.index (mat p b n 8) i) k = Seq.index (Seq.index (mat_add p product big_e) i) k := by
    intro i k h14
    let f : Int → Int := fun (j : Int) => a i j
    let g : Int → Int := fun (j : Int) => word st (k * (n : Int) + j)
    have h17 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index big_a i) j) (q p) = mod (f j) (q p) := by
      intro j h16
      have h18 := lemma_generate set seed_a i j (by assumption) (by grind) (by assumption)
      assumption
    have h20 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index big_s j) k) (q p) = mod (g j) (q p) := by
      intro j h19
      have h21 := lemma_signed_word set (g j)
      grind
    have h22 := lemma_mul_entry p big_a big_s n n 8 i k f g (by bound_fact) (by omega) (by assumption) (by grind) (by omega) (by omega) (by assumption) (by assumption)
    have h23 : i * 8 + k = 8 * i + k := by omega
    have h24 : word b (8 * i + k) = (word e (8 * i + k) + dot n f g) % 65536 := by
      grind [adds_as]
    have h25 := lemma_sum_entry set (word e (8 * i + k)) (dot n f g)
    grind
  have h26 := lemma_matrix_eq (mat p b n 8) (mat_add p product big_e) n 8 (by grind) (by grind) (by assumption)
  assumption

theorem lemma_sa (set : ParamSet) (seed_a s e b : Seq u8)
    (h1 : Seq.len seed_a = 16)
    (h2 : Seq.len s = 16 * (params set).n)
    (h3 : Seq.len e = Seq.len s)
    (h4 : Seq.len b = Seq.len s)
    (h5 : adds_sa (params set).n (entries set seed_a) s e b) :
    mat (params set) b 8 (params set).n = mat_add (params set) (mat_mul (params set) (smat s 8 (params set).n) (generate (params set) seed_a)) (smat e 8 (params set).n) := by
  let p : Params := params set
  let n : Nat := p.n
  let a : Int → Int → Int := entries set seed_a
  let big_a : Seq (Seq Int) := generate p seed_a
  let big_s : Seq (Seq Int) := smat s 8 n
  let big_e : Seq (Seq Int) := smat e 8 n
  let product : Seq (Seq Int) := mat_mul p big_s big_a
  have h6 := lemma_params set
  have h7 := lemma_generate_shape p seed_a
  have h8 := lemma_smat s 8 n
  have h9 := lemma_smat e 8 n
  have h10 := lemma_mat p b 8 n
  have h11 := lemma_mat_mul p big_s big_a 8 n n (by omega) (by bound_fact) (by grind) (by assumption)
  have h12 := lemma_mat_add p product big_e 8 n (by omega) (by grind)
  have h14 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → Seq.index (Seq.index (mat p b 8 n) k) j = Seq.index (Seq.index (mat_add p product big_e) k) j := by
    intro k j h13
    let f : Int → Int := fun (i : Int) => word s (k * (n : Int) + i)
    let g : Int → Int := fun (i : Int) => a i j
    have h16 : ∀ (i : Int), 0 ≤ i ∧ i < (n : Int) → mod (Seq.index (Seq.index big_s k) i) (q p) = mod (f i) (q p) := by
      intro i h15
      have h17 := lemma_signed_word set (f i)
      grind
    have h19 : ∀ (i : Int), 0 ≤ i ∧ i < (n : Int) → mod (Seq.index (Seq.index big_a i) j) (q p) = mod (g i) (q p) := by
      intro i h18
      have h20 := lemma_generate set seed_a i j (by assumption) (by assumption) (by grind)
      assumption
    have h21 := lemma_mul_entry p big_s big_a 8 n n k j f g (by bound_fact) (by omega) (by grind) (by assumption) (by omega) (by omega) (by assumption) (by assumption)
    have h22 : word b (k * (n : Int) + j) = (word e (k * (n : Int) + j) + dot n f g) % 65536 := by
      grind [adds_sa]
    have h23 := lemma_sum_entry set (word e (k * (n : Int) + j)) (dot n f g)
    grind
  have h24 := lemma_matrix_eq (mat p b 8 n) (mat_add p product big_e) 8 n (by grind) (by grind) (by assumption)
  assumption

theorem lemma_bs (set : ParamSet) (x y out : Seq u8)
    (h1 : Seq.len x = 16 * (params set).n)
    (h2 : Seq.len y = Seq.len x)
    (h3 : Seq.len out = 128)
    (h4 : is_dot8 (params set).n x y out) :
    mat (params set) out 8 8 = mat_mul (params set) (mat (params set) x 8 (params set).n) (transpose (smat y 8 (params set).n)) := by
  let p : Params := params set
  let n : Nat := p.n
  let big_x : Seq (Seq Int) := mat p x 8 n
  let big_y : Seq (Seq Int) := smat y 8 n
  let big_s : Seq (Seq Int) := transpose big_y
  have h5 := lemma_params set
  have h6 := lemma_mat p x 8 n
  have h7 := lemma_smat y 8 n
  have h8 := lemma_mat p out 8 8
  have h9 := lemma_transpose big_y 8 n (by omega) (by grind)
  have h10 := lemma_mat_mul p big_x big_s 8 n 8 (by omega) (by bound_fact) (by grind) (by grind)
  have h12 : ∀ (a b : Int), 0 ≤ a ∧ a < 8 ∧ 0 ≤ b ∧ b < 8 → Seq.index (Seq.index (mat p out 8 8) a) b = Seq.index (Seq.index (mat_mul p big_x big_s) a) b := by
    intro a b h11
    let f : Int → Int := fun (j : Int) => word x (a * (n : Int) + j)
    let g : Int → Int := fun (j : Int) => word y (b * (n : Int) + j)
    have h14 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index big_x a) j) (q p) = mod (f j) (q p) := by
      intro j h13
      have h15 := lemma_signed_word set (f j)
      grind
    have h17 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index big_s j) b) (q p) = mod (g j) (q p) := by
      intro j h16
      have h18 := lemma_signed_word set (g j)
      grind
    have h19 := lemma_mul_entry p big_x big_s 8 n 8 a b f g (by bound_fact) (by bound_fact) (by grind) (by grind) (by omega) (by omega) (by assumption) (by assumption)
    have h20 : a * 8 + b = 8 * a + b := by omega
    have h21 : word out (8 * a + b) = dot n f g % 65536 := by
      grind [is_dot8]
    have h22 := lemma_mod_word (dot n f g) (q p) (by bound_fact)
    grind
  have h23 := lemma_matrix_eq (mat p out 8 8) (mat_mul p big_x big_s) 8 8 (by grind) (by grind) (by assumption)
  assumption

theorem lemma_sb (set : ParamSet) (x y out : Seq u8) (b : Seq (Seq Int))
    (h1 : Seq.len x = 16 * (params set).n)
    (h2 : Seq.len y = Seq.len x)
    (h3 : Seq.len out = 128)
    (h4 : is_dot8 (params set).n x y out)
    (h5 : Seq.len b = (params set).n)
    (h6 : ∀ (i : Int), 0 ≤ i ∧ i < (Seq.len b : Int) → Seq.len (Seq.index b i) = 8)
    (h7 : mat (params set) x 8 (params set).n = transpose b) :
    transpose (mat (params set) out 8 8) = mat_mul (params set) (smat y 8 (params set).n) b := by
  let p : Params := params set
  let n : Nat := p.n
  let big_out : Seq (Seq Int) := mat p out 8 8
  let big_s : Seq (Seq Int) := smat y 8 n
  have h8 := lemma_params set
  have h9 := lemma_mat p x 8 n
  have h10 := lemma_smat y 8 n
  have h11 := lemma_mat p out 8 8
  have h12 := lemma_transpose b n 8 (by bound_fact) (by grind [vd])
  have h13 := lemma_transpose big_out 8 8 (by omega) (by grind)
  have h14 := lemma_mat_mul p big_s b 8 n 8 (by omega) (by bound_fact) (by grind) (by grind [vd])
  have h16 : ∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < 8 → Seq.index (Seq.index (transpose big_out) k) i = Seq.index (Seq.index (mat_mul p big_s b) k) i := by
    intro k i h15
    let f : Int → Int := fun (j : Int) => word x (i * (n : Int) + j)
    let g : Int → Int := fun (j : Int) => word y (k * (n : Int) + j)
    have h18 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index big_s k) j) (q p) = mod (g j) (q p) := by
      intro j h17
      have h19 := lemma_signed_word set (g j)
      grind
    have h21 : ∀ (j : Int), 0 ≤ j ∧ j < (n : Int) → mod (Seq.index (Seq.index b j) i) (q p) = mod (f j) (q p) := by
      intro j h20
      have h22 : Seq.index (Seq.index (transpose b) i) j = Seq.index (Seq.index b j) i := by grind
      have h23 : Seq.index (Seq.index (mat p x 8 n) i) j = mod (f j) (q p) := by grind
      have h24 := lemma_signed_word set (f j)
      grind
    have h25 := lemma_mul_entry p big_s b 8 n 8 k i g f (by bound_fact) (by bound_fact) (by grind) (by grind [vd]) (by omega) (by omega) (by assumption) (by assumption)
    have h26 := lemma_dot_comm n f g
    have h27 : i * 8 + k = 8 * i + k := by omega
    have h28 : word out (8 * i + k) = dot n f g % 65536 := by
      grind [is_dot8]
    have h29 := lemma_mod_word (dot n f g) (q p) (by bound_fact)
    have h30 : Seq.index (Seq.index big_out i) k = mod (word out (i * 8 + k)) (q p) := by grind
    grind
  have h31 := lemma_matrix_eq (transpose big_out) (mat_mul p big_s b) 8 8 (by grind) (by grind) (by assumption)
  assumption

theorem lemma_st_bit (st : Seq u8) (n : Nat) (j k : Int)
    (h1 : 0 < n)
    (h2 : Seq.len st = 16 * n)
    (h3 : 0 ≤ j ∧ j < ((16 * n : Nat) : Int))
    (h4 : 0 ≤ k ∧ k < 8) :
    (
    let t : Int := 8 * j + k
    Seq.index (string16 (Seq.index (Seq.index (smat st 8 n) (div (t / 16) (n : Int))) (mod (t / 16) (n : Int)))) (t % 16) = bit ((Seq.index st j).toNat : Int) k) := by
  let t : Int := 8 * j + k
  let e : Int := j / 2
  have h5 : t / 16 = e ∧ t % 16 = 8 * (j % 2) + k := by omega
  have h6 := lemma_row_column e 8 n (by omega) (by assumption)
  have h7 := lemma_smat st 8 n
  let w : Int := word st e
  have h8 : Seq.index (Seq.index (smat st 8 n) (div e (n : Int))) (mod e (n : Int)) = signed_word w := by grind [vd]
  have h9 := pow2_values
  have h10 := lemma_bit_add_multiple w ((0 : Int) - 1) 16 (t % 16) (by omega)
  have h11 : w + (pow2 16 : Int) * ((0 : Int) - 1) = w - 65536 := by omega
  have h12 := lemma_bit_of_word st e k (by assumption)
  change Seq.index (string16 (Seq.index (Seq.index (smat st 8 n) (div (t / 16) n)) (mod (t / 16) n))) (t % 16) = _
  rw [h5.1, h8, string16, Seq.index_new _ _ (by omega) (by omega)]
  have hb : bit (signed_word w) (t % 16) = bit w (t % 16) := by
    rw [signed_word]; split
    · rfl
    · rw [← h11, h10]
  rw [hb, h5.2]
  rcases Int.emod_two_eq_zero_or_one j with h | h
  · rw [h, show 8 * (0 : Int) + k = k by omega, h12.1, show 2 * e = j by omega]
  · rw [h, show 8 * (1 : Int) + k = 8 + k by omega, h12.2, show 2 * e + 1 = j by omega]

theorem lemma_st_to_bytes (set : ParamSet) (st : Seq u8)
    (h1 : Seq.len st = 16 * (params set).n) :
    st_to_bytes (params set) (smat st 8 (params set).n) = st := by
  let p : Params := params set
  let m : Seq (Seq Int) := smat st 8 p.n
  have h2 := matrix_lemma_dimensions set
  let b : Seq Int := Seq.new (16 * p.n_hat * p.n) (fun (t : Int) => Seq.index (string16 (Seq.index (Seq.index m (div (t / 16) (p.n : Int))) (mod (t / 16) (p.n : Int)))) (t % 16))
  have h3 : st_to_bytes p m = bytes b := by grind [st_to_bytes]
  have h5 : ∀ (j : Int), 0 ≤ j ∧ j < (Seq.len st : Int) → Seq.len (bytes b) = Seq.len st ∧ Seq.index (bytes b) j = Seq.index st j := by
    intro j h4
    have h7 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index b (8 * j + k) = bit ((Seq.index st j).toNat : Int) k := by
      intro k h6
      have h8 := lemma_st_bit st p.n j k (by grind [st_to_bytes]) (by assumption) (by grind [st_to_bytes]) (by assumption)
      grind [st_to_bytes]
    have h9 := lemma_byte_of_bits b j ((Seq.index st j).toNat : Int) (by grind [st_to_bytes]) (by omega) (by assumption)
    have hb : Seq.len b = 128 * (params set).n := by rw [Seq.len_new]; exact h2.2.2.2.2.2.2.2.1
    exact ⟨by omega, BitVec.eq_of_toNat_eq (by omega)⟩
  have h10 : Seq.index (bytes b) 0 = Seq.index st 0 := by (simp only [vdef] at *; grind [st_to_bytes])
  have h11 : bytes b = st := by 
    have hn := n_pos set
    have hl := (h5 0 (by omega)).1
    exact Seq.ext hl fun j a b => (h5 j (by omega)).2
  assumption

theorem lemma_st_from_bytes (set : ParamSet) (st : Seq u8)
    (h1 : Seq.len st = 16 * (params set).n) :
    st_from_bytes (params set) st = smat st 8 (params set).n := by
  let p : Params := params set
  let n : Nat := p.n
  have h2 := lemma_smat st 8 n
  have h4 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < (n : Int) → Seq.index (Seq.index (st_from_bytes p st) i) j = Seq.index (Seq.index (smat st 8 n) i) j := by
    intro i j h3
    have h5 := sums_lemma_index i j 8 n (by omega) (by omega)
    have h6 := lemma_strings_of_words st (i * (n : Int) + j) (by omega) (by grind [st_from_bytes])
    have h7 := lemma_string16_value (word st (i * (n : Int) + j)) (by bound_fact)
    have hh : p.n_hat = 8 := (params_facts set).1
    rw [st_from_bytes, hh, index_matrix _ _ _ (by omega) (by omega), smat, index_matrix _ _ _ (by omega) (by omega),
      h6.2, h7.2, signed_word]
  have h8 := lemma_matrix_eq (st_from_bytes p st) (smat st 8 n) 8 n (by rw [st_from_bytes, (params_facts set).1]; exact shaped_matrix ..) (by grind [st_from_bytes]) (by assumption)
  assumption

theorem lemma_st_bytes (set : ParamSet) (st : Seq u8)
    (h1 : Seq.len st = 16 * (params set).n) :
    st_to_bytes (params set) (smat st 8 (params set).n) = st ∧
    st_from_bytes (params set) st = smat st 8 (params set).n := by
  have h2 := lemma_st_to_bytes set st (by assumption)
  have h3 := lemma_st_from_bytes set st (by assumption)
  refine ⟨?_, ?_⟩
  · assumption
  · assumption

theorem lemma_mat_eq (set : ParamSet) (x y : Seq u8) (n1 n2 : Nat)
    (h1 : Seq.len x = 2 * (n1 * n2))
    (h2 : Seq.len y = Seq.len x) :
    (mat (params set) x n1 n2 = mat (params set) y n1 n2 ↔ (∀ (i : Int), 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) → mod (word x i) (q (params set)) = mod (word y i) (q (params set)))) := by
  let p : Params := params set
  let a : Seq (Seq Int) := mat p x n1 n2
  let b : Seq (Seq Int) := mat p y n1 n2
  by_cases h3 : a = b
  · have h5 : ∀ (i : Int), 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) → mod (word x i) (q p) = mod (word y i) (q p) := by
      intro i h4
      have h6 : n2 > 0 := by
        have h7 : 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) := by assumption
        grind
      let r : Int := div i (n2 : Int)
      let c : Int := mod i (n2 : Int)
      have h8 := Div.mul_div_add_mod i (n2 : Int) (by omega)
      have h9 := Div.mod_range i (n2 : Int) (by omega)
      have h10 : (0 ≤ r ∧ r < (n1 : Int) ∧ r * (n2 : Int) + c = i) := by
        have h11 : 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) := by assumption
        have h12 : i = (n2 : Int) * r + c := Eq.symm (by assumption)
        have h13 : 0 ≤ c ∧ c < (n2 : Int) := by assumption
        push_cast at h11
        refine ⟨by nlinarith, by nlinarith, by rw [h12]; ring⟩
      have h14 : Seq.index (Seq.index a r) c = mod (word x (r * (n2 : Int) + c)) (q p) := by grind [vd, mat]
      have h15 : Seq.index (Seq.index b r) c = mod (word y (r * (n2 : Int) + c)) (q p) := by grind [vd, mat]
      grind [mat]
    by_cases h16 : ∀ (i : Int), 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) → mod (word x i) (q p) = mod (word y i) (q p)
    · have h18 : ∀ (r : Int), 0 ≤ r ∧ r < (n1 : Int) → Seq.index a r = Seq.index b r := by
        intro r h17
        have h20 : ∀ (c : Int), 0 ≤ c ∧ c < (n2 : Int) → Seq.index (Seq.index a r) c = Seq.index (Seq.index b r) c := by
          intro c h19
          have h21 : (0 ≤ r * (n2 : Int) + c ∧ r * (n2 : Int) + c < ((n1 * n2 : Nat) : Int)) := by
            have h22 : 0 ≤ r ∧ r < (n1 : Int) := by assumption
            have h23 : 0 ≤ c ∧ c < (n2 : Int) := by assumption
            push_cast; constructor <;> nlinarith
          have h24 : mod (word x (r * (n2 : Int) + c)) (q p) = mod (word y (r * (n2 : Int) + c)) (q p) := by grind [mat]
          grind [mat]
        have h25 : Seq.index a r = Seq.index b r := by grind [mat]
        assumption
      have h26 : a = b := by assumption
      grind [mat]
    · grind [mat]
  · by_cases h27 : ∀ (i : Int), 0 ≤ i ∧ i < ((n1 * n2 : Nat) : Int) → mod (word x i) (q p) = mod (word y i) (q p)
    · have h29 : ∀ (r : Int), 0 ≤ r ∧ r < (n1 : Int) → Seq.index a r = Seq.index b r := by
        intro r h28
        have h31 : ∀ (c : Int), 0 ≤ c ∧ c < (n2 : Int) → Seq.index (Seq.index a r) c = Seq.index (Seq.index b r) c := by
          intro c h30
          have h32 : (0 ≤ r * (n2 : Int) + c ∧ r * (n2 : Int) + c < ((n1 * n2 : Nat) : Int)) := by
            have h33 : 0 ≤ r ∧ r < (n1 : Int) := by assumption
            have h34 : 0 ≤ c ∧ c < (n2 : Int) := by assumption
            push_cast; constructor <;> nlinarith
          have h35 : mod (word x (r * (n2 : Int) + c)) (q p) = mod (word y (r * (n2 : Int) + c)) (q p) := by grind [mat]
          grind [vd, mat]
        have h36 : Seq.index a r = Seq.index b r := by (apply Seq.ext <;> grind [vd, mat])
        assumption
      have h37 : a = b := by (apply Seq.ext <;> grind [vd, mat])
      grind [mat]
    · grind [mat]

end FrodoAsm.Verus.Kem
