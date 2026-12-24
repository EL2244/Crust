import Rust.Proof.Math.Facts
import Rust.Proof.Math.Bits
import Rust.Proof.Math.Encrypt
import Rust.Proof.Math.Inverse
import Rust.Proof.Math.Matrix
import Rust.Proof.Math.Message
import Rust.Proof.Math.Params
import Rust.Proof.Math.Sponge
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Division
import Rust.Proof.Math.Words

/-! The lemmas of the Verus module frodo::math::correct. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

attribute [local irreducible] params shake generate sample_matrix pack unpack encode decode mat_mul mat_add mat_sub
  transpose bits bytes strings16 st_to_bytes st_from_bytes

theorem lemma_st_round_trip (set : ParamSet) (st : Seq (Seq Int))
    (h1 : shaped st 8 (params set).n)
    (h2 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < ((params set).n : Int) → (0 : Int) - 12 ≤ Seq.index (Seq.index st i) j ∧ Seq.index (Seq.index st i) j ≤ 12) :
    Seq.len (st_to_bytes (params set) st) = 16 * (params set).n ∧
    st_from_bytes (params set) (st_to_bytes (params set) st) = st := by
  have hf := facts set _ rfl
  let n : Nat := (params set).n
  let at_ : Int → Int := fun (e : Int) => Seq.index (Seq.index st (div e (n : Int))) (mod e (n : Int)) % 65536
  let m : Seq u8 := Seq.new (16 * n) (fun (t : Int) => if t % 2 = 0 then asU 8 (at_ (t / 2) % 256) else asU 8 (at_ (t / 2) / 256))
  have h3 := lemma_smat m 8 n
  have h5 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < (n : Int) → Seq.index (Seq.index (smat m 8 n) i) j = Seq.index (Seq.index st i) j := by
    intro i j h4
    let e : Int := i * (n : Int) + j
    have h6 := sums_lemma_index i j 8 n (by omega) (by omega)
    have h7 := Div.div_mod_unique e (n : Int) i j (by grind) (by omega) (by omega)
    let w : Int := Seq.index (Seq.index st i) j % 65536
    have h8 : at_ e = w := by grind
    have h9 : 2 * e / 2 = e ∧ (2 * e + 1) / 2 = e ∧ 2 * e % 2 = 0 ∧ (2 * e + 1) % 2 = 1 := by omega
    have h10 : ((Seq.index m (2 * e)).toNat : Int) = w % 256 ∧ ((Seq.index m (2 * e + 1)).toNat : Int) = w / 256 := by 
      have hw : 0 ≤ w ∧ w < 65536 := by omega
      have he : 0 ≤ e ∧ e < 8 * n := h6
      rw [Seq.index_new _ _ (by omega) (by omega), Seq.index_new _ _ (by omega) (by omega), if_pos h9.2.2.1,
        if_neg (by omega), h9.1, h9.2.1, h8]
      exact ⟨asU8_toNat _ (by omega) (by omega), asU8_toNat _ (by omega) (by omega)⟩
    have h11 : word m e = w := by grind [vd]
    rw [h3.2 i j h4, h11]
    have := h2 i j h4
    unfold signed_word; split <;> omega
  have h12 := lemma_matrix_eq (smat m 8 n) st 8 n (by grind) (by assumption) (by assumption)
  have h13 := lemma_st_bytes set m (by grind)
  refine ⟨?_, ?_⟩
  · grind
  · grind

theorem lemma_sum_over_zq (set : ParamSet) (x y : Seq (Seq Int)) (n1 n2 : Nat)
    (h1 : 0 < n1)
    (h2 : shaped x n1 n2) :
    over_zq (params set) (mat_add (params set) x y) n1 n2 := by
  let p : Params := params set
  have hf := facts set p rfl
  have h3 := lemma_params set
  have h4 := lemma_mat_add p x y n1 n2 (by assumption) (by assumption)
  have h6 : ∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → 0 ≤ Seq.index (Seq.index (mat_add p x y) i) j ∧ Seq.index (Seq.index (mat_add p x y) i) j < q p := by
    intro i j h5
    have h7 := lemma_mod_word (Seq.index (Seq.index x i) j + Seq.index (Seq.index y i) j) (q p) (by omega)
    grind
  grind [vd]

theorem lemma_mul_add_entry (set : ParamSet) (x y z : Seq (Seq Int)) (n1 n n2 : Nat) (i j : Int)
    (h1 : 0 < n)
    (h2 : shaped x n1 n)
    (h3 : shaped y n n2)
    (h4 : 0 ≤ i ∧ i < (n1 : Int))
    (h5 : 0 ≤ j ∧ j < (n2 : Int)) :
    mod (Seq.index (Seq.index (mat_add (params set) (mat_mul (params set) x y) z) i) j) (q (params set)) = mod (dot n (row_of x i) (column_of y j) + Seq.index (Seq.index z i) j) (q (params set)) := by
  let p : Params := params set
  have hf := facts set p rfl
  have h6 := lemma_params set
  have h7 := lemma_mat_mul p x y n1 n n2 (by omega) (by assumption) (by assumption) (by assumption)
  have h8 := lemma_mat_add p (mat_mul p x y) z n1 n2 (by omega) (by grind)
  let d : Int := dot n (row_of x i) (column_of y j)
  have h9 := lemma_mod_word d (q p) (by omega)
  have h10 := lemma_mod_word (mod d (q p) + Seq.index (Seq.index z i) j) (q p) (by omega)
  have h11 := lemma_add_cong (mod d (q p)) d (Seq.index (Seq.index z i) j) (Seq.index (Seq.index z i) j) (q p) (by omega) (by omega) (by omega)
  grind

theorem lemma_cancel (set : ParamSet) (a st e s1 e1 : Seq (Seq Int)) (i j : Int)
    (h1 : shaped a (params set).n (params set).n)
    (h2 : shaped st 8 (params set).n)
    (h3 : shaped s1 8 (params set).n)
    (h4 : 0 ≤ i ∧ i < 8)
    (h5 : 0 ≤ j ∧ j < 8) :
    (
    let p : Params := params set
    let b : Seq (Seq Int) := mat_add p (mat_mul p a (transpose st)) e
    let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
    mod (dot p.n (row_of s1 i) (column_of b j) - dot p.n (row_of b1 i) (row_of st j)) (q p) = mod (dot p.n (row_of s1 i) (column_of e j) - dot p.n (row_of e1 i) (row_of st j)) (q p)) := by
  let p : Params := params set
  have hf := facts set p rfl
  let n : Nat := p.n
  let s : Seq (Seq Int) := transpose st
  let b : Seq (Seq Int) := mat_add p (mat_mul p a s) e
  let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
  let entries : Int → Int → Int := fun (k l : Int) => Seq.index (Seq.index a k) l
  let row : Int → Int := row_of s1 i
  let t : Int → Int := row_of st j
  have h6 := lemma_params set
  have h7 := lemma_transpose st 8 n (by omega) (by assumption)
  have h9 : ∀ (k : Int), 0 ≤ k ∧ k < (n : Int) → mod ((column_of b j) k) (q p) = mod ((times_column n entries t) k + (column_of e j) k) (q p) := by
    intro k h8
    have h10 := lemma_mul_add_entry set a s e n n 8 k j (by omega) (by assumption) (by grind) (by assumption) (by assumption)
    let x : Int → Int := row_of a k
    let y : Int → Int := column_of s j
    let x2 : Int → Int := fun (l : Int) => entries k l
    have h11 := lemma_sum_ext n (fun (l : Int) => x l * y l) (fun (l : Int) => x2 l * t l) (by grind [vd])
    have h12 : dot n x y = dot n x2 t := by assumption
    grind [vd]
  have h14 : ∀ (l : Int), 0 ≤ l ∧ l < (n : Int) → mod ((row_of b1 i) l) (q p) = mod ((row_times n row entries) l + (row_of e1 i) l) (q p) := by
    intro l h13
    have h15 := lemma_mul_add_entry set s1 a e1 8 n n i l (by omega) (by assumption) (by assumption) (by assumption) (by assumption)
    let y : Int → Int := column_of a l
    let y2 : Int → Int := fun (k : Int) => entries k l
    have h16 := lemma_sum_ext n (fun (k : Int) => row k * y k) (fun (k : Int) => row k * y2 k) (by grind [vd])
    have h17 : dot n row y = dot n row y2 := by assumption
    assumption
  have h18 := lemma_products_cancel n (q p) row entries t (column_of e j) (row_of e1 i) (column_of b j) (row_of b1 i) (by omega) (by assumption) (by assumption)
  assumption

theorem lemma_decrypted_entry (set : ParamSet) (a st e s1 e1 e2 message : Seq (Seq Int)) (i j : Int)
    (h1 : shaped a (params set).n (params set).n)
    (h2 : shaped st 8 (params set).n)
    (h3 : shaped s1 8 (params set).n)
    (h4 : 0 ≤ i ∧ i < 8)
    (h5 : 0 ≤ j ∧ j < 8) :
    (
    let p : Params := params set
    let b : Seq (Seq Int) := mat_add p (mat_mul p a (transpose st)) e
    let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
    let c : Seq (Seq Int) := mat_add p (mat_add p (mat_mul p s1 b) e2) message
    let noise : Int := sum p.n (fun (k : Int) => Seq.index (Seq.index s1 i) k * Seq.index (Seq.index e k) j) + Seq.index (Seq.index e2 i) j - sum p.n (fun (k : Int) => Seq.index (Seq.index e1 i) k * Seq.index (Seq.index st j) k)
    Seq.index (Seq.index (mat_sub p c (mat_mul p b1 (transpose st))) i) j = mod (Seq.index (Seq.index message i) j + noise) (q p)) := by
  let p : Params := params set
  have hf := facts set p rfl
  let n : Nat := p.n
  let m : Int := q p
  let s : Seq (Seq Int) := transpose st
  let b : Seq (Seq Int) := mat_add p (mat_mul p a s) e
  let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
  let v : Seq (Seq Int) := mat_add p (mat_mul p s1 b) e2
  let c : Seq (Seq Int) := mat_add p v message
  have h6 := lemma_params set
  have h7 := lemma_transpose st 8 n (by omega) (by assumption)
  have h8 := lemma_mat_mul p a s n n 8 (by omega) (by omega) (by assumption) (by grind)
  have h9 := lemma_mat_add p (mat_mul p a s) e n 8 (by omega) (by grind)
  have h10 := lemma_mat_mul p s1 a 8 n n (by omega) (by omega) (by assumption) (by assumption)
  have h11 := lemma_mat_add p (mat_mul p s1 a) e1 8 n (by omega) (by grind)
  have h12 := lemma_mat_mul p s1 b 8 n 8 (by omega) (by omega) (by assumption) (by grind)
  have h13 := lemma_mat_add p (mat_mul p s1 b) e2 8 8 (by omega) (by grind)
  have h14 := lemma_mat_add p v message 8 8 (by omega) (by grind)
  have h15 := lemma_mat_add p c (mat_mul p b1 s) 8 8 (by omega) (by grind)
  let sb : Int := dot n (row_of s1 i) (column_of b j)
  let bs : Int := dot n (row_of b1 i) (row_of st j)
  let se : Int := dot n (row_of s1 i) (column_of e j)
  let es : Int := dot n (row_of e1 i) (row_of st j)
  have h16 := lemma_cancel set a st e s1 e1 i j (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  have h17 := lemma_mul_entry p b1 s 8 n 8 i j (row_of b1 i) (row_of st j) (by omega) (by omega) (by grind) (by grind) (by assumption) (by assumption) (by grind [cut, shaped, over_zq, row_of, column_of, dot]) (by grind [cut, shaped, over_zq, row_of, column_of, dot])
  have h18 := lemma_mul_add_entry set s1 b e2 8 n 8 i j (by omega) (by assumption) (by grind) (by assumption) (by assumption)
  let x : Int := Seq.index (Seq.index e2 i) j
  let w : Int := Seq.index (Seq.index message i) j
  have h19 := lemma_add_cong (Seq.index (Seq.index v i) j) (sb + x) w w m (by omega) (by assumption) (by omega)
  have h20 := lemma_mod_word (Seq.index (Seq.index v i) j + w) m (by omega)
  have h21 := lemma_mod_word bs m (by omega)
  have h22 := lemma_add_cong (Seq.index (Seq.index c i) j) (sb + x + w) (mod bs m) bs m (by omega) (by grind) (by omega)
  have h23 := lemma_add_cong (sb - bs) (se - es) (x + w) (x + w) m (by omega) (by assumption) (by omega)
  have h24 : sb + x + w - bs = sb - bs + (x + w) := by omega
  have h27 : se - es + (x + w) = w + (se + x - es) := by omega
  show Seq.index (Seq.index (mat_sub p c (mat_mul p b1 s)) i) j = mod (w + (se + x - es)) m
  rw [h15.2.2.2 i j (by omega), h17, ← h27]
  exact h22.2.trans ((congrArg (mod · m) h24).trans h23.1)

theorem lemma_key_parts (set : ParamSet) (s seed_se z : Seq u8) :
    (
    let p : Params := params set
    let t1 : Seq u8 × Seq u8 := keygen_internal p s seed_se z
    let pk : Seq u8 := t1.1
    let sk : Seq u8 := t1.2
    let st : Seq (Seq Int) := (key_matrices p seed_se).1
    Seq.len pk = pk_len p ∧ (cut pk (p.len_a / 8)).1 = shake p z p.len_a ∧ unpack p (cut pk (p.len_a / 8)).2 p.n p.n_hat = public_matrix p seed_se z ∧ sk = Seq.add (Seq.add (Seq.add s pk) (st_to_bytes p st)) (shake p pk p.len_sec) ∧ shaped st 8 p.n ∧ Seq.len (st_to_bytes p st) = 2 * p.n_hat * p.n ∧ st_from_bytes p (st_to_bytes p st) = st) := by
  let p : Params := params set
  have hf := facts set p rfl
  let n : Nat := p.n
  let t2 : Seq (Seq Int) × Seq (Seq Int) := key_matrices p seed_se
  let st : Seq (Seq Int) := t2.1
  let e : Seq (Seq Int) := t2.2
  let seed_a : Seq u8 := shake p z p.len_a
  let a : Seq (Seq Int) := generate p seed_a
  let big_b : Seq (Seq Int) := public_matrix p seed_se z
  let b : Seq u8 := pack p big_b n 8
  have h1 := matrix_lemma_dimensions set
  have h2 := lemma_shake set z p.len_a
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x5f#8) seed_se) (32 * p.n * p.n_hat)))
  have h3 := lemma_sample_matrix p (Seq.subrange r 0 ((n * p.n_hat : Nat) : Int)) 8 n
  have est : st = sample_matrix p (Seq.subrange r 0 ((n * p.n_hat : Nat) : Int)) 8 n :=
    congrArg (sample_matrix p (Seq.subrange r 0 ((n * p.n_hat : Nat) : Int)) · n) hf.1
  have hs : shaped st 8 n := est ▸ h3.1
  have hd : p.d ≤ 12 := by cases hl : set.level <;> simp [p, params, column, hl]
  have h4 := lemma_st_round_trip set st hs fun i j h => by have := h3.2.2 i j h; rw [← est] at this; omega
  have h5 := lemma_generate_shape p seed_a
  have h6 := lemma_transpose st 8 n (by omega) hs
  have h7 := lemma_mat_mul p a (transpose st) n n 8 (by omega) (by omega) h5 h6.1
  have h8 := lemma_sum_over_zq set (mat_mul p a (transpose st)) e n 8 (by omega) (by grind)
  have h9 := lemma_unpack_pack set big_b n 8 (by assumption) (by omega)
  let pk : Seq u8 := Seq.add seed_a b
  have h10 : keygen_internal p s seed_se z = (pk, Seq.add (Seq.add (Seq.add (Seq.add s seed_a) b) (st_to_bytes p st)) (shake p pk p.len_sec)) := by
    grind [vd, keygen_internal]
  have h11 : Seq.add (Seq.add s seed_a) b = Seq.add s pk := by exact add_assoc' ..
  have h12 : (cut pk (p.len_a / 8)).1 = seed_a := by rw [cut_of_add _ _ h2.2]
  have h13 : (cut pk (p.len_a / 8)).2 = b := by rw [cut_of_add _ _ h2.2]
  have hb : unpack p b p.n p.n_hat = big_b := by rw [hf.1]; exact h9.2
  have hl : Seq.len (Seq.add seed_a b) = p.len_a / 8 + p.log_q * p.n * p.n_hat / 8 := by
    rw [Seq.len_add, h2.2, h9.1, hf.1]
  dsimp only
  rw [show keygen_internal (params set) s seed_se z = _ from h10]
  exact ⟨hl, h12, (congrArg (unpack p · p.n p.n_hat) h13).trans hb, by rw [h11], hs,
    h4.1.trans h1.2.2.2.2.2.1.symm, h4.2⟩

theorem lemma_decrypts (set : ParamSet) (s key_seed_se z u seed_se : Seq u8)
    (h1 : Seq.len u = (params set).len_sec / 8) :
    (
    let p : Params := params set
    let t1 : Seq (Seq Int) × Seq (Seq Int) := encrypt p (keygen_internal p s key_seed_se z).1 u seed_se
    let b1 : Seq (Seq Int) := t1.1
    let c : Seq (Seq Int) := t1.2
    let u1 : Seq u8 := decrypt p (key_matrices p key_seed_se).1 b1 c
    over_zq p b1 8 p.n ∧ over_zq p c 8 8 ∧ ((∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin p (error p key_seed_se seed_se i j)) → u1 = u) ∧ (∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 ∧ ¬in_margin p (centered p (error p key_seed_se seed_se i j)) → u1 ≠ u)) := by
  let p : Params := params set
  have hf := facts set p rfl
  let n : Nat := p.n
  let pk : Seq u8 := (keygen_internal p s key_seed_se z).1
  let t2 : Seq (Seq Int) × Seq (Seq Int) := key_matrices p key_seed_se
  let st : Seq (Seq Int) := t2.1
  let e : Seq (Seq Int) := t2.2
  let t3 : Seq (Seq Int) × Seq (Seq Int) × Seq (Seq Int) := noise_matrices p seed_se
  let s1 : Seq (Seq Int) := t3.1
  let e1 : Seq (Seq Int) := t3.2.1
  let e2 : Seq (Seq Int) := t3.2.2
  let a : Seq (Seq Int) := generate p (shake p z p.len_a)
  let b : Seq (Seq Int) := public_matrix p key_seed_se z
  let message : Seq (Seq Int) := encode p (bits u)
  let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
  let v : Seq (Seq Int) := mat_add p (mat_mul p s1 b) e2
  let c : Seq (Seq Int) := mat_add p v message
  have h2 := matrix_lemma_dimensions set
  have h3 := lemma_key_parts set s key_seed_se z
  have h4 : encrypt p pk u seed_se = (b1, c) := by
    grind [encrypt]
  have h5 := lemma_sample_matrix p (Seq.subrange (strings16 (bits (noise p seed_se))) 0 ((n * p.n_hat : Nat) : Int)) 8 n
  have h6 := lemma_generate_shape p (shake p z p.len_a)
  have h7 := lemma_transpose st 8 n (by omega) (by grind)
  have h8 := lemma_mat_mul p a (transpose st) n n 8 (by omega) (by omega) (by assumption) (by grind)
  have h9 := lemma_mat_add p (mat_mul p a (transpose st)) e n 8 (by omega) (by grind)
  have h10 := lemma_mat_mul p s1 a 8 n n (by omega) (by omega) (by grind [vd]) (by assumption)
  have h11 := lemma_sum_over_zq set (mat_mul p s1 a) e1 8 n (by omega) (by grind)
  have h12 := lemma_mat_mul p s1 b 8 n 8 (by omega) (by omega) (by grind [vd]) (by grind [vd])
  have h13 := lemma_mat_add p (mat_mul p s1 b) e2 8 8 (by omega) (by grind)
  have h14 := lemma_sum_over_zq set v message 8 8 (by omega) (by grind)
  let m : Seq (Seq Int) := mat_sub p c (mat_mul p b1 (transpose st))
  let f : Int → Int → Int := fun (i j : Int) => error p key_seed_se seed_se i j
  have h16 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → Seq.index (Seq.index m i) j = mod (Seq.index (Seq.index message i) j + f i j) (q p) := by
    intro i j h15
    have h17 := lemma_decrypted_entry set a st e s1 e1 e2 message i j (by assumption) (by grind) (by grind [vd]) (by omega) (by omega)
    assumption
  by_cases h18 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin p (error p key_seed_se seed_se i j)
  · have h19 := lemma_decode_encode set u f m (by assumption) (by assumption) (by assumption)
    have h21 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 ∧ ¬in_margin p (centered p (error p key_seed_se seed_se i j)) → bytes (decode p m) ≠ u := by
      intro i j h20
      have h22 := lemma_decode_outside_margin set u (f i j) m i j (by assumption) (by omega) (by omega) (by grind [decrypt]) (by grind [decrypt])
      assumption
    dsimp only
    rw [show encrypt (params set) (keygen_internal (params set) s key_seed_se z).1 u seed_se = _ from h4]
    exact ⟨h11, h14, fun _ => h19, h21⟩
  · have h24 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 ∧ ¬in_margin p (centered p (error p key_seed_se seed_se i j)) → bytes (decode p m) ≠ u := by
      intro i j h23
      have h25 := lemma_decode_outside_margin set u (f i j) m i j (by assumption) (by omega) (by omega) (by grind [decrypt]) (by grind [decrypt])
      assumption
    dsimp only
    rw [show encrypt (params set) (keygen_internal (params set) s key_seed_se z).1 u seed_se = _ from h4]
    exact ⟨h11, h14, fun h => absurd h h18, h24⟩

theorem lemma_correct (set : ParamSet) (s key_seed_se z u salt : Seq u8)
    (h1 : Seq.len s = (params set).len_sec / 8)
    (h2 : Seq.len u = (params set).len_sec / 8)
    (h3 : Seq.len salt = (params set).len_salt / 8)
    (h4 :
      let p : Params := params set
      let pk : Seq u8 := (keygen_internal p s key_seed_se z).1
      let seed_se : Seq u8 := (cut (derive p (shake p pk p.len_sec) u salt) (p.len_se / 8)).1
      ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin p (error p key_seed_se seed_se i j)) :
    (
    let p : Params := params set
    let t1 : Seq u8 × Seq u8 := keygen_internal p s key_seed_se z
    let pk : Seq u8 := t1.1
    let sk : Seq u8 := t1.2
    let t2 : Seq u8 × Seq u8 := encaps p pk u salt
    let c : Seq u8 := t2.1
    let ss : Seq u8 := t2.2
    decaps p c sk = ss) := by
  let p : Params := params set
  have hf := facts set p rfl
  let t3 : Seq u8 × Seq u8 := keygen_internal p s key_seed_se z
  let pk : Seq u8 := t3.1
  let sk : Seq u8 := t3.2
  let st : Seq (Seq Int) := (key_matrices p key_seed_se).1
  let pkh : Seq u8 := shake p pk p.len_sec
  let t4 : Seq u8 × Seq u8 := cut (derive p pkh u salt) (p.len_se / 8)
  let seed_se : Seq u8 := t4.1
  let k : Seq u8 := t4.2
  let t5 : Seq (Seq Int) × Seq (Seq Int) := encrypt p pk u seed_se
  let b1 : Seq (Seq Int) := t5.1
  let big_c : Seq (Seq Int) := t5.2
  let c1 : Seq u8 := pack p b1 8 p.n
  let c2 : Seq u8 := pack p big_c 8 8
  let c : Seq u8 := Seq.add (Seq.add c1 c2) salt
  have h5 := matrix_lemma_dimensions set
  have h6 := lemma_key_parts set s key_seed_se z
  have h7 := lemma_decrypts set s key_seed_se z u seed_se (by assumption)
  have h8 := lemma_encaps p pk u salt
  have h9 := lemma_unpack_pack set b1 8 p.n (by grind) (by omega)
  have h10 := lemma_unpack_pack set big_c 8 8 (by grind) (by omega)
  let d : Nat := p.log_q
  let n : Nat := p.n
  have h11 : d * 8 * n = d * n * 8 := by
    grind
  have h12 : Seq.len c1 = packed_len p ∧ Seq.len c2 = c2_len p := by grind
  let t6 : Seq u8 × Seq u8 := cut c (packed_len p)
  let front : Seq u8 := t6.1
  let rest : Seq u8 := t6.2
  have h13 : front = c1 := by exact congrArg Prod.fst ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12.1))
  have h14 : (cut rest (c2_len p)).1 = c2 := by rw [show rest = Seq.add c2 salt from congrArg Prod.snd ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12.1)), cut_of_add _ _ h12.2]
  have h15 : (cut rest (c2_len p)).2 = salt := by rw [show rest = Seq.add c2 salt from congrArg Prod.snd ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12.1)), cut_of_add _ _ h12.2]
  have h16 := lemma_decaps p c s pk (st_to_bytes p st) pkh (by grind) (by assumption) (by grind) (by grind)
  grind

theorem correct_lemma_correct_for_seed (set : ParamSet) (seed u salt : Seq u8)
    (h1 : Seq.len seed = seed_len (params set))
    (h2 : Seq.len u = (params set).len_sec / 8)
    (h3 : Seq.len salt = (params set).len_salt / 8)
    (h4 : noise_in_margin (params set) seed u salt) :
    (
    let p : Params := params set
    let t1 : Seq u8 × Seq u8 := keygen p seed
    let pk : Seq u8 := t1.1
    let sk : Seq u8 := t1.2
    let t2 : Seq u8 × Seq u8 := encaps p pk u salt
    let c : Seq u8 := t2.1
    let ss : Seq u8 := t2.2
    decaps p c sk = ss) := by
  let p : Params := params set
  have hf := facts set p rfl
  let t3 : Seq u8 × Seq u8 := cut seed (p.len_sec / 8)
  let s : Seq u8 := t3.1
  let rest : Seq u8 := t3.2
  let t4 : Seq u8 × Seq u8 := cut rest (p.len_se / 8)
  let seed_se : Seq u8 := t4.1
  let z : Seq u8 := t4.2
  let pk : Seq u8 := (keygen_internal p s seed_se z).1
  have h5 : (keygen p seed).1 = pk := by grind [vd]
  let coins : Seq u8 := (cut (derive p (shake p pk p.len_sec) u salt) (p.len_se / 8)).1
  have h7 : ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin p (error p seed_se coins i j) := by
    intro i j h6
    exact h4 i j h6
  have h8 := lemma_correct set s seed_se z u salt (by grind [cut, times_b, column]) (by assumption) (by assumption) (by assumption)
  assumption

theorem correct_lemma_fails_outside_margin (set : ParamSet) (seed u salt : Seq u8) (i j : Int)
    (h1 : Seq.len seed = seed_len (params set))
    (h2 : Seq.len u = (params set).len_sec / 8)
    (h3 : Seq.len salt = (params set).len_salt / 8)
    (h4 : 0 ≤ i ∧ i < 8)
    (h5 : 0 ≤ j ∧ j < 8)
    (h6 :
      let p : Params := params set
      let key_seed_se : Seq u8 := (cut (cut seed (p.len_sec / 8)).2 (p.len_se / 8)).1
      let seed_se : Seq u8 := (cut (derive p (shake p (keygen p seed).1 p.len_sec) u salt) (p.len_se / 8)).1
      ¬in_margin p (centered p (error p key_seed_se seed_se i j))) :
    (
    let p : Params := params set
    let t1 : Seq u8 × Seq u8 := keygen p seed
    let pk : Seq u8 := t1.1
    let sk : Seq u8 := t1.2
    let c : Seq u8 := (encaps p pk u salt).1
    decaps p c sk = shake p (Seq.add c (Seq.take seed ((p.len_sec / 8 : Nat) : Int))) p.len_sec ∨ (∃ (u1 : Seq u8), u1 ≠ u ∧ Seq.len u1 = Seq.len u ∧ (encaps p pk u1 salt).1 = c)) := by
  let p : Params := params set
  have hf := facts set p rfl
  let t2 : Seq u8 × Seq u8 := cut seed (p.len_sec / 8)
  let s : Seq u8 := t2.1
  let rest : Seq u8 := t2.2
  let t3 : Seq u8 × Seq u8 := cut rest (p.len_se / 8)
  let key_seed_se : Seq u8 := t3.1
  let z : Seq u8 := t3.2
  let t4 : Seq u8 × Seq u8 := keygen_internal p s key_seed_se z
  let pk : Seq u8 := t4.1
  let sk : Seq u8 := t4.2
  let st : Seq (Seq Int) := (key_matrices p key_seed_se).1
  let pkh : Seq u8 := shake p pk p.len_sec
  let seed_se : Seq u8 := (cut (derive p pkh u salt) (p.len_se / 8)).1
  let t5 : Seq (Seq Int) × Seq (Seq Int) := encrypt p pk u seed_se
  let b1 : Seq (Seq Int) := t5.1
  let big_c : Seq (Seq Int) := t5.2
  let c1 : Seq u8 := pack p b1 8 p.n
  let c2 : Seq u8 := pack p big_c 8 8
  let c : Seq u8 := Seq.add (Seq.add c1 c2) salt
  have h7 := matrix_lemma_dimensions set
  have h8 := lemma_key_parts set s key_seed_se z
  have h9 := lemma_decrypts set s key_seed_se z u seed_se (by assumption)
  have h10 := lemma_encaps p pk u salt
  have h11 := lemma_unpack_pack set b1 8 p.n (by grind) (by omega)
  have h12 := lemma_unpack_pack set big_c 8 8 (by grind) (by omega)
  let d : Nat := p.log_q
  let n : Nat := p.n
  have h13 : d * 8 * n = d * n * 8 := by
    grind
  let t6 : Seq u8 × Seq u8 := cut c (packed_len p)
  let front : Seq u8 := t6.1
  let back : Seq u8 := t6.2
  have h12' : Seq.len c1 = packed_len p ∧ Seq.len c2 = c2_len p := by
    unfold packed_len c2_len; rw [hf.1]; exact ⟨h11.1.trans (congrArg (· / 8) h13), h12.1⟩
  have h14 : front = c1 := by exact congrArg Prod.fst ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12'.1))
  have h15 : (cut back (c2_len p)).1 = c2 := by rw [show back = Seq.add c2 salt from congrArg Prod.snd ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12'.1)), cut_of_add _ _ h12'.2]
  have h16 : (cut back (c2_len p)).2 = salt := by rw [show back = Seq.add c2 salt from congrArg Prod.snd ((congrArg (cut · _) (add_assoc' ..)).trans (cut_of_add _ _ h12'.1)), cut_of_add _ _ h12'.2]
  have h17 := lemma_decaps p c s pk (st_to_bytes p st) pkh 
    (by simp only [c, Seq.len_add, h12'.1, h12'.2, h3]; rfl) (len_cut _ (h1 ▸ (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) h8.1 h8.2.2.2.2.2.1
  let u1 : Seq u8 := decrypt p st b1 big_c
  have hc : (encaps p pk u salt).1 = c := by
    rw [h10]; show Seq.add (Seq.add (pack p b1 p.n_hat p.n) (pack p big_c p.n_hat p.n_hat)) salt = c; rw [hf.1]
  have e1 : unpack p (cut c (packed_len p)).1 p.n_hat p.n = b1 := by
    rw [show (cut c (packed_len p)).1 = c1 from h14, hf.1]; exact h11.2
  have e2 : unpack p (cut (cut c (packed_len p)).2 (c2_len p)).1 p.n_hat p.n_hat = big_c := by
    rw [show (cut (cut c (packed_len p)).2 (c2_len p)).1 = c2 from h15, hf.1]; exact h12.2
  dsimp only at h17
  rw [e1, e2, show (cut (cut c (packed_len p)).2 (c2_len p)).2 = salt from h16,
    show st_from_bytes p (st_to_bytes p st) = st from h8.2.2.2.2.2.2,
    ← show sk = Seq.add (Seq.add (Seq.add s pk) (st_to_bytes p st)) pkh from h8.2.2.2.1] at h17
  show decaps p (encaps p pk u salt).1 sk = shake p (Seq.add (encaps p pk u salt).1 s) p.len_sec ∨
    ∃ u1, u1 ≠ u ∧ Seq.len u1 = Seq.len u ∧ (encaps p pk u1 salt).1 = (encaps p pk u salt).1
  rw [hc]
  by_cases h18 : (b1, big_c) = encrypt p pk u1 (cut (derive p pkh u1 salt) (p.len_se / 8)).1
  · have h19 := lemma_encaps p pk u1 salt
    have h20 : Seq.len u1 = Seq.len u := by
      have h21 : (Seq.len (decode p (mat_sub p big_c (mat_mul p b1 (transpose st)))) : Int) = times_b set 64 :=
        lemma_decode_len set _
      have := lemma_bytes_len (decode p (mat_sub p big_c (mat_mul p b1 (transpose st))))
      have e : Seq.len u1 = Seq.len (decode p (mat_sub p big_c (mat_mul p b1 (transpose st)))) / 8 := this
      have h2' : Seq.len u = p.len_sec / 8 := h2
      rw [e, h2']
      generalize Seq.len (decode p (mat_sub p big_c (mat_mul p b1 (transpose st)))) = l at h21 ⊢
      rcases hf.2.2.2.2.2.2 with ⟨hl, -, -, -, -, hs, -⟩ | ⟨hl, -, -, -, -, hs, -⟩ | ⟨hl, -, -, -, -, hs, -⟩ <;>
        rw [times_b, hl] at h21 <;> simp only [column] at h21 <;> rw [hs] <;> omega
    have h22 : (encaps p pk u1 salt).1 = c := by
      rw [h19]; dsimp only; rw [← h18, hf.1]
    exact .inr ⟨u1, h9.2.2.2 i j ⟨h4.1, h4.2, h5.1, h5.2, h6⟩, h20, h22⟩
  · left
    rw [h17, if_neg fun h => h18 (Prod.ext h.1 h.2)]

theorem correct_lemma_accepts_only_encapsulations (set : ParamSet) (sk c : Seq u8)
    (h1 : Seq.len sk = sk_len (params set))
    (h2 : (sk_parts (params set) sk).2.2.2 = shake (params set) (sk_parts (params set) sk).2.1 (params set).len_sec)
    (h3 : Seq.len c = ct_len (params set)) :
    (
    let p : Params := params set
    let t1 : Seq u8 × Seq u8 × Seq u8 × Seq u8 := sk_parts p sk
    let s : Seq u8 := t1.1
    let pk : Seq u8 := t1.2.1
    let salt : Seq u8 := Seq.skip c ((packed_len p + c2_len p : Nat) : Int)
    (∃ (u : Seq u8), Seq.len u = p.len_sec / 8 ∧ encaps p pk u salt = (c, decaps p c sk)) ∨ decaps p c sk = shake p (Seq.add c s) p.len_sec) := by
  let p : Params := params set
  have hf := facts set p rfl
  let t2 : Seq u8 × Seq u8 × Seq u8 × Seq u8 := sk_parts p sk
  let s : Seq u8 := t2.1
  let pk : Seq u8 := t2.2.1
  let st : Seq u8 := t2.2.2.1
  let pkh : Seq u8 := t2.2.2.2
  have h4 : sk = Seq.add (Seq.add (Seq.add s pk) st) pkh := by (apply Seq.ext <;> grind [vd])
  have h5 := lemma_params set
  have h6 := lemma_sizes set
  have h7 := lemma_decaps p c s pk st pkh (by assumption) (by grind [vd]) (by grind [vd]) (by grind [vd])
  let t3 : Seq u8 × Seq u8 := cut c (packed_len p)
  let c1 : Seq u8 := t3.1
  let rest : Seq u8 := t3.2
  let t4 : Seq u8 × Seq u8 := cut rest (c2_len p)
  let c2 : Seq u8 := t4.1
  let salt : Seq u8 := t4.2
  have h8 : salt = Seq.skip c ((packed_len p + c2_len p : Nat) : Int) := by (apply Seq.ext <;> grind [vd])
  let b1 : Seq (Seq Int) := unpack p c1 p.n_hat p.n
  let big_c : Seq (Seq Int) := unpack p c2 p.n_hat p.n_hat
  let u : Seq u8 := decrypt p (st_from_bytes p st) b1 big_c
  let t5 : Seq u8 × Seq u8 := cut (derive p pkh u salt) (p.len_se / 8)
  let seed_se : Seq u8 := t5.1
  let k : Seq u8 := t5.2
  by_cases h9 : (b1, big_c) = encrypt p pk u seed_se
  · have h10 : (p.log_q * 8 * p.n = p.log_q * p.n * 8 ∧ p.log_q * 8 * 8 = p.log_q * ((8 : Nat) * 8)) := by
      grind
    have h11 := lemma_pack_unpack set c1 8 p.n (by grind [vd])
    have h12 := lemma_pack_unpack set c2 8 8 (by grind [cut, times_b, column])
    have h13 := lemma_encaps p pk u salt
    have h14 : Seq.add (Seq.add c1 c2) salt = c := by (apply Seq.ext <;> grind [cut, sk_parts])
    have h15 : Seq.len u = p.len_sec / 8 := by
      let m : Seq (Seq Int) := mat_sub p big_c (mat_mul p b1 (transpose (st_from_bytes p st)))
      have h16 := lemma_decode_len set m
      have := lemma_bytes_len (decode p m)
      simp only [u, decrypt]; rw [this]; clear h7 h9 h13; by_level
    have h17 : encaps p pk u salt = (c, decaps p c sk) := by grind
    grind
  · grind

end FrodoAsm.Verus.Kem
