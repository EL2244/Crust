import Rust.Proof.Math.Adding
import Rust.Proof.Math.Packing
import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Sponge
import Rust.Proof.Math.Sums
import Rust.Proof.Math.Tiles
import Rust.Proof.Math.Words
import Rust.Proof.Math.Splice

/-! The lemmas of the Verus module frodo::math::tail. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_given_more (start : Seq u64) (r len : Nat) (x : Seq u64) (more total : Nat)
    (h1 : r = 136 ∨ r = 168)
    (h2 : has_given start r (len : Int) x)
    (h3 : mod (more : Int) (r : Int) = 0)
    (h4 : mod (total : Int) (r : Int) = 0)
    (h5 : len + more ≤ total) :
    has_given start r ((len + more : Nat) : Int) (iter_p x (asNat (div (more : Int) (r : Int)))) ∧
    squeezed x r more = Seq.subrange (squeezed start r total) (len : Int) ((len + more : Nat) : Int) := by
  have h6 := lemma_given start r (len : Int) x (by assumption)
  have h7 := lemma_whole_difference 0 (more : Int) (r : Int) (by omega) (by grind) (by assumption)
  have h8 := lemma_whole_difference (len : Int) (0 - (more : Int)) (r : Int) (by omega) (by omega) (by assumption)
  have h9 := lemma_whole_difference (total : Int) ((len + more : Nat) : Int) (r : Int) (by omega) (by assumption) (by grind)
  let left_ : Nat := asNat ((total : Int) - (len : Int) - (more : Int))
  have h10 := lemma_squeezed_append start r len more (by assumption) (by omega) (by assumption)
  have h11 := lemma_squeezed_append start r (len + more) left_ (by assumption) (by grind) (by grind)
  have h12 := lemma_squeezed_len start r len
  have h13 := lemma_squeezed_len x r more
  let front : Seq u8 := squeezed start r len
  let part : Seq u8 := squeezed x r more
  let back : Seq u8 := squeezed (iter_p start (asNat (div ((len + more : Nat) : Int) (r : Int)))) r left_
  have h14 : part = Seq.subrange (Seq.add (Seq.add front part) back) (len : Int) ((len + more : Nat) : Int) := by (apply Seq.ext <;> grind [vd])
  refine ⟨?_, ?_⟩
  · grind [has_given]
  · grind [has_given]

theorem lemma_taken_more (start : Seq u64) (r : Nat) (input : Seq u8) (len : Int) (y : Seq u64) (more : Nat)
    (h1 : r = 136 ∨ r = 168)
    (h2 : has_taken start r input len y)
    (h3 : mod (more : Int) (r : Int) = 0)
    (h4 : len + (more : Int) ≤ (Seq.len input : Int)) :
    has_taken start r input (len + (more : Int)) (absorb_blocks y (Seq.subrange input len (len + (more : Int))) r) := by
  have h5 := lemma_taken start r input len y (by assumption)
  have h6 := lemma_whole_difference 0 (more : Int) (r : Int) (by omega) (by grind) (by assumption)
  have h7 := lemma_whole_difference len (0 - (more : Int)) (r : Int) (by omega) (by omega) (by assumption)
  let part : Seq u8 := Seq.subrange input len (len + (more : Int))
  have h8 := lemma_absorb_blocks_append start (Seq.take input len) part r (by omega) (by grind)
  have h9 : Seq.add (Seq.take input len) part = Seq.take input (len + (more : Int)) := by (apply Seq.ext <;> grind [vd])
  grind [has_taken]

theorem lemma_tail_start (p : Params) (e product out message : Seq u8) (offset : Int) :
    sums_below e product out 0 ∧
    packed_upto p out message offset 0 := by
  refine ⟨?_, ?_⟩
  · grind [sums_below, packed_upto]
  · grind [vd, sums_below, packed_upto]

theorem lemma_part_len (p : Params) (n1 n2 : Nat)
    (h1 : p.log_q = 15 ∨ p.log_q = 16)
    (h2 : n1 = 8) :
    8 * packed_width p (n2 : Int) = ((p.log_q * (n1 * n2) : Nat) : Int) ∧
    n1 * n2 = 8 * n2 := by
  let d : Nat := p.log_q
  let w : Int := packed_width p (n2 : Int)
  have h3 : (8 * w = ((d * (n1 * n2) : Nat) : Int) ∧ n1 * n2 = 8 * n2) := by
    have h4 : n1 = 8 := by assumption
    have h5 : d = 15 ∧ w = ((15 * n2 : Nat) : Int) ∨ d = 16 ∧ w = ((16 * n2 : Nat) : Int) := by grind [vd]
    grind
  refine ⟨?_, ?_⟩
  · grind
  · omega

theorem lemma_same_words (before after : Seq u8) (groups : Int)
    (h1 : 0 ≤ 16 * groups ∧ 16 * groups ≤ (Seq.len before : Int))
    (h2 : 16 * groups ≤ (Seq.len after : Int))
    (h3 : Seq.take after (16 * groups) = Seq.take before (16 * groups)) :
    (∀ (i : Int), 0 ≤ i ∧ i < 8 * groups → word after i = word before i) := by
  let x : Seq u8 := Seq.take after (16 * groups)
  let y : Seq u8 := Seq.take before (16 * groups)
  have h5 : ∀ (i : Int), 0 ≤ i ∧ i < 8 * groups → word after i = word before i := by
    intro i h4
    have h6 : word after i = word x i := by grind [vd]
    have h7 : word before i = word y i := by grind [vd]
    grind
  assumption

theorem lemma_sums_same (e product before after : Seq u8) (groups : Int)
    (h1 : 0 ≤ 16 * groups ∧ 16 * groups ≤ (Seq.len before : Int))
    (h2 : 16 * groups ≤ (Seq.len after : Int))
    (h3 : Seq.take after (16 * groups) = Seq.take before (16 * groups))
    (h4 : sums_below e product before (8 * groups)) :
    sums_below e product after (8 * groups) := by
  have h5 := lemma_same_words before after groups (by assumption) (by assumption) (by assumption)
  grind [sums_below]

theorem lemma_packed_words (p : Params) (before after message : Seq u8) (offset groups : Int)
    (h1 : 0 ≤ 16 * groups ∧ 16 * groups ≤ (Seq.len before : Int))
    (h2 : 16 * groups ≤ (Seq.len after : Int))
    (h3 : Seq.take after (16 * groups) = Seq.take before (16 * groups))
    (h4 : packed_upto p before message offset groups) :
    packed_upto p after message offset groups := by
  have h5 := lemma_same_words before after groups (by assumption) (by assumption) (by assumption)
  grind [vd, packed_upto]

theorem lemma_sums_more (cdf raw product out : Seq u8) (from_ to_ : Int) (sampled : Seq u8)
    (h1 : 0 ≤ from_ ∧ from_ ≤ to_)
    (h2 : 16 * to_ ≤ (Seq.len raw : Int))
    (h3 : 16 * to_ ≤ (Seq.len product : Int))
    (h4 : 16 * to_ ≤ (Seq.len out : Int))
    (h5 : sums_below (samples_of cdf raw) product out (8 * from_))
    (h6 : samples cdf (Seq.subrange raw (16 * from_) (16 * to_)) sampled)
    (h7 : sums_below sampled (Seq.subrange product (16 * from_) (16 * to_)) (Seq.subrange out (16 * from_) (16 * to_)) (8 * (to_ - from_))) :
    sums_below (samples_of cdf raw) product out (8 * to_) := by
  let e : Seq u8 := samples_of cdf raw
  let x : Seq u8 := Seq.subrange raw (16 * from_) (16 * to_)
  let y : Seq u8 := Seq.subrange product (16 * from_) (16 * to_)
  let z : Seq u8 := Seq.subrange out (16 * from_) (16 * to_)
  have h8 := lemma_samples_of cdf raw
  have h10 : ∀ (i : Int), 0 ≤ i ∧ i < 8 * to_ → word out i = (word e i + word product i) % 65536 := by
    intro i h9
    by_cases h11 : i ≥ 8 * from_
    · let h : Int := i - 8 * from_
      have h12 : word z h = word out i ∧ word y h = word product i ∧ word x h = word raw i := by grind [vd, sums_below]
      have h13 : word sampled h = word e i := by
        have hp := Seq.len_subrange raw (16 * from_) (16 * to_) (by omega) (by omega) (by omega)
        rw [h6.2 h (by omega), h8.1.2 i (by omega), ← h12.2.2]
      grind [sums_below]
    · grind [sums_below]
  assumption

theorem lemma_packed_more (p : Params) (words before after : Seq u8) (offset from_ to_ : Int) (out : Seq u8)
    (h1 : p.log_q = 15 ∨ p.log_q = 16)
    (h2 : 0 ≤ offset)
    (h3 : 0 ≤ from_ ∧ from_ ≤ to_)
    (h4 : 16 * to_ ≤ (Seq.len words : Int))
    (h5 : (Seq.len out : Int) = packed_width p (to_ - from_))
    (h6 : offset + packed_width p to_ ≤ (Seq.len before : Int))
    (h7 : after = Seq.add (Seq.add (Seq.take before (offset + packed_width p from_)) out) (Seq.skip before (offset + packed_width p to_)))
    (h8 : packed_upto p words before offset from_)
    (h9 : holds_fields p (Seq.subrange words (16 * from_) (16 * to_)) out (8 * (to_ - from_))) :
    packed_upto p words after offset to_ := by
  let d : Nat := p.log_q
  let x : Seq u8 := Seq.skip before offset
  let y : Seq u8 := Seq.skip after offset
  let at_ : Int := packed_width p from_
  let len : Int := (Seq.len out : Int)
  let m : Int := to_ - from_
  let part : Seq u8 := Seq.subrange words (16 * from_) (16 * to_)
  have w : 0 ≤ at_ ∧ at_ + len = packed_width p to_ := by
    simp only [at_, len, h5, packed_width]; split <;> omega
  have lx : (Seq.len x : Int) = Seq.len before - offset := len_skip _ h2 (by omega)
  have ly : at_ + len ≤ Seq.len y := by
    rw [show y = _ from congrArg (Seq.skip · offset) h7]; exact len_skip_splice _ _ _ h2 w.1 (by omega)
  have h10 : Seq.subrange y 0 at_ = Seq.subrange x 0 at_ := by rw [show y = _ from congrArg (Seq.skip · offset) h7]; exact front_splice _ _ _ h2 w.1 (by omega)
  have h11 : Seq.subrange y at_ (at_ + len) = out := by rw [show y = _ from congrArg (Seq.skip · offset) h7]; exact inner_splice _ _ _ h2 w.1 (by omega)
  have h13 : ∀ (e : Int), 0 ≤ e ∧ e < 8 * to_ → mod (word words e) (q p) = field d y e := by
    intro e h12
    by_cases h14 : e < 8 * from_
    · have h15 : ((e + 1) * (d : Int) ≤ 8 * at_ ∧ 0 * d = 0) := by
        have h16 : e + 1 ≤ 8 * from_ := by assumption
        have h17 : d = 15 ∧ at_ = 15 * from_ ∨ d = 16 ∧ at_ = 16 * from_ := by grind [vd, packed_upto]
        grind
      have h18 := tiles_lemma_field_window d x 0 at_ 0 e (by omega) (by grind [packed_upto]) (by omega) (by omega) (by omega) (by omega)
      have h19 := tiles_lemma_field_window d y 0 at_ 0 e (by omega) (by grind [packed_upto]) (by omega) (by omega) (by omega) (by omega)
      grind [vd, packed_upto]
    · let h : Int := e - 8 * from_
      have h20 : ((h + 1) * (d : Int) ≤ 8 * len ∧ 8 * at_ = 8 * from_ * (d : Int)) := by
        have h21 : h + 1 ≤ 8 * m := by omega
        have h22 : d = 15 ∧ at_ = 15 * from_ ∧ len = 15 * m ∨ d = 16 ∧ at_ = 16 * from_ ∧ len = 16 * m := by 
          simp only [d, at_, len, m, h5, packed_width]; split <;> omega
        grind
      have h23 := tiles_lemma_field_window d y at_ len (8 * from_) h (by grind [packed_upto]) (by omega) (by omega) (by omega) (by omega) (by omega)
      have h24 : word words e = word part h := by grind [vd, packed_upto]
      grind [vd, packed_upto]
  assumption

theorem lemma_packed_all (p : Params) (words message : Seq u8) (offset : Int) (n1 n2 : Nat)
    (h1 : 0 ≤ offset ∧ offset ≤ (Seq.len message : Int))
    (h2 : n1 * n2 = 8 * p.n)
    (h3 : 8 * ((Seq.len message : Int) - offset) = ((p.log_q * (n1 * n2) : Nat) : Int))
    (h4 : packed_upto p words message offset (p.n : Int)) :
    Seq.skip message offset = pack p (mat p words n1 n2) n1 n2 := by
  have h5 := lemma_holds_fields p words (Seq.skip message offset) n1 n2 (by grind [packed_upto]) (by grind [packed_upto])
  grind [packed_upto]

theorem lemma_sums_sa (n : Nat) (a : Int → Int → Int) (s product e sum : Seq u8)
    (h1 : is_sa false n a s product)
    (h2 : sums_below e product sum (8 * (n : Int))) :
    adds_sa n a s e sum := by
  have h4 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word sum (k * (n : Int) + j) = (word e (k * (n : Int) + j) + word product (place false n k j)) % 65536 := by
    intro k j h3
    have h5 := sums_lemma_index k j 8 n (by omega) (by omega)
    grind [vd, sums_below]
  have h6 := lemma_added_sa false n a s product e sum (by assumption) (by assumption)
  assumption

theorem lemma_samples_unique (cdf raw x : Seq u8)
    (h1 : Seq.len raw % 2 = 0)
    (h2 : samples cdf raw x) :
    x = samples_of cdf raw := by
  let y : Seq u8 := samples_of cdf raw
  have h3 := lemma_samples_of cdf raw
  have h5 : ∀ (t : Int), 0 ≤ t ∧ t < (Seq.len raw : Int) → Seq.index x t = Seq.index y t := by
    intro t h4
    have h6 : word x (t / 2) = word y (t / 2) := by rw [h2.2 _ (by omega), h3.1.2 _ (by omega)]
    have a := (Seq.index x (2 * (t / 2))).isLt
    have b := (Seq.index y (2 * (t / 2))).isLt
    unfold word at h6
    apply BitVec.eq_of_toNat_eq
    rcases (by omega : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1) with e | e <;> rw [e] <;> omega
  have h7 : x = y := by (apply Seq.ext <;> grind [vd, samples])
  assumption

end FrodoAsm.Verus.Kem
