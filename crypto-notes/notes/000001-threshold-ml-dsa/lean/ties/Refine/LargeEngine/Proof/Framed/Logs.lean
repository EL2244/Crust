import Refine.LargeEngine.Proof.Framed.Echelon
import Refine.LargeEngine.Proof.Weighs.Loops
import Refine.SeedEngine.Proof.Small.Field
/-! # Logarithms in the field of the points modulo 2 -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


/-- The element with the binary digits of a, and a generator of the units. -/
abbrev byt (a : ℕ) : Pt .Bit := digits (zed .Bit) a
def gen3 : Pt .Bit := 1 + zed .Bit
def IsByte (a : U8) (y : Pt .Bit) : Prop := byt a.val = y
theorem bit_ne : Ring.Bit ≠ .Q := by simp
theorem one_ne_bit : (1 : Pt .Bit) ≠ 0 := fun e => by
  have := coord_one_mod (ρ := .Bit) (N := size .Bit) 0
  rw [e, coord_zero_mod, if_pos rfl] at this
  exact one_ne this.symm
instance : CharP (Pt .Bit) 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_bit two_bit
instance : Nontrivial (Pt .Bit) := ⟨_, _, one_ne_bit⟩
theorem lt_byte (a : U8) : a.val < 256 := a.hBounds
theorem byt_xor (a b : U8) : byt (a ^^^ b).val = byt a.val - byt b.val := by rw [UScalar.val_xor, byt, digits_xor, CharTwo.sub_eq_add]
theorem byt_inj {a b : ℕ} (ha : a < 256) (hb : b < 256) (e : byt a = byt b) : a = b := by
  by_contra c
  exact (unit_digits bit_ne ha hb c).ne_zero (sub_eq_zero.2 e)
theorem coord_digits {σ : Ring} (h : σ ≠ .Q) {a c : ℕ} (ha : a < 256) (hc : c < 8) : coord σ (digits (zed σ) a) c = ((a.testBit c).toNat : ℕ) := by
  have := one_lt_pub σ
  have := Bool.toNat_le (a.testBit c)
  rw [← elem_digits h ha, coord_elem _ (coords_eq h ▸ hc), Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## The powers of the generator -/
def next (a : ℕ) : ℕ := a ^^^ (a * 2 % 256 ^^^ if a / 128 = 1 then 27 else 0)
theorem byt_next {a : ℕ} (h : a < 256) : byt (next a) = byt a * gen3 := by
  have e := digits_shift (zed .Bit) a 1
  have e8 : zed .Bit ^ 8 = byt 27 := by
    rw [zed_eight bit_ne, CharTwo.neg_eq, byt, digits_eq _ (w := 5) (by norm_num)]
    simp [sum_range_succ, Nat.testBit]; ring
  rw [pow_one, pow_one, ← Nat.mod_add_div (a * 2) (2 ^ 8), digits_add _ (Nat.mod_lt _ (by norm_num)), e8] at e
  rw [next, byt, digits_xor, digits_xor, gen3, mul_add, mul_one, ← e]
  split
  · rw [show a * 2 / 2 ^ 8 = 1 by omega, SeedEngine.Proof.digits_one, mul_one]; rfl
  · rw [show a * 2 / 2 ^ 8 = 0 by omega]; simp
theorem next_lt : ∀ a < 256, next a < 256 := by decide +kernel
theorem powers (i : ℕ) : next^[i] 1 < 256 ∧ byt (next^[i] 1) = gen3 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', byt_next ih.1, ih.2, pow_succ]; exact ⟨next_lt _ ih.1, rfl⟩
theorem all_met : ∀ a < 256, a ≠ 0 → a ∈ List.iterate next 1 255 := by decide +kernel
theorem covered {a : ℕ} (h : a < 256) (z : a ≠ 0) : ∃ i < 255, byt a = gen3 ^ i := by
  obtain ⟨i, hi, e⟩ := List.mem_iterate.1 (all_met a h z)
  exact ⟨i, hi, e ▸ (powers i).2⟩
theorem gen3_order : gen3 ^ 255 = 1 := by rw [← (powers 255).2, show next^[255] 1 = 1 by decide +kernel, byt, SeedEngine.Proof.digits_one]
theorem gen3_unit (i : ℕ) : IsUnit (gen3 ^ i) := (IsUnit.of_pow_eq_one gen3_order (by norm_num)).pow i
theorem gen3_mod (i : ℕ) : gen3 ^ (i % 255) = gen3 ^ i := (pow_eq_pow_mod i gen3_order).symm

/-- The tables of powers and of logarithms. -/
structure IsLogs (x : supply.Logs) : Prop where
  exp : ∀ i < 255, IsByte x.exp.val[i]! (gen3 ^ i)
  small : ∀ a < 256, x.log.val[a]!.val < 255
  zero : x.log.val[0]!.val = 0
  log : ∀ a < 256, a ≠ 0 → gen3 ^ x.log.val[a]!.val = byt a
theorem double_byte {e : seed_engine.small.Small} (he : IsSmall e 8) (a : U8) :
    seed_engine.small.Small.double e a ⦃ r => IsByte r (zed .Bit * byt a.val) ⦄ := by
  refine spec_mono (double_spec e a he ⟨lt_byte a, rfl⟩) fun r h => ?_
  have z : redG eight le_rfl (inG 8 1 r.val - genG 8 1 * inG 8 1 a.val) = 0 := by
    rw [map_sub, map_mul, redG_gen, redG_inG, redG_inG, h.2, sub_self]
  obtain ⟨y, e⟩ := ker_G eight le_rfl z
  rw [show (2 : GR 8 1) = 0 from two_bit, zero_mul] at e
  exact sub_eq_zero.1 e
theorem logs_new : supply.Logs.new ⦃ r => IsLogs r ⦄ := by
  unfold supply.Logs.new supply.Logs.new_loop
  refine spec_bind (of_spec 16#usize) fun e he => spec_bind (Pₘ := fun r => IsLogs ⟨r.1, r.2⟩) ?_ fun r h => (spec_ok _).2 h
  refine index_loop _ (fun k (s : Array Usize 256#usize × Array U8 255#usize × U8) => IsByte s.2.2 (gen3 ^ k) ∧
    (∀ i < k, IsByte s.2.1.val[i]! (gen3 ^ i)) ∧ (∀ a < 256, s.1.val[a]!.val < 255) ∧ s.1.val[0]!.val = 0 ∧
    ∀ a < 256, ∀ i < k, byt a = gen3 ^ i → gen3 ^ s.1.val[a]!.val = byt a) _ _ _ _ (by simp)
    ⟨by simp [IsByte], fun _ h => absurd h (Nat.not_lt_zero _), fun a ha => ?h1, ?h2, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?h3 ?h4
  case h1 => dsimp only; rw [Array.repeat_val, Gauss.bang_replicate _ (by exact ha)]; decide
  case h2 => dsimp only; rw [Array.repeat_val, Gauss.bang_replicate _ (by decide)]; rfl
  · rintro i it it' ⟨lg, ex, x⟩ hi nx ⟨p1, p2, p3, p4, p5⟩
    have hi : i.val < 255 := hi
    have lx := lt_byte x
    dsimp only at p1 p2 p3 p4 p5
    simp only [supply.Logs.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift, aput ex i x hi,
      aput lg (UScalar.cast .Usize x) i (show _ < 256 by simpa using lx)]
    refine spec_bind (double_byte he x) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_, fun j hj => ?_, fun a ha => ?_, ?_, fun a ha j hj e => ?_⟩
    all_goals dsimp only
    · rw [IsByte, byt_xor, hy, p1, pow_succ, gen3, CharTwo.sub_eq_add]; ring
    · rw [Array.set_val_eq, bang_set _ (by simpa using hi)]
      split
      · subst_vars; exact p1
      · exact p2 j (by omega)
    all_goals rw [Array.set_val_eq, U8.cast_Usize_val_eq, bang_set _ (by simpa using lx)]; split
    · exact hi
    · exact p3 a ha
    · rename_i c
      exact absurd (by rw [← p1, ← c]; exact digits_zero _) (gen3_unit i.val).ne_zero
    · exact p4
    · subst_vars; exact p1.symm
    · rename_i c
      refine p5 a ha j (lt_of_le_of_ne (by omega) fun e' => c (byt_inj ha lx ?_)) e
      rw [e, e', p1]
  · rintro it it' ⟨lg, ex, x⟩ nx ⟨-, p2, p3, p4, p5⟩
    simp only [supply.Logs.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p2, p3, p4, fun a ha z => (covered ha z).elim fun i h => p5 a ha i h.1 h.2⟩

variable {x : supply.Logs} (h : IsLogs x)
include h
/-- The logarithm of a byte, with 0 for the byte 0. -/
theorem log_at (a : U8) : ∃ l : Usize, Array.index_usize x.log (UScalar.cast .Usize a) = ok l ∧ l.val < 255 ∧
    gen3 ^ l.val = if byt a.val = 0 then 1 else byt a.val := by
  have la := lt_byte a
  refine ⟨_, aget _ _ (show _ < 256 by simpa using la), by simpa using h.small _ la, ?_⟩
  rw [U8.cast_Usize_val_eq]
  split
  · rename_i e
    rw [byt_inj la (by omega) (e.trans (digits_zero _).symm), h.zero, pow_zero]
  · rename_i e
    exact h.log _ la fun z => e (by rw [z]; exact digits_zero _)
theorem exp_at (i : Usize) : (i % 255#usize : Result Usize) ⦃ k => ∃ a, Array.index_usize x.exp k = ok a ∧ IsByte a (gen3 ^ i.val) ⦄ := by
  step as ⟨k, e⟩
  have : k.val < 255 := by omega
  exact ⟨_, aget _ _ this, by rw [← gen3_mod, ← e]; exact h.exp _ this⟩
theorem logs_mul {a b : U8} {y z} (ha : IsByte a y) (hb : IsByte b z) : supply.Logs.mul x a b ⦃ r => IsByte r (y * z) ⦄ := by
  unfold supply.Logs.mul
  split
  · rename_i e
    rw [← show _ = y from ha, e]; simp [IsByte]
  split
  · rename_i e
    rw [← show _ = z from hb, e]; simp [IsByte]
  rename_i na nb
  obtain ⟨l, el, hl, gl⟩ := log_at h a
  obtain ⟨m, em, hm, gm⟩ := log_at h b
  rw [if_neg fun e => na ((eq_val _ _).2 (byt_inj (lt_byte a) (lt_byte _) (e.trans (digits_zero _).symm)))] at gl
  rw [if_neg fun e => nb ((eq_val _ _).2 (byt_inj (lt_byte b) (lt_byte _) (e.trans (digits_zero _).symm)))] at gm
  simp only [lift, bind_tc_ok, el, em]
  step as ⟨s, es⟩
  refine spec_bind (exp_at h s) fun k ⟨r, e, hr⟩ => ?_
  rw [e, spec_ok]
  rwa [es, pow_add, gl, gm, ha, hb] at hr
/-- The product of y - n over the nodes n other than y. -/
def apart (N : List (Pt .Bit)) (y : Pt .Bit) : Pt .Bit := ∏ i ∈ range N.length, if N.getD i 0 = y then 1 else y - N.getD i 0
theorem logs_product {nodes : Slice U8} {N} (hN : List.Forall₂ IsByte nodes.val N) (cap : N.length ≤ 512) {a : U8} {y} (ha : IsByte a y) :
    supply.Logs.product x nodes a ⦃ r => r.val < 255 ∧ gen3 ^ r.val = apart N y ⦄ := by
  have l := hN.length_eq
  unfold supply.Logs.product supply.Logs.product_loop
  refine spec_bind (Pₘ := fun r => gen3 ^ r.val = apart N y) ?_ fun r hr => ?_
  · refine index_loop _ (fun k (s : Usize) => s.val ≤ 255 * k ∧ gen3 ^ s.val = ∏ i ∈ range k, if N.getD i 0 = y then 1 else y - N.getD i 0)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi nx ⟨p1, p2⟩
      have hi : i.val < N.length := by simpa [l] using hi
      obtain ⟨m, em, hm, gm⟩ := log_at h (nodes.val[i.val]! ^^^ a)
      simp only [supply.Logs.product_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget nodes i (by omega), lift, em]
      refine spec_bind (Usize.add_spec (by have := @usize_big; omega)) fun o e => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [e, pow_add, p2, prod_range_succ, gm, byt_xor, forall₂_at hN hi 0, ha]
      exact congrArg _ (if_congr sub_eq_zero rfl (by rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]))
    · rintro it it' s nx ⟨-, p⟩
      simp only [supply.Logs.product_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [p, apart, ← l]; rfl⟩
  · step as ⟨k, e⟩
    exact ⟨by omega, by rw [e, gen3_mod, hr]⟩
omit h
/-- A weight from three logarithms. -/
theorem weight_log {N : List (Pt .Bit)} {y : Pt .Bit} {j a b c e : ℕ} (hj : j < N.length) (hy : ∀ i < N.length, IsUnit (y - N.getD i 0))
    (hN : ∀ i < N.length, i ≠ j → IsUnit (N.getD j 0 - N.getD i 0)) (ha : gen3 ^ a = apart N y) (hb : gen3 ^ b = y - N.getD j 0)
    (hc : gen3 ^ c = apart N (N.getD j 0)) (he : e + b + c = a + 510) : gen3 ^ e = weightAt N y j := by
  have e1 : apart N y = (y - N.getD j 0) * ∏ i ∈ (range N.length).erase j, (y - N.getD i 0) := by
    rw [mul_prod_erase _ (fun i => y - N.getD i 0) (mem_range.2 hj)]
    exact prod_congr rfl fun i hi => if_neg fun e => (hy i (mem_range.1 hi)).ne_zero (sub_eq_zero.2 e.symm)
  have e2 : apart N (N.getD j 0) = ∏ i ∈ (range N.length).erase j, (N.getD j 0 - N.getD i 0) := by
    rw [apart, ← mul_prod_erase _ _ (mem_range.2 hj), if_pos rfl, one_mul]
    exact prod_congr rfl fun i hi => if_neg fun e =>
      (hN i (mem_range.1 (mem_of_mem_erase hi)) (ne_of_mem_erase hi)).ne_zero (sub_eq_zero.2 e.symm)
  have key : gen3 ^ e * gen3 ^ b * gen3 ^ c = gen3 ^ a := by
    rw [← pow_add, ← pow_add, he, pow_add, show 510 = 255 * 2 from rfl, pow_mul, gen3_order, one_pow, mul_one]
  rw [ha, e1, ← hb, mul_comm _ (gen3 ^ b), mul_assoc, (gen3_unit b).mul_right_inj] at key
  rw [weightAt, prod_mul_distrib, ← inverse_product, ← key, ← e2, ← hc, mul_assoc, Ring.mul_inverse_cancel _ (gen3_unit c), mul_one]

theorem byte_spec {a : Element} {y : Pt .Bit} (ha : IsElem .Bit a y) : supply.byte a ⦃ r => IsByte r y ⦄ := by
  unfold supply.byte supply.byte_loop
  refine index_loop _ (fun k (s : U8) => ∀ c, s.val.testBit c = (decide (c < k) && a.val[c]!.val.testBit 0)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi nx p
    have hi : i.val < 8 := hi
    simp only [supply.byte_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget a i hi, lift]
    step as ⟨v, hv⟩
    refine ⟨_, rfl, fun c => ?_⟩
    have := Nat.mod_lt a.val[i.val]!.val (show 0 < 2 by omega)
    rw [UScalar.val_or, Nat.testBit_or, p, hv, UScalar.cast_val_eq, OnBit.low, show U8.size = 2 ^ 8 by simp [U8.size, U8.numBits],
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, show 2 = 2 ^ 1 from rfl, Nat.testBit_mod_two_pow]
    rcases lt_trichotomy c i.val with e | rfl | e
    · simp [e, e.le, Nat.lt_succ_of_lt e, Nat.not_le.2 e]
    · simp [hi, UScalarTy.numBits]
    · simp [e.le, Nat.not_lt.2 e.le, Nat.not_lt.2 (Nat.succ_le_of_lt e), show ¬ c - i.val < 1 by omega]
  · rintro it it' s nx p
    simp only [supply.byte_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, point_ext fun c hc => ?_⟩
    have hc : c < 8 := hc
    rw [coord_digits bit_ne (lt_byte s) hc, ← (elem_at ha hc).2, p, decide_eq_true (show c < (8#usize : Usize).val from hc), Bool.true_and]
    exact_mod_cast OnBit.val_low _

end Refine.LargeEngine.Proof.Frames
