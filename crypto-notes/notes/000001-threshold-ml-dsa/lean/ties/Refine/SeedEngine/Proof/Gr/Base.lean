import Refine.SeedEngine.Proof.Galois
import Refine.SeedEngine.Proof.Small.Weights
import Refine.SeedEngine.Proof.Roots.Base
/-! # Words read in a ring in which 2^64 is zero -/
noncomputable section
namespace Refine.SeedEngine.Proof.Gr
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset
variable {R : Type} [CommRing R]

/-- A call returns one value, so claims on it for many rings hold together. -/
theorem spec_all {α ι : Type _} {f : Result α} {p : ι → Prop} {P : ι → α → Prop} (i₀ : ι) (h₀ : p i₀) (h : ∀ i, p i → f ⦃ P i ⦄) :
    f ⦃ r => ∀ i, p i → P i r ⦄ := by
  obtain ⟨r, e, -⟩ := spec_imp_exists (h i₀ h₀)
  rw [e, spec_ok]
  intro i hi
  have := h i hi
  rwa [e, spec_ok] at this
theorem spec_and {α : Type _} {f : Result α} {P Q : α → Prop} (h : f ⦃ P ⦄) (h' : f ⦃ Q ⦄) : f ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨r, e, p⟩ := spec_imp_exists h
  rw [e, spec_ok] at h' ⊢
  exact ⟨p, h'⟩

theorem nats_at {ty} (l : List (UScalar ty)) (i : ℕ) : (nats l)[i]! = (l[i]!).val := by
  by_cases h : i < l.length
  · exact Roots.nats_get h
  · rw [getElem!_neg (nats l) i (by simpa using h), getElem!_neg l i h]; simp
theorem aget {α : Type} [Inhabited α] {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize v i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec v i (by simpa using h))
  rw [e, getElem!_pos]

theorem repeat_at {α : Type} [Inhabited α] (N : Usize) (x : α) {c : ℕ} (h : c < N.val) : (Array.repeat N x).val[c]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]

theorem cast_mod {k : ℕ} (h : (2 : R) ^ k = 0) (x : ℕ) : ((x % 2 ^ k : ℕ) : R) = x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ k)]
  push_cast
  rw [h, zero_mul, add_zero]
theorem two_pow_zero {k l : ℕ} (h : (2 : R) ^ k = 0) (hl : k ≤ l) : (2 : R) ^ l = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add, h, zero_mul]
theorem wadd {ty : UScalarTy} (h : (2 : R) ^ ty.numBits = 0) (x y : UScalar ty) : ((UScalar.wrapping_add x y).val : R) = x.val + y.val := by
  rw [UScalar.wrapping_add_val_eq, Scalar.size_eq, cast_mod h, Nat.cast_add]
theorem wmul {ty : UScalarTy} (h : (2 : R) ^ ty.numBits = 0) (x y : UScalar ty) : ((UScalar.wrapping_mul x y).val : R) = x.val * y.val := by
  rw [UScalar.wrapping_mul_val_eq, Scalar.size_eq, cast_mod h, Nat.cast_mul]
theorem wsub {ty : UScalarTy} (h : (2 : R) ^ ty.numBits = 0) (x y : UScalar ty) : ((UScalar.wrapping_sub x y).val : R) = x.val - y.val := by
  rw [UScalar.wrapping_sub_val_eq, Scalar.size_eq, cast_mod h, Nat.cast_add, Nat.cast_sub y.hBounds.le]
  push_cast
  rw [h]; ring
theorem add64 (h : (2 : R) ^ 64 = 0) (x y : U64) : ((core.num.U64.wrapping_add x y).val : R) = x.val + y.val := wadd (ty := .U64) h x y
theorem mul64 (h : (2 : R) ^ 64 = 0) (x y : U64) : ((core.num.U64.wrapping_mul x y).val : R) = x.val * y.val := wmul (ty := .U64) h x y
theorem sub64 (h : (2 : R) ^ 64 = 0) (x y : U64) : ((core.num.U64.wrapping_sub x y).val : R) = x.val - y.val := wsub (ty := .U64) h x y

/-- 2^64 is zero, and z is a root of the modulus of E. -/
structure Root (m : ℕ) (z : R) : Prop where
  two : (2 : R) ^ 64 = 0
  root : modulusE m z = 0

theorem root_gr (m : ℕ) {n : ℕ} (h : n ≤ 64) : Root m (genG m n) := ⟨two_pow_G m h, root_G m n⟩

/-- The first m words as an element. -/
def el (m : ℕ) (z : R) (l : List U64) : R := ∑ c ∈ range m, ((l[c]!).val : R) * z ^ c
theorem along_el (m : ℕ) (z : R) (l : List U64) : along z m ((nats l)[·]!) = el m z l := by
  simp only [along, el, nats_at]
theorem elG_eq (m n : ℕ) (a : Array U64 8#usize) : elG m n a = el m (genG m n) a.val := along_el ..
/-- The words from m on are zero. -/
def Tail (m : ℕ) (l : List U64) : Prop := ∀ c, m ≤ c → (l[c]!).val = 0
theorem isG_of {m : ℕ} {f : Result (Array U64 8#usize)} {y : (n : ℕ) → GR m n}
    (h : ∀ n, n ≤ 64 → f ⦃ r => Tail m r.val ∧ el m (genG m n) r.val = y n ⦄) : f ⦃ r => IsG m r y ⦄ :=
  spec_mono (spec_all (p := (· ≤ 64)) 0 (Nat.zero_le _) h) fun r hr =>
    ⟨fun c hc => by rw [nats_at]; exact (hr 0 (Nat.zero_le _)).1 c hc, fun n hn => by rw [elG_eq]; exact (hr n hn).2⟩
/-- The low terms of the modulus, by bits. -/
theorem Root.top {m : ℕ} {z : R} (h : Root m z) (hm : Degree m) : z ^ m = -∑ c ∈ range m, (((lowTerms m).testBit c).toNat : R) * z ^ c := by
  rw [← digits_eq z hm.bounds.2.2]
  exact eq_neg_of_add_eq_zero_left h.root
theorem bit_val (x : ℕ) (c : ℕ) : x >>> c &&& 1 = (x.testBit c).toNat := by
  rw [Nat.testBit, Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> c) with h | h <;> simp [h]

end Refine.SeedEngine.Proof.Gr
