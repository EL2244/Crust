import Refine.RimeEarned.Statement.Groups
import Refine.RimeEarned.Proof.Bits
import Refine.RimeEarned.Proof.Signed
import Refine.RimeEarned.Proof.Picks
import Refine.Mldsa.Proof.Keccak
import Refine.Gauss.Proof.Shape
import Rust.RimeEarnedHeld.Funs
/-! # Readings, facts on the rows and the hashes -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}

/-! ## Rows -/
omit [rime_earned.Ext] in section
/-- A row of kind 3. -/
structure Three (ρ : Row) : Prop where (mem : ρ ∈ rows) (kind : ρ.kind = .groups)
theorem Three.nums (h : Three ρ) : (ρ.T = 13 ∧ ρ.N = 19 ∧ ρ.h = 3 ∨ ρ.T = 17 ∧ ρ.N = 25 ∧ (ρ.h = 3 ∨ ρ.h = 5)) ∧ ρ.l = 7 ∧ ρ.k = 8 ∧
    m ρ = ρ.N - ρ.T + 1 ∧ g₀ ρ = 3 ∧ bar ρ = ρ.h ∧ seeds ρ ≤ 10626 ∧ ρ.base = 0 ∧ ρ.nP = 2048 := by
  have : ∀ ρ ∈ rows, ρ.kind = .groups → (ρ.T = 13 ∧ ρ.N = 19 ∧ ρ.h = 3 ∨ ρ.T = 17 ∧ ρ.N = 25 ∧ (ρ.h = 3 ∨ ρ.h = 5)) ∧ ρ.l = 7 ∧
    ρ.k = 8 ∧ m ρ = ρ.N - ρ.T + 1 ∧ g₀ ρ = 3 ∧ bar ρ = ρ.h ∧ seeds ρ ≤ 10626 ∧ ρ.base = 0 ∧ ρ.nP = 2048 := by decide +kernel
  exact this ρ h.mem h.kind
theorem Three.fits (h : Three ρ) : (∀ z ∈ List.range' 1 (m ρ), Gauss.Fits ((steps ρ z).1, 1) ((steps ρ z).2, 1) ρ.l ρ.k) ∧
    Gauss.Fits (8192 * m ρ ^ 2, 1) (8192 * m ρ ^ 2, 1) ρ.l ρ.k := by
  have : ∀ ρ ∈ rows, ρ.kind = .groups → (∀ z ∈ List.range' 1 (m ρ), Gauss.Fits ((steps ρ z).1, 1) ((steps ρ z).2, 1) ρ.l ρ.k) ∧
    Gauss.Fits (8192 * m ρ ^ 2, 1) (8192 * m ρ ^ 2, 1) ρ.l ρ.k := by decide +kernel
  exact this ρ h.mem h.kind
theorem read_first (f : ℕ → Fin 256) (n : ℕ) : Mldsa.read f 0 n = first f n :=
  List.ext_getElem (by simp [Mldsa.read, first]) fun j _ _ => by simp [Mldsa.read, first]
end

/-! ## Readings -/
structure IsClass (x : groups.class.Class) (ρ : Row) : Prop where
  (row : IsRow x.row ρ) (kind : ρ.kind = .groups)
  (alpha : ∀ z < m ρ, (x.alpha.val[z]!).val = (line (ρ.T, ρ.N, ρ.h)).1[z]!)
  (weights : ∀ s < 2, ∀ z < 9, ∀ j < 3, (((x.weights.val[s]!).val[z]!).val[j]!).val = W ρ (if s = 0 then ρ.T else ρ.N) (z + 1) (j + 1))
theorem IsClass.three {x} (h : IsClass x ρ) : Three ρ := ⟨h.row.1, h.kind⟩
structure IsSource (x : groups.copies.Source) (ρ : Row) (sid salt : Bytes) : Prop where
  (cls : IsClass x.class ρ) (names : bytes x.sid.val = sid ∧ bytes x.salt.val = salt)
  (shapes : ∀ z < m ρ, ∃ s, x.shapes.val[z]? = some s ∧ Gauss.IsShape s ((steps ρ (z + 1)).1, 1) ((steps ρ (z + 1)).2, 1) ρ.l ρ.k)
  (noise : ∃ s, x.shapes.val[m ρ]? = some s ∧ Gauss.IsShape s (8192 * m ρ ^ 2, 1) (8192 * m ρ ^ 2, 1) ρ.l ρ.k)
/-- The source, the party and the seeds hold k. -/
structure Knows (x : groups.copies.Source) (i : Usize) (s : groups.copies.Seeds) (k : Seeds) : Prop where
  (source : IsSource x k.ρ k.sid k.salt) (party : i.val = k.i ∧ k.i < k.ρ.N) (own : bytes s.own.val = k.own)
  (shared : s.shared.val.map (bytes ·.val) = (holding k.ρ (2 ^ k.i)).map k.shared)
/-- v holds n polynomials with the coefficients x, modulo 2^e. -/
def Wraps {ty : IScalarTy} (e n : ℕ) (v : List (Array (IScalar ty) 256#usize)) (x : ℕ → ℤ) : Prop :=
  v.length = n ∧ ∀ p < 256 * n, ((v[p / 256]!).val[p % 256]!).val ≡ x p [ZMOD 2 ^ e]
/-- v holds n polynomials of unsigned words with the coefficients x. -/
def Words (n : ℕ) (v : List Poly) (x : ℕ → ℤ) : Prop := v.length = n ∧ ∀ p < 256 * n, (((v[p / 256]!).val[p % 256]!).val : ℤ) = x p

/-! ## Hashes -/
def IsHk (x : mldsa.keccak.Xof) (t : String) (l : List Bytes) : Prop :=
  Mldsa.Took x 136 24 0x04 (Mldsa.cshakeHead [] (ascii ("glaze/key-" ++ t)) ++ l.flatten)
def IsHx (x : mldsa.keccak.Xof) (t : String) (l : List Bytes) : Prop :=
  Mldsa.Took x 136 24 0x04 (Mldsa.cshakeHead [] (ascii ("glaze-groups/" ++ t)) ++ l.flatMap encodeString)
theorem named_spec (f l : Slice U8) (a t : String) (hf : bytes f.val = ascii a) (ht : bytes l.val = ascii t) (h0 : f.val ≠ [])
    (hl : f.length + l.length ≤ 64) : groups.draw.named f l ⦃ x => Mldsa.Took x 136 24 0x04 (Mldsa.cshakeHead [] (ascii (a ++ t))) ⦄ := by
  have := @usize_big
  unfold groups.draw.named
  step as ⟨v, hv⟩
  refine spec_mono (Mldsa.labelled_spec _ (by simp [hv, h0]) (by simp only [Slice.length] at hl; simp [hv]; omega)) fun x hx => ?_
  rwa [deref_val, hv, bytes_append, hf, ht, ← ascii_append] at hx
theorem hk_spec (l : Slice U8) (t : String) (ht : bytes l.val = ascii t) (hl : l.length ≤ 40) : groups.draw.hk l ⦃ x => IsHk x t [] ⦄ := by
  unfold groups.draw.hk
  simp only [lift, bind_tc_ok]
  exact spec_mono (named_spec _ l "glaze/key-" t (by rw [Array.val_to_slice]; decide) ht (by simp) (by simp at hl ⊢; omega))
    fun x hx => by simpa [IsHk] using hx
theorem hx_spec (l : Slice U8) (t : String) (ht : bytes l.val = ascii t) (hl : l.length ≤ 40) : groups.draw.hx l ⦃ x => IsHx x t [] ⦄ := by
  unfold groups.draw.hx
  simp only [lift, bind_tc_ok]
  exact spec_bind (named_spec _ l "glaze-groups/" t (by rw [Array.val_to_slice]; decide) ht (by simp) (by simp at hl ⊢; omega))
    fun x hx => (spec_ok _).2 (by simpa [IsHx] using hx)
theorem IsHk.with {x t l} (h : IsHk x t l) (y : Slice U8) : mldsa.keccak.Xof.with x y ⦃ z => IsHk z t (l ++ [bytes y.val]) ⦄ :=
  spec_mono (Mldsa.with_spec x y h) fun z hz => by simpa [IsHk] using hz
theorem IsHk.absorb {x t l} (h : IsHk x t l) (y : Slice U8) : mldsa.keccak.Xof.absorb x y ⦃ z => IsHk z t (l ++ [bytes y.val]) ⦄ :=
  spec_mono (Mldsa.absorb_spec x y h) fun z hz => by simpa [IsHk] using hz
theorem IsHx.part {x t l} (h : IsHx x t l) (y : Slice U8) (hy : y.length ≤ 2 ^ 32) :
    groups.draw.Input.part x y ⦃ z => IsHx z t (l ++ [bytes y.val]) ⦄ := by
  unfold groups.draw.Input.part
  exact spec_bind (Mldsa.absorb_string_spec x y h (by simp only [Slice.length] at hy; omega)) fun z hz =>
    (spec_ok _).2 (by simpa [IsHx] using hz)
omit [rime_earned.Ext] in
theorem label_ne (a t : String) (h : a ≠ "") : ascii (a ++ t) ≠ [] := fun e => by
  have := congrArg List.length e
  rw [ascii_length, String.length_append] at this
  exact h (String.length_eq_zero_iff.1 (by simp at this; simp [this.1]))
theorem IsHk.finish {x t l} (h : IsHk x t l) : mldsa.keccak.Xof.finish x ⦃ s => Mldsa.Gives s (Hk t l) 0 ⦄ :=
  spec_mono (Mldsa.finish_spec x h) fun s hs => by rwa [Mldsa.labelled_eq _ _ (label_ne _ _ (by decide))] at hs
theorem IsHx.finish {x t l} (h : IsHx x t l) : mldsa.keccak.Xof.finish x ⦃ s => Mldsa.Gives s (Hx t l) 0 ⦄ :=
  spec_mono (Mldsa.finish_spec x h) fun s hs => by rwa [Mldsa.labelled_eq _ _ (label_ne _ _ (by decide))] at hs
theorem IsHk.digest {x t l} (h : IsHk x t l) : mldsa.keccak.Xof.digest64 x ⦃ a => bytes a.val = first (Hk t l) 64 ⦄ :=
  spec_mono (Mldsa.digest64_spec x h) fun s hs => by rwa [Mldsa.labelled_eq _ _ (label_ne _ _ (by decide)), read_first] at hs
theorem IsHx.public {x t l} (h : IsHx x t l) : groups.draw.Input.public x ⦃ a => bytes a.val = first (Hx t l) 64 ⦄ :=
  spec_mono (Mldsa.digest64_spec x h) fun s hs => by rwa [Mldsa.labelled_eq _ _ (label_ne _ _ (by decide)), read_first] at hs
theorem IsHx.stream {x t l} (h : IsHx x t l) : groups.draw.Input.stream x ⦃ s => Mldsa.Gives s (Hx t l) 0 ⦄ := by
  unfold groups.draw.Input.stream
  exact spec_bind h.finish fun s hs => (spec_ok _).2 hs
/-- The whole of an array, as a slice. -/
theorem whole_index {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
/-- The first bytes of a stream, squeezed into an array. -/
theorem squeeze_array {s f} (h : Mldsa.Gives s f 0) {N : Usize} (a : Array U8 N) : (do
    let (s1, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a ()
    let (_, s2) ← mldsa.keccak.Stream.squeeze s s1
    ok (back s2)) ⦃ r => bytes r.val = first f N.val ⦄ := by
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok]
  refine spec_bind (Mldsa.squeeze_spec s _ h) fun ⟨_, y⟩ ⟨h1, h2, _⟩ => (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (by simpa using h1), h2, read_first]; simp
theorem IsHx.secret {x t l} (h : IsHx x t l) (N : Usize) : groups.draw.Input.secret N x ⦃ a => bytes a.val = first (Hx t l) N.val ⦄ := by
  unfold groups.draw.Input.secret
  step as ⟨o, ho⟩
  exact spec_bind h.finish fun s hs => squeeze_array hs o
end Refine.RimeEarned.Groups
