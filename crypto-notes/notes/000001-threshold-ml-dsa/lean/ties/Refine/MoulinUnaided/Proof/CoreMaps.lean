import Refine.MoulinUnaided.Proof.CoreField
import Moulin.Statement.Nonce
import Refine.MoulinCore.Proof.Hadamard.Layer
import Refine.MoulinCore.Proof.Field.RootsCode
import Refine.MoulinCore.Proof.Hadamard.Pal
/-! # Sylvester's and Paley's matrices and the inverse modulo P in moulin-core -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_core Finset

/-- The words l hold the first n integers of f. -/
def Ints (l : List I64) (n : ℕ) (f : ℕ → ℤ) : Prop := l.length = n ∧ ∀ i < n, l[i]!.val = f i
/-- An entry of Sylvester's matrix of order 256. -/
def syl (i j : ℕ) : ℤ := if ones (i &&& j) 8 % 2 = 0 then 1 else -1

theorem ones_eq : ∀ x k, Moulin.Proof.Nonce.pop x k = ones x k
  | _, 0 => rfl
  | x, k + 1 => congrArg (x % 2 + ·) (ones_eq (x / 2) k)
theorem syl_eq : Refine.Moulin.Mixer.syl = syl := funext fun i => funext fun j => by
  rw [Refine.Moulin.Mixer.syl, syl, ones_eq]
theorem fp_inv {a : U64} {x : Fp} (h : Word a x) : field.Fp.inv a ⦃ r => Word r x⁻¹ ⦄ :=
  spec_mono (Refine.Moulin.fp_inv_spec a h.okp.1) fun _ e => .ofp (h.okp.2 ▸ e)
theorem fq_inv {a : U32} {x : Fq} (h : Word a x) : field.Fq.inv a ⦃ r => Word r x⁻¹ ⦄ :=
  spec_mono (Refine.Moulin.fq_inv_spec a h.okq.1) fun _ e => .ofq (h.okq.2 ▸ e)
open Classical in
theorem inverse_roots {n} {s : Slice U64} {x : ℕ → Fp} (len : s.val.length = n) (h : ∀ i < n, Word s.val[i]! (x i)) :
    field.Fp.inverse_roots s ⦃ y => y.val.length = n ∧ ∀ i < n, Word y.val[i]!
      (if IsSquare (x i) ∧ x i ≠ 0 then (epsilon fun r : Fp => 2 * r.val < Moulin.P ∧ r * r = x i)⁻¹ else 0) ⦄ := by
  have ok' (a) (ha : a ∈ s.val) : Refine.Moulin.FpOk a := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := (h i (len ▸ hi)).okp.1; rwa [getElem!_pos s.val i hi] at this
  refine spec_mono (Refine.Moulin.inverse_roots_spec s ok') fun y ⟨e, good⟩ => ?_
  have ly : y.val.length = n := by simpa [len] using congrArg List.length e
  refine ⟨ly, fun i hi => ?_⟩
  have iy : i < y.val.length := by omega
  have is : i < s.val.length := by omega
  have at' := congrArg (·[i]?) e
  simp only [List.getElem?_map, List.getElem?_eq_getElem iy, List.getElem?_eq_getElem is, Option.map_some, Option.some.injEq] at at'
  have xi := (h i hi).okp.2
  rw [getElem!_pos s.val i is] at xi
  rw [getElem!_pos y.val i iy]
  refine .ofp ⟨good _ (List.getElem_mem _), at'.trans ?_⟩
  rw [xi, Refine.Moulin.invRootOf]
  by_cases c : IsSquare (x i) ∧ x i ≠ 0
  · rw [if_pos c, if_pos c.symm]; rfl
  · rw [if_neg c, if_neg fun d => c d.symm]; rfl
theorem sylvester_spec {x : Slice I64} {f : ℕ → ℤ} (h : Ints x.val 11264 f) (hb : ∀ i < 11264, |f i| ≤ 2 ^ 43) :
    hadamard.sylvester x ⦃ r => Ints r.val 11264 fun k => ∑ j ∈ range 256, syl (k % 256) j * f (256 * (k / 256) + j) ⦄ :=
  syl_eq ▸ Refine.Moulin.Circ.sylvester_spec x h hb
theorem pal_spec : hadamard.PAL ⦃ r => ∀ a < 44, Ints r.val[a]!.val 44 (paley a) ⦄ := Refine.Moulin.Circ.table_spec
end Refine.MoulinUnaided
