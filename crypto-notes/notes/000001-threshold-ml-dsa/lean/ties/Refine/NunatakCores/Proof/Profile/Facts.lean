import Refine.NunatakCores.Statement.Values
import Refine.SeedEngine.Proof.Keys.Terms
/-! # Facts on rows -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

/-- The rows: coarse or not, slots, f and the constants. -/
def allRows : List (Bool × ℕ × ℕ × List ℕ) := [
  (false, 1, 1, [18, 15, 14, 0, 288, 1, 18, 1]), (false, 1, 2, [19, 15, 14, 0, 288, 1, 18, 1]), (false, 1, 3, [19, 14, 14, 0, 180, 1, 27, 1]),
  (false, 1, 4, [20, 15, 13, 0, 180, 1, 27, 1]), (false, 1, 6, [20, 15, 13, 0, 126, 1, 18, 2]), (false, 1, 8, [20, 16, 14, 0, 72, 4, 9, 2]),
  (true, 1, 1, [18, 16, 5, 10, 0, 0, 0, 0]), (true, 1, 2, [18, 16, 5, 10, 0, 0, 0, 0]), (true, 1, 3, [19, 17, 5, 10, 0, 0, 0, 0]),
  (true, 1, 4, [19, 17, 5, 10, 0, 0, 0, 0]), (true, 1, 6, [20, 18, 6, 10, 0, 0, 0, 0]), (true, 1, 8, [20, 18, 5, 11, 0, 0, 0, 0]),
  (false, 3, 2, [20, 15, 14, 0, 288, 1, 18, 1]), (false, 4, 3, [20, 15, 14, 0, 144, 2, 18, 1]), (false, 5, 4, [20, 16, 14, 0, 144, 2, 9, 2]),
  (false, 9, 8, [20, 17, 16, 0, 72, 4, 9, 2]), (true, 3, 2, [19, 17, 5, 10, 0, 0, 0, 0]), (true, 4, 3, [20, 18, 6, 10, 0, 0, 0, 0]),
  (true, 5, 4, [20, 18, 6, 10, 0, 0, 0, 0]), (true, 9, 8, [20, 19, 6, 11, 0, 0, 0, 0])]
/-- Whether the form is coarse. -/
def coarseForm : Form → Bool | .Exact => false | .Coarse => true
def isCoarse (p : Profile) : Bool := coarseForm p.form
theorem isCoarse_iff : isCoarse p = true ↔ p.form = .Coarse := by unfold isCoarse; cases p.form <;> simp [coarseForm]
theorem isCoarse_false : isCoarse p = false ↔ p.form = .Exact := by unfold isCoarse; cases p.form <;> simp [coarseForm]
theorem table_mem {form : Form} {b : Bool} {f : ℕ} {l : List ℕ} (h : table form b f = some l) :
    (coarseForm form, (if b then f + 1 else 1), f, l) ∈ allRows := by
  unfold table at h
  split at h <;> first | (cases h; decide) | cases h
theorem _root_.Refine.NunatakCores.Row.mem (h : Row p) : (isCoarse p, p.slots.val, p.f.val, constants p) ∈ allRows := by
  have e := table_mem h.row
  have f1 : ∀ x ∈ allRows, 1 ≤ x.2.2.1 := by decide
  have := f1 _ e
  have k : (if decide (1 < p.slots.val) = true then p.f.val + 1 else 1) = p.slots.val := by
    rcases h.slots with s | ⟨s, -⟩
    · simp [s]
    · rw [if_pos (by simp; dsimp only at this; omega), s]
  rwa [k] at e
theorem const_eq (p : Profile) : (constants p)[0]! = p.nonce_digits.val ∧ (constants p)[1]! = p.block_digits.val ∧ (constants p)[2]! = p.middle.val ∧
    (constants p)[3]! = p.cell_bits.val ∧ ∀ i, (constants p)[i + 4]! = width p i := by
  simp [constants, width]

theorem _root_.Refine.NunatakCores.Row.f_le (h : Row p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 :=
  (by decide : ∀ x ∈ allRows, 1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 8) _ h.mem
theorem _root_.Refine.NunatakCores.Row.n_le (h : Row p) : 2 * p.f.val < p.n.val ∧ p.n.val ≤ 31 := ⟨h.holders.1, h.holders.2.1⟩
theorem _root_.Refine.NunatakCores.Row.slots_le (h : Row p) : 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 := by
  rcases h.slots with s | ⟨s, -⟩ <;> omega
theorem _root_.Refine.NunatakCores.Row.degree (h : Row p) : Degree (deg p) ∧ p.n.val + p.slots.val - 1 < 2 ^ deg p := by
  have := h.n_le; have := h.slots_le; have := h.f_le
  unfold deg SeedEngine.degree Degree
  split_ifs <;> omega
theorem _root_.Refine.NunatakCores.Row.block_eq (h : Row p) : p.stages.val * block p = 1536 ∧ 256 ∣ block p ∧ 256 ≤ block p ∧ block p ≤ 1536 ∧
    1 ≤ p.stages.val ∧ p.stages.val ≤ 6 := by
  unfold block
  rcases h.stages with s | s | s <;> rw [s] <;> decide
theorem _root_.Refine.NunatakCores.Row.preparing_le (h : Row p) : 2 * p.f.val + 1 ≤ preparing p ∧ preparing p ≤ p.n.val := by
  have := h.n_le
  unfold preparing
  split_ifs <;> omega
theorem _root_.Refine.NunatakCores.Row.digits (h : Row p) : 18 ≤ p.nonce_digits.val ∧ p.nonce_digits.val ≤ 20 ∧ 14 ≤ p.block_digits.val ∧
    p.block_digits.val ≤ 19 ∧ 5 ≤ p.middle.val ∧ p.middle.val ≤ 16 ∧ p.middle.val ≤ p.block_digits.val ∧ p.cell_bits.val ≤ 11 := by
  have := (by decide : ∀ x ∈ allRows, 18 ≤ x.2.2.2[0]! ∧ x.2.2.2[0]! ≤ 20 ∧ 14 ≤ x.2.2.2[1]! ∧ x.2.2.2[1]! ≤ 19 ∧ 5 ≤ x.2.2.2[2]! ∧
    x.2.2.2[2]! ≤ 16 ∧ x.2.2.2[2]! ≤ x.2.2.2[1]! ∧ x.2.2.2[3]! ≤ 11) _ h.mem
  obtain ⟨a, b, c, d, -⟩ := const_eq p
  rwa [a, b, c, d] at this
theorem _root_.Refine.NunatakCores.Row.coarse (h : Row p) (e : p.form = .Coarse) : 10 ≤ p.cell_bits.val ∧ p.middle.val + 4 ≤ p.cell_bits.val ∧
    ∀ i, width p i = 0 := by
  have := (by decide : ∀ x ∈ allRows, x.1 = true → 10 ≤ x.2.2.2[3]! ∧ x.2.2.2[2]! + 4 ≤ x.2.2.2[3]! ∧ x.2.2.2.drop 4 = [0, 0, 0, 0]) _ h.mem
    (isCoarse_iff.2 e)
  obtain ⟨a, b, c, d, -⟩ := const_eq p
  rw [c, d] at this
  refine ⟨this.1, this.2.1, fun i => ?_⟩
  have e : nats p.masks.val = [0, 0, 0, 0] := by simpa [constants] using this.2.2
  rw [width, e]
  rcases i with _ | _ | _ | _ | i <;> simp
/-- W and W' are an odd number from 9 to 63 times a power of two, and I and I' are 1, 2 or 4. -/
theorem _root_.Refine.NunatakCores.Row.exact (h : Row p) (e : p.form = .Exact) : p.cell_bits.val = 0 ∧
    width p 0 ∈ [288, 180, 126, 72, 144] ∧ width p 1 ∈ [1, 2, 4] ∧ width p 2 ∈ [18, 27, 9] ∧ width p 3 ∈ [1, 2] := by
  have := (by decide : ∀ x ∈ allRows, x.1 = false → x.2.2.2[3]! = 0 ∧ x.2.2.2[0 + 4]! ∈ [288, 180, 126, 72, 144] ∧ x.2.2.2[1 + 4]! ∈ [1, 2, 4] ∧
    x.2.2.2[2 + 4]! ∈ [18, 27, 9] ∧ x.2.2.2[3 + 4]! ∈ [1, 2]) _ h.mem (isCoarse_false.2 e)
  obtain ⟨a, b, c, d, w⟩ := const_eq p
  rwa [d, w, w, w, w] at this
theorem _root_.Refine.NunatakCores.Row.release (h : Row p) : (∀ b ∈ releaseBits p, 8 ≤ b ∧ b ≤ 13) ∧ (p.form = .Coarse → (releaseBits p).isSome) := by
  refine ⟨fun b hb => ?_, fun e => by simp [releaseBits, (h.coarse e).2.2]⟩
  have := (by decide +kernel : ∀ x ∈ allRows, ¬ 1 < x.2.2.2[1 + 4]! → 8 ≤ Nat.clog 2 (if x.1 then 72 * (x.2.2.1 + 1) else 8 * (x.2.2.1 + 1) * x.2.2.2[0 + 4]!) ∧
    Nat.clog 2 (if x.1 then 72 * (x.2.2.1 + 1) else 8 * (x.2.2.1 + 1) * x.2.2.2[0 + 4]!) ≤ 13) _ h.mem
  obtain ⟨-, -, -, -, w⟩ := const_eq p
  simp only [w, isCoarse_iff] at this
  unfold releaseBits at hb
  split at hb
  · cases hb
  · cases hb; exact this ‹_›
theorem _root_.Refine.NunatakCores.Row.maskSum_le (h : Row p) : 0 ≤ maskSum p 0 ∧ maskSum p 0 < 2 ^ 11 ∧ 0 ≤ maskSum p 2 ∧ maskSum p 2 < 2 ^ 11 := by
  have := (by decide : ∀ x ∈ allRows, (x.2.2.1 + 1) * (x.2.2.2[0 + 4]! - 1) + x.2.2.2[0 + 4]! * (x.2.2.2[(0 + 1) + 4]! - 1) < 2 ^ 11 ∧
    (x.2.2.1 + 1) * (x.2.2.2[2 + 4]! - 1) + x.2.2.2[2 + 4]! * (x.2.2.2[(2 + 1) + 4]! - 1) < 2 ^ 11) _ h.mem
  obtain ⟨-, -, -, -, w⟩ := const_eq p
  simp only [w] at this
  unfold maskSum T
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast this.1, Int.natCast_nonneg _, by exact_mod_cast this.2⟩
theorem _root_.Refine.NunatakCores.Row.chain_eq (h : Row p) : chain p = chainOf p.f.val (1 < p.slots.val) (0 < p.approvers.val) :=
  if_neg (by have := h.digits.1; omega)
theorem _root_.Refine.NunatakCores.Wide.chain_eq (h : Wide p) : chain p = wideChain p.f.val := if_pos h.bare.1
/-- A fact on the chains of all rows. -/
theorem _root_.Refine.NunatakCores.Row.onChain (h : Row p) {P : ℕ → ℕ → Adds → Prop}
    (all : ∀ x ∈ allRows, ∀ a : Bool, P x.2.1 x.2.2.1 (chainOf x.2.2.1 (1 < x.2.1) a)) : P p.slots.val p.f.val (chain p) :=
  h.chain_eq ▸ all _ h.mem _
/-- Slots and f of the profiles with no nonce. -/
def wideRows : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 4), (2, 1), (3, 2), (4, 3), (5, 4), (9, 8)]
theorem _root_.Refine.NunatakCores.Wide.numbers (h : Wide p) : (p.slots.val, p.f.val) ∈ wideRows ∧ p.n.val = (if p.slots.val = 1 then 2 else 3) * p.f.val + 1 ∧
    18 ≤ p.block_digits.val ∧ p.block_digits.val ≤ 19 ∧ 5 ≤ p.middle.val ∧ p.middle.val ≤ 6 ∧ 10 ≤ p.cell_bits.val ∧ p.cell_bits.val ≤ 11 :=
  (by decide : ∀ l ∈ [[3, 1, 1, 18, 5, 10], [5, 2, 1, 18, 5, 10], [5, 2, 1, 18, 6, 10], [9, 4, 1, 18, 6, 10], [4, 1, 2, 18, 5, 10],
    [7, 2, 3, 18, 6, 10], [10, 3, 4, 18, 6, 10], [13, 4, 5, 18, 6, 10], [25, 8, 9, 19, 6, 11]], (l[2]!, l[1]!) ∈ wideRows ∧
    l[0]! = (if l[2]! = 1 then 2 else 3) * l[1]! + 1 ∧ 18 ≤ l[3]! ∧ l[3]! ≤ 19 ∧ 5 ≤ l[4]! ∧ l[4]! ≤ 6 ∧ 10 ≤ l[5]! ∧ l[5]! ≤ 11) _ h.row
/-- A fact on the chains of rows and of profiles with no nonce. -/
theorem _root_.Refine.NunatakCores.Cores.onChain (h : Cores p) {P : ℕ → ℕ → Adds → Prop}
    (all : ∀ x ∈ allRows, ∀ a : Bool, P x.2.1 x.2.2.1 (chainOf x.2.2.1 (1 < x.2.1) a)) (wide : ∀ x ∈ wideRows, P x.1 x.2 (wideChain x.2)) :
    P p.slots.val p.f.val (chain p) := h.elim (·.onChain all) fun h => h.chain_eq ▸ wide _ h.numbers.1
theorem _root_.Refine.NunatakCores.Cores.f_le (h : Cores p) : 1 ≤ p.f.val ∧ p.f.val ≤ 8 :=
  h.onChain (P := fun _ f _ => 1 ≤ f ∧ f ≤ 8) (by decide) (by decide)
theorem _root_.Refine.NunatakCores.Cores.slots_le (h : Cores p) : 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 :=
  h.onChain (P := fun k f _ => 1 ≤ k ∧ k ≤ f + 1) (by decide) (by decide)
theorem _root_.Refine.NunatakCores.Cores.n_le (h : Cores p) : 2 * p.f.val < p.n.val ∧ p.n.val ≤ 31 := h.elim (·.n_le) fun w => by
  have := w.numbers.2.1; have := h.f_le
  split_ifs at * <;> omega
theorem _root_.Refine.NunatakCores.Cores.degree (h : Cores p) : Degree (deg p) ∧ p.n.val + p.slots.val - 1 < 2 ^ deg p := by
  have := h.n_le; have := h.slots_le; have := h.f_le
  unfold deg SeedEngine.degree Degree
  split_ifs <;> omega
theorem _root_.Refine.NunatakCores.Cores.stages (h : Cores p) : p.stages.val ∈ [1, 2, 3, 6] := by
  have : p.stages.val = 1 ∨ p.stages.val = 2 ∨ p.stages.val = 3 ∨ p.stages.val = 6 :=
    h.elim (fun h => by have := h.stages; omega) fun h => by have := h.stages; omega
  simpa using this
theorem _root_.Refine.NunatakCores.Cores.block_eq (h : Cores p) : p.stages.val * block p = 1536 ∧ 256 ∣ block p ∧ 256 ≤ block p ∧ block p ≤ 1536 ∧
    1 ≤ p.stages.val ∧ p.stages.val ≤ 6 :=
  (by decide : ∀ s ∈ [1, 2, 3, 6], s * (1536 / s) = 1536 ∧ 256 ∣ 1536 / s ∧ 256 ≤ 1536 / s ∧ 1536 / s ≤ 1536 ∧ 1 ≤ s ∧ s ≤ 6) _ h.stages
theorem _root_.Refine.NunatakCores.Cores.preparing_le (h : Cores p) : 2 * p.f.val + 1 ≤ preparing p ∧ preparing p ≤ p.n.val := by
  have := h.n_le
  unfold preparing
  split_ifs <;> omega
theorem _root_.Refine.NunatakCores.Cores.digits (h : Cores p) : p.nonce_digits.val ≤ 20 ∧ 14 ≤ p.block_digits.val ∧
    p.block_digits.val ≤ 19 ∧ 5 ≤ p.middle.val ∧ p.middle.val ≤ 16 ∧ p.middle.val ≤ p.block_digits.val ∧ p.cell_bits.val ≤ 11 :=
  h.elim (·.digits.2) fun h => by have := h.numbers; have := h.bare.1; omega
theorem _root_.Refine.NunatakCores.Cores.lines_le (h : Cores p) : 1 ≤ lines p ∧ lines p ≤ 5 ∧ (chain p).D ≤ 20 ∧ (chain p).inner.length ≤ 11 :=
  h.onChain (P := fun _ _ c => 1 ≤ c.lines.length ∧ c.lines.length ≤ 5 ∧ c.D ≤ 20 ∧ c.inner.length ≤ 11) (by decide) (by decide)
theorem _root_.Refine.NunatakCores.Row.lines_le (h : Row p) : 1 ≤ lines p ∧ lines p ≤ 4 ∧ (chain p).D ≤ 17 ∧ (chain p).inner.length ≤ 8 :=
  h.onChain (P := fun _ _ c => 1 ≤ c.lines.length ∧ c.lines.length ≤ 4 ∧ c.D ≤ 17 ∧ c.inner.length ≤ 8) (by decide)

/-! ## Ranges -/
/-- The ceiling of a over 2^b. -/
def ceilDiv (a : ℤ) (b : ℕ) : ℤ := -(-a / 2 ^ b)
theorem ceil_eq (a c : ℤ) (b : ℕ) : ⌈(a + c / 2 ^ b : ℚ)⌉ = ceilDiv (a * 2 ^ b + c) b := by
  have e := Rat.floor_intCast_div_natCast (-(a * 2 ^ b + c)) (2 ^ b)
  unfold ceilDiv
  rw [← Int.neg_inj, neg_neg, ← Int.floor_neg]
  push_cast at e
  rw [← e]
  congr 1
  field_simp
def plusOf (c : Adds) (r : ℕ) : ℤ := ((c.row r).map (max · 0)).sum
def minusOf (c : Adds) (r : ℕ) : ℤ := ((c.row r).map fun x => max (-x) 0).sum
/-- κ⁻ and κ⁺ from the sums of a line and n_c. -/
def kap (plus minus n : ℤ) (b : ℕ) : ℤ × ℤ :=
  (ceilDiv ((plus + minus * 2 ^ (23 - b)) * 2 ^ b - n * q) b, ceilDiv ((plus * 2 ^ (23 - b) + minus) * 2 ^ b + (n - 1) * q) b)
theorem kappas_eq (c : Adds) (r b : ℕ) : c.kappas r b = kap (plusOf c r) (minusOf c r) (c.lost r) b := by
  unfold Adds.kappas kap
  rw [sub_eq_add_neg _ (c.lost r * q), ← ceil_eq, ← ceil_eq]
  simp only [plusOf, minusOf]
  congr 2
  · push_cast; ring
  · push_cast; ring
/-- The ranges of a line from plain numbers. -/
def lineOf (coarse : Bool) (f : ℕ) (l : List ℕ) (c : Adds) (r : ℕ) : Ranges :=
  let κ := kap (plusOf c r) (minusOf c r) (c.lost r) l[0]!
  let κ' := kap (plusOf c r) (minusOf c r) (c.lost r) l[1]!
  let R (i : ℕ) : ℤ := ((f + 1) * (l[i + 4]! - 1) + l[i + 4]! * (l[i + 1 + 4]! - 1) : ℕ)
  if coarse then ⟨κ, (κ'.1 + 16, κ'.2), (0, 0)⟩
  else ⟨κ, κ', ((8 * R 0 + 7 * (f + 1 : ℕ) - κ.2 + κ.1) / 16, (16 * R 2 + 15 * (f + 1 : ℕ) - κ'.2 + κ'.1) / 32)⟩
theorem onLine_eq (p : Profile) (r : ℕ) : onLine p r = lineOf (isCoarse p) p.f.val (constants p) (chain p) r := by
  obtain ⟨a, b, -, -, w⟩ := const_eq p
  simp only [onLine, lineOf, kappas_eq, a, b, w, isCoarse_iff, maskSum, T]
/-- All six numbers are under 2^12 in size. -/
def Small (x : Ranges) : Prop := |x.nonce.1| < 2 ^ 12 ∧ |x.nonce.2| < 2 ^ 12 ∧ |x.block.1| < 2 ^ 12 ∧ |x.block.2| < 2 ^ 12 ∧
  |x.centres.1| < 2 ^ 12 ∧ |x.centres.2| < 2 ^ 12
theorem small_all : ∀ x ∈ allRows, ∀ a : Bool, ∀ r < (chainOf x.2.2.1 (1 < x.2.1) a).lines.length,
    Small (lineOf x.1 x.2.2.1 x.2.2.2 (chainOf x.2.2.1 (1 < x.2.1) a) r) := by
  unfold Small
  decide +kernel
theorem _root_.Refine.NunatakCores.Row.onLine_small (h : Row p) {r : ℕ} (hr : r < lines p) : Small (onLine p r) := by
  rw [lines, h.chain_eq] at hr
  rw [onLine_eq, h.chain_eq]
  exact small_all _ h.mem _ r hr
theorem _root_.Refine.NunatakCores.Cores.block_small (h : Cores p) {r : ℕ} (hr : r < lines p) :
    |(onLine p r).block.1| < 2 ^ 12 ∧ |(onLine p r).block.2| < 2 ^ 12 := by
  refine h.elim (fun h => ⟨(h.onLine_small hr).2.2.1, (h.onLine_small hr).2.2.2.1⟩) fun w => ?_
  have b : p.block_digits.val ∈ [18, 19] := by have := w.numbers; simp; omega
  rw [lines, w.chain_eq] at hr
  rw [onLine, if_pos w.form, kappas_eq, kappas_eq, w.chain_eq]
  exact (by decide +kernel : ∀ x ∈ wideRows, ∀ r < (wideChain x.2).lines.length, ∀ b ∈ [18, 19], let c := wideChain x.2
    |(kap (plusOf c r) (minusOf c r) (c.lost r) b).1 + 16| < 2 ^ 12 ∧ |(kap (plusOf c r) (minusOf c r) (c.lost r) b).2| < 2 ^ 12)
    _ w.numbers.1 r hr _ b
/-- The sums of a line and n_c are small. -/
theorem _root_.Refine.NunatakCores.Cores.sums_le (h : Cores p) {r : ℕ} (hr : r < lines p) : 0 ≤ plusOf (chain p) r ∧ plusOf (chain p) r ≤ 32 ∧
    0 ≤ minusOf (chain p) r ∧ minusOf (chain p) r ≤ 32 ∧ |(chain p).lost r| ≤ 8 ∧ ∀ x ∈ (chain p).row r, |x| ≤ 1 :=
  h.onChain (P := fun _ _ c => ∀ r < c.lines.length, 0 ≤ plusOf c r ∧ plusOf c r ≤ 32 ∧ 0 ≤ minusOf c r ∧ minusOf c r ≤ 32 ∧ |c.lost r| ≤ 8 ∧
    ∀ x ∈ c.row r, |x| ≤ 1) (by decide +kernel) (by decide +kernel) r hr
theorem _root_.Refine.NunatakCores.Row.sums_le (h : Row p) {r : ℕ} (hr : r < lines p) : 0 ≤ plusOf (chain p) r ∧ plusOf (chain p) r ≤ 32 ∧
    0 ≤ minusOf (chain p) r ∧ minusOf (chain p) r ≤ 32 ∧ |(chain p).lost r| ≤ 8 ∧ ∀ x ∈ (chain p).row r, |x| ≤ 1 :=
  Cores.sums_le (.inl h) hr
theorem _root_.Refine.NunatakCores.Cores.line_lt (h : Cores p) {n l : ℕ} (hl : l < n) : l / groups p n < lines p := by
  have := h.lines_le.1
  refine Nat.div_lt_of_lt_mul (hl.trans_le ?_)
  unfold groups
  have := Nat.lt_div_mul_add (a := n + lines p - 1) this
  omega
theorem _root_.Refine.NunatakCores.Row.line_lt (h : Row p) {n l : ℕ} (hl : l < n) : l / groups p n < lines p :=
  Cores.line_lt (.inl h) hl
theorem _root_.Refine.NunatakCores.Row.atNonce_small (h : Row p) {l : ℕ} (hl : l < 1280) : Small (atNonce p l) := h.onLine_small (h.line_lt hl)
theorem _root_.Refine.NunatakCores.Row.atCore_small (h : Row p) (l : ℕ) : Small (atCore p l) :=
  h.onLine_small (h.line_lt (Nat.mod_lt _ (by have := h.block_eq; omega)))

/-! ## Slots -/
/-- The pairs of lines and slots that occur. -/
def shapes : List (ℕ × ℕ) := [(1, 1), (3, 1), (4, 1), (2, 3), (1, 3), (2, 4), (1, 4), (2, 5), (1, 5), (3, 9), (1, 2), (3, 5), (5, 9)]
theorem _root_.Refine.NunatakCores.Cores.shape (h : Cores p) : (lines p, p.slots.val) ∈ shapes :=
  h.onChain (P := fun k _ c => (c.lines.length, k) ∈ shapes) (by decide) (by decide)
theorem _root_.Refine.NunatakCores.Row.shape (h : Row p) : (lines p, p.slots.val) ∈ shapes :=
  Cores.shape (.inl h)
theorem _root_.Refine.NunatakCores.Sized.mem (h : Cores p) {n : ℕ} (hn : Sized p n) : n ∈ [1280, 1536, 768, 512, 256] := by
  rcases hn with rfl | rfl
  · decide
  · exact (by decide : ∀ s ∈ [1, 2, 3, 6], 1536 / s ∈ [1280, 1536, 768, 512, 256]) _ h.stages
def groups' (k n : ℕ) : ℕ := (n + k - 1) / k
def each' (k κ n : ℕ) : ℕ := (groups' k n + κ - 1) / κ
def inSlot' (k κ n s : ℕ) : List ℕ := (List.range n).filter fun l => l % groups' k n / each' k κ n = s
def runs' (k κ n s : ℕ) : List (ℕ × ℕ) := (List.range k).map fun r =>
  (r * groups' k n + s * each' k κ n,
    min (r * groups' k n + min ((s + 1) * each' k κ n) (groups' k n)) n - (r * groups' k n + s * each' k κ n))
theorem runs_all : ∀ x ∈ shapes, ∀ n ∈ [1280, 1536, 768, 512, 256], ∀ s < x.2, spread (runs' x.1 x.2 n s) = inSlot' x.1 x.2 n s := by
  decide +kernel
theorem ends_all : ∀ x ∈ shapes, ∀ n ∈ [1280, 1536, 768, 512, 256], ∀ s < x.2, (∀ y ∈ runs' x.1 x.2 n s, y.1 + y.2 ≤ n ∧ (x.1 < 5 ∨ 256 < n → 0 < y.2)) ∧ ∀ r < x.1,
    r * groups' x.1 n + s * each' x.1 x.2 n ≤ min (r * groups' x.1 n + min ((s + 1) * each' x.1 x.2 n) (groups' x.1 n)) n := by
  decide +kernel
theorem _root_.Refine.NunatakCores.Cores.spread_runs (h : Cores p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) :
    spread (runs p n s) = inSlot p n s := runs_all _ h.shape n (hn.mem h) s hs
theorem _root_.Refine.NunatakCores.Row.spread_runs (h : Row p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) :
    spread (runs p n s) = inSlot p n s :=
  Cores.spread_runs (.inl h) hn hs
theorem _root_.Refine.NunatakCores.Cores.slotOf_lt (h : Cores p) {n : ℕ} (hn : Sized p n) (l : ℕ) : slotOf p n l < p.slots.val := by
  have := h.slots_le.1
  have g : 0 < groups p n := by
    have := h.lines_le
    have := hn.mem h
    refine Nat.div_pos ?_ (by omega)
    simp at this
    omega
  refine Nat.div_lt_of_lt_mul ((Nat.mod_lt _ g).trans_le ?_)
  unfold each
  have := Nat.lt_div_mul_add (a := groups p n + p.slots.val - 1) this
  omega
theorem _root_.Refine.NunatakCores.Row.slotOf_lt (h : Row p) {n : ℕ} (hn : Sized p n) (l : ℕ) : slotOf p n l < p.slots.val :=
  Cores.slotOf_lt (.inl h) hn l
theorem _root_.Refine.NunatakCores.Cores.within (h : Cores p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) : Within (runs p n s) n :=
  fun y hy => ((ends_all _ h.shape n (hn.mem h) s hs).1 y hy).1
theorem _root_.Refine.NunatakCores.Row.within (h : Row p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) : Within (runs p n s) n :=
  Cores.within (.inl h) hn hs
/-- No run is empty. -/
theorem _root_.Refine.NunatakCores.Cores.run_pos (h : Cores p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) : ∀ y ∈ runs p n s, 0 < y.2 :=
  fun y hy => ((ends_all _ h.shape n (hn.mem h) s hs).1 y hy).2 <| h.elim (fun h => .inl (Nat.lt_succ_of_le h.lines_le.2.1)) fun w => .inr <| by
    have := w.stages
    rcases hn with rfl | rfl
    · norm_num
    · unfold block
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
theorem _root_.Refine.NunatakCores.Row.run_pos (h : Row p) {n s : ℕ} (hn : Sized p n) (hs : s < p.slots.val) : ∀ y ∈ runs p n s, 0 < y.2 :=
  Cores.run_pos (.inl h) hn hs
theorem _root_.Refine.NunatakCores.Cores.first_le (h : Cores p) {n s r : ℕ} (hn : Sized p n) (hs : s < p.slots.val) (hr : r < lines p) :
    r * groups p n + s * each p n ≤ min (r * groups p n + min ((s + 1) * each p n) (groups p n)) n :=
  (ends_all _ h.shape n (hn.mem h) s hs).2 r hr
theorem _root_.Refine.NunatakCores.Row.first_le (h : Row p) {n s r : ℕ} (hn : Sized p n) (hs : s < p.slots.val) (hr : r < lines p) :
    r * groups p n + s * each p n ≤ min (r * groups p n + min ((s + 1) * each p n) (groups p n)) n :=
  Cores.first_le (.inl h) hn hs hr
theorem runs_length (p : Profile) (n s : ℕ) : (runs p n s).length = lines p := by simp [runs]
theorem mem_inSlot {n s l : ℕ} : l ∈ inSlot p n s ↔ l < n ∧ slotOf p n l = s := by simp [inSlot]
theorem inSlot_nodup (p : Profile) (n s : ℕ) : (inSlot p n s).Nodup := List.nodup_range.filter _
theorem inSlot_length (p : Profile) (n s : ℕ) : (inSlot p n s).length ≤ n := (List.length_filter_le ..).trans (by simp)
theorem words_zero (p : Profile) : words p 0 = 0 := by simp [words]
theorem words_succ (p : Profile) (s : ℕ) : words p (s + 1) = words p s + (4 * (p.stages.val * (inSlot p (block p) s).length) + 255) / 256 := by
  simp [words, Finset.sum_range_succ]
theorem words_mono (p : Profile) : Monotone (words p) := monotone_nat_of_le_succ fun s => by rw [words_succ]; omega
theorem spread_length (l : List (ℕ × ℕ)) : (spread l).length = (l.map (·.2)).sum := by simp [spread, List.length_flatMap]
theorem words_all : ∀ x ∈ shapes, ∀ t ∈ [1, 2, 3, 6],
    24 ≤ ∑ i ∈ Finset.range x.2, (4 * (t * ((runs' x.1 x.2 (1536 / t) i).map (·.2)).sum) + 255) / 256 ∧
    ∑ i ∈ Finset.range x.2, (4 * (t * ((runs' x.1 x.2 (1536 / t) i).map (·.2)).sum) + 255) / 256 ≤ 33 := by
  decide +kernel
theorem _root_.Refine.NunatakCores.Cores.words_le (h : Cores p) : 24 ≤ words p p.slots.val ∧ words p p.slots.val ≤ 33 := by
  have e : words p p.slots.val = ∑ i ∈ Finset.range p.slots.val, (4 * (p.stages.val * ((runs p (block p) i).map (·.2)).sum) + 255) / 256 :=
    Finset.sum_congr rfl fun i hi => by rw [← h.spread_runs (.inr rfl) (Finset.mem_range.1 hi), spread_length]
  rw [e]
  exact words_all _ h.shape p.stages.val h.stages
theorem _root_.Refine.NunatakCores.Row.words_le (h : Row p) : 24 ≤ words p p.slots.val ∧ words p p.slots.val ≤ 33 :=
  Cores.words_le (.inl h)
theorem profileBytes_length (p : Profile) : (profileBytes p).length = 4 := by simp [profileBytes]
theorem profileBytes_inj {p p' : Profile} (h : Row p) (h' : Row p') (e : profileBytes p = profileBytes p') : p = p' := by
  have one : ∀ x, le 1 x = [⟨x % 256, Nat.mod_lt _ (by norm_num)⟩] := fun x => by simp [le]; rfl
  simp only [profileBytes, one, List.cons_append, List.nil_append, List.cons.injEq, Fin.mk.injEq, and_true] at e
  obtain ⟨e0, e1, e2, e3⟩ := e
  have := h.n_le; have := h'.n_le; have := h.f_le; have := h'.f_le; have := h.slots_le; have := h'.slots_le
  have := h.approvers; have := h'.approvers; have := h.block_eq; have := h'.block_eq
  have ef : p.form = p'.form := by
    cases a : p.form <;> cases b : p'.form <;> simp [a, b] at e0 ⊢ <;> split_ifs at e0 <;> omega
  rw [ef] at e0
  have ez : p.sealed = p'.sealed := by
    cases a : p.sealed <;> cases b : p'.sealed <;> simp [a, b] at e0 ⊢ <;> split_ifs at e0 <;> omega
  rw [ez] at e0
  have ea : p.approvers.val = p'.approvers.val := by split_ifs at e0 <;> omega
  have e1 : p.f.val = p'.f.val := by omega
  have es : p.slots.val = p'.slots.val := by omega
  have ec : constants p = constants p' := by
    have := h.row
    rw [ef, e1, es, h'.row] at this
    exact (Option.some.inj this).symm
  simp only [constants, List.cons_append, List.nil_append, List.cons.injEq] at ec
  obtain ⟨c0, c1, c2, c3, c4⟩ := ec
  have m : p.masks = p'.masks := Std.Array.ext _ _ (List.map_injective_iff.2 (fun (_ _ : Usize) => UScalar.eq_of_val_eq) c4)
  cases p; cases p'
  simp only [Profile.mk.injEq]
  exact ⟨ef, UScalar.eq_of_val_eq (by dsimp only at *; omega), UScalar.eq_of_val_eq e1, UScalar.eq_of_val_eq (by dsimp only at *; omega),
    UScalar.eq_of_val_eq c0, UScalar.eq_of_val_eq c1, UScalar.eq_of_val_eq c2, UScalar.eq_of_val_eq c3, m, UScalar.eq_of_val_eq es,
    UScalar.eq_of_val_eq ea, ez⟩
theorem row_sealed (p : Profile) (b : Bool) : Row { p with sealed := b } ↔ Row p :=
  ⟨fun h => ⟨h.row, h.holders, h.stages, h.slots, h.approvers⟩, fun h => ⟨h.row, h.holders, h.stages, h.slots, h.approvers⟩⟩

end Refine.NunatakCores.Proof
