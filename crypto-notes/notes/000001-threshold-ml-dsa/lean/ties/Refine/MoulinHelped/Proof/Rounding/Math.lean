import Refine.MoulinHelped.Core.Proof.Encode.Math
import Refine.MoulinHelped.Core.Proof.Field.Fp
import Refine.MoulinHelped.Core.Proof.Field.Fq
import Refine.MoulinHelped.Core.Proof.Fips.BitsMath
import Refine.MoulinHelped.Core.Proof.Stream.Kept
import Refine.MoulinHelped.Statement.Round
open Common Moulin MoulinHelped
/-! # The mathematics of the audit -/
noncomputable section
namespace Refine.Helped.Audit
open Finset Shared.Games Moulin.Proof

/-! ## The draw of the audited candidates -/
theorem served_succ {s : MoulinHelped.Stream} {k m start : ℕ} : Served s (k + 1) m start ↔
    s.Unspent m start 1 ∧ Served s k (m - 1) (start + ((s.kept m start).headD 0).2 + 1) := by rw [Served, unspent_one]
/-- The numbers below n outside A, rising. -/
def outside (n : ℕ) (A : Finset ℕ) : List ℕ := (List.range n).filter (· ∉ A)
theorem outside_empty (n : ℕ) : outside n ∅ = List.range n := by simp [outside]
theorem outside_nodup (n : ℕ) (A : Finset ℕ) : (outside n A).Nodup := List.nodup_range.filter _
theorem outside_erase {n : ℕ} {A : Finset ℕ} {x : ℕ} (h : x < (outside n A).length) :
    (outside n A).eraseIdx x = outside n (insert (outside n A)[x] A) := by
  rw [← (outside_nodup n A).erase_getElem x h, (outside_nodup n A).erase_eq_filter]
  generalize (outside n A)[x] = a
  simp only [outside, List.filter_filter]
  exact List.filter_congr fun y _ => by by_cases y = a <;> simp [*]
theorem outside_lt {n : ℕ} {A : Finset ℕ} {c : ℕ} (h : c ∈ outside n A) : c < n := List.mem_range.1 (List.mem_filter.1 h).1
theorem inside_sort {n : ℕ} {A : Finset ℕ} (h : A ⊆ range n) : (List.range n).filter (· ∈ A) = A.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((List.pairwise_le_range).filter _) (A.pairwise_sort _) ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (A.sort_nodup _)).2 fun a => ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, mem_sort]
  exact ⟨fun x => x.2, fun x => ⟨mem_range.1 (h x), x⟩⟩
/-- K of T + K candidates are drawn. After some draws, A holds the candidates drawn, start is the next byte, and k draws
are left. -/
def Midway (s : MoulinHelped.Stream) (T K k : ℕ) (A : Finset ℕ) (start : ℕ) : Prop :=
  (outside (T + K) A).length = T + k ∧ A ⊆ range (T + K) ∧ start ≤ 1026 * (K - k) ∧ Served s k (T + k) start ∧
    audited s K (List.range (T + K)) 0 = (A ∪ (audited s k (outside (T + K) A) start).1, (audited s k (outside (T + K) A) start).2)
theorem midway_start {s : MoulinHelped.Stream} {T K : ℕ} (h : Served s K (T + K) 0) : Midway s T K K ∅ 0 :=
  ⟨by simp [outside_empty], by simp, by simp, h, by simp [outside_empty]⟩
theorem Midway.step {s : MoulinHelped.Stream} {T K k A start} (h : Midway s T K (k + 1) A start) (hk : k < K) {x i : ℕ}
    (e : (s.kept (T + (k + 1)) start).headD 0 = (x, i)) (hx : x < (outside (T + K) A).length) (hi : i < 1026) :
    Midway s T K k (insert (outside (T + K) A)[x] A) (start + i + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have er := outside_erase hx
  refine ⟨by rw [← er, List.length_eraseIdx_of_lt hx, h1]; rfl, insert_subset (mem_range.2 (outside_lt (List.getElem_mem hx))) h2,
    by omega, by have := (served_succ.1 h4).2; rwa [e] at this, ?_⟩
  rw [h5, audited.eq_2, h1, e]
  dsimp only
  rw [er, List.getD_eq_getElem _ _ hx, union_insert, insert_union]
theorem Midway.end {s : MoulinHelped.Stream} {T K A start} (h : Midway s T K 0 A start) : audited s K (List.range (T + K)) 0 = (A, start) := by
  rw [h.2.2.2.2]; simp [audited]

/-! ## The bound of the audit -/
theorem joined_any {m n : ℕ} [NeZero m] [NeZero n] (co : m.Coprime n) (one : (m : ℤ) ≡ 1 [ZMOD n]) (z : ℤ) {a b : ℕ}
    (ea : a = (z : ZMod m).val) (eb : b = ((z : ZMod n) - a).val) :
    (if (a + m * b : ℤ) > m * n / 2 then (a + m * b : ℤ) - m * n else a + m * b) = (z : ZMod (m * n)).valMinAbs := by
  have ha : a < m := ea ▸ ZMod.val_lt _
  have hb : b < n := eb ▸ ZMod.val_lt _
  have hp : (a : ℤ) ≡ z [ZMOD m] := by rw [← ZMod.intCast_eq_intCast_iff, ea]; simp
  have hq : (b : ℤ) ≡ z - a [ZMOD n] := by rw [← ZMod.intCast_eq_intCast_iff, eb, Int.cast_natCast, ZMod.natCast_zmod_val]; simp
  have m1 : (a + m * b : ℤ) ≡ z [ZMOD m] := by
    simpa using hp.add (Int.modEq_zero_iff_dvd.2 (dvd_mul_right (m : ℤ) b))
  have m2 : (a + m * b : ℤ) ≡ z [ZMOD n] := by simpa using (Int.ModEq.refl (a : ℤ)).add (one.mul hq)
  have hi : (a + m * b : ℤ) < m * n := by
    have : (b : ℤ) + 1 ≤ n := by exact_mod_cast hb
    have : (a : ℤ) < m := by exact_mod_cast ha
    nlinarith
  have lo : (0 : ℤ) ≤ a + m * b := by positivity
  generalize (a + m * b : ℤ) = sum at *
  have e : sum ≡ z [ZMOD ((m * n : ℕ) : ℤ)] := by
    rw [Nat.cast_mul]; exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).1 ⟨m1, m2⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have v : ((z : ZMod (m * n)).val : ℤ) = sum := by
    rw [ZMod.val_intCast, ← e.eq, Int.emod_eq_of_lt lo (by exact_mod_cast hi)]
  rw [ZMod.valMinAbs_def_pos, v]
  have : ((z : ZMod (m * n)).val ≤ m * n / 2) ↔ sum ≤ m * n / 2 := by rw [← v]; norm_cast
  simp only [this]
  split_ifs <;> first | omega | simp
/-- The integer of least size with the residues of z mod P and mod q is the centred residue of z mod P q. -/
theorem joined_eq (z : ℤ) {a b : ℕ} (ea : a = (z : Fp).val) (eb : b = ((z : Fq) - a).val) :
    (if (a + Moulin.P * b : ℤ) > Moulin.P * q / 2 then (a + Moulin.P * b : ℤ) - Moulin.P * q else a + Moulin.P * b) = (z : ZMod (Moulin.P * q)).valMinAbs :=
  joined_any (by norm_num) (by decide) z ea eb
/-- The test against 2^59 refuses no sum that the bound passes. -/
theorem small_iff (x : ℤ) (n : ℕ) (hn : n ≤ 2816 * 32 * 128) :
    (|x| < 2 ^ 59 ∧ 500 * x ^ 2 ≤ 8027 * n * Moulin.P ^ 2) ↔ 500 * x ^ 2 ≤ 8027 * n * Moulin.P ^ 2 := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : (n : ℤ) ≤ 2816 * 32 * 128 := by exact_mod_cast hn
  have p : ((Moulin.P : ℕ) : ℤ) ^ 2 < 2 ^ 88 := by decide
  by_contra c
  have : (2 ^ 59 : ℤ) ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (by positivity) (not_lt.1 c) 2
  nlinarith [sq_nonneg ((Moulin.P : ℕ) : ℤ)]

/-! ## Rounding -/
open Moulin.Engine (nth)
/-- The lift of coordinate g. -/
def liftAt (r : Row) (g : ℕ) : ℕ := if g < 1280 then r.lift1 else r.lift2
/-- Coordinate g of the rounded values of x under the dithers d. -/
def roundedAt (r : Row) (x : ℕ → Fp) (d : ℕ → ℤ) (g : ℕ) : Fq := ((d g + (-(q * (x g * liftAt r g)) - d g : Fp).valMinAbs : ℤ) : Fq)
/-- The dithers of candidate c at the party with this number, under a seed, by the distributions of the row r. -/
def dithersOf (X : Tables) (r : Row) (sid nu seed : Bytes) (seat c : ℕ) : Pair :=
  ditherOf r fun j => X.gOf "dither" [seed, sid, nu, le 2 seat, le 2 c, le 2 j]
/-- Seed number k of seeds in a row. -/
def seedAt (seeds : Bytes) (k : ℕ) : Bytes := (seeds.drop (64 * k)).take 64
/-- The place among the values of all candidates of value n of the audited ones. -/
def placeOf (A : Finset ℕ) (n : ℕ) : ℕ := 2816 * (A.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816
/-- The sum of x on row g. -/
def onRow {R : Type} [AddCommMonoid R] (K : ℕ) (rows : ℕ → ℕ → Bool) (g : ℕ) (x : ℕ → R) : R := ∑ n ∈ range (2816 * K) with rows g n, x n
theorem rounded_flat {G : Setup} (t : MoulinHelped.Task G) (x : ℕ → Fp) (d : Pair) {g : ℕ} (hg : g < 2816) :
    ((flat (rounded t x d) g : ℤ) : Fq) = roundedAt t.row x (flat d) g := by
  unfold flat roundedAt liftAt rounded
  by_cases h1 : g < 1280
  · simp only [h1, if_true, nth, dif_pos, residue, both, Prod.fst_add, Pi.add_apply]
    congr 3; ring
  · have h2 : g - 1280 < 6 * 256 := by omega
    simp only [h1, if_false, nth, h2, dif_pos, residue, both, Prod.snd_add, Pi.add_apply]
    rw [show 1280 + (g - 1280) = g by omega]
    congr 3; ring
end Refine.Helped.Audit
