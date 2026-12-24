import Refine.Glaze.Proof.Parts.Derive
import Refine.Glaze.Proof.Parts.Units
/-! # The rows -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

/-- The printed numbers of a row: l, k, T, N, signers, bits, chain and block, then the deviations, B and the level. -/
structure Line where
  (l k t n signers bits chain block : ℕ)
  (dev1 dev2 b level : ℤ)
  deriving DecidableEq
def lineOf (r : params.Row) : Line := ⟨(par (setOf r.format)).l, (par (setOf r.format)).k, r.t.val, r.n.val, r.signers.val,
  r.cell_bits.val, r.chain.val, r.per_block.val, r.dev1.val, r.dev2.val, r.b.val, r.level.val⟩
def lo : ℤ := 966106166171702452789019208761976768099341
def hi : ℤ := 966106166171702452789019208761976768099345
/-- What the numbers of a line meet, in integers, with ln 2 between lo and hi over 2^140. -/
def Line.Holds (x : Line) : Prop :=
  let m := multiplier x.b
  let b := scaled x.b
  let v := ln2Wide * m / (9 ^ 6 * 6)
  let h := units (halfSquare x.b)
  let L := units (x.level * 2 ^ 64 / 1000)
  let C : ℤ := 6 * 9 ^ 6
  let v2 : ℤ := 12 * x.dev2 ^ 2 - x.signers * ((q - 1) / 2 ^ x.bits) ^ 2
  ((5 ≤ x.t ∧ x.t ≤ x.signers ∧ x.signers ≤ x.n ∧ x.n ≤ 25) ∧ x.n - x.t ≤ 8) ∧
  ((x.bits = 10 ∨ x.bits = 11) ∧ 1 ≤ x.block ∧ x.block ≤ 388 ∧ x.chain ≤ 23 ∧ 0 < x.dev2 ∧ x.dev2 < 2 ^ 15) ∧
  (100 ≤ x.b ∧ x.b ≤ 2000 ∧ 0 < x.level ∧ x.level < 6000 ∧ 0 ≤ x.dev1 ∧ x.dev1 ≤ 2 ^ 18) ∧
  (0 ≤ b ∧ b < 2 ^ 16 ∧ 0 ≤ v ∧ v < 2 ^ 108 ∧ 1 ≤ m ∧ m ≤ 12) ∧
  ((v - 2) * C * 2 ^ 14 ≤ m * lo ∧ m * hi ≤ (v + 2) * C * 2 ^ 14) ∧
  ((x.b * 2 ^ 18 - 10000) * C * 2 ^ 140 ≤ b * m * lo * 10000 * 2 ^ 18 ∧ b * m * hi * 10000 ≤ x.b * C * 2 ^ 140) ∧
  ((h - 1) * 2 * C ^ 2 * 2 ^ 140 ≤ (b * m) ^ 2 * lo * (3 * 2 ^ 37) ∧ (b * m) ^ 2 * hi * (3 * 2 ^ 37) ≤ (h + 1) * 2 * C ^ 2 * 2 ^ 140) ∧
  (1 ≤ L ∧ (L - 1) * hi * 1000 ≤ x.level * (3 * 2 ^ 37) * 2 ^ 140 ∧ x.level * (3 * 2 ^ 37) * 2 ^ 140 ≤ (L + 1) * lo * 1000) ∧
  Gauss.Fits ((x.dev1 ^ 2 - 16 ^ 2 * x.signers).toNat, x.signers) ((v2 - 16 ^ 2 * (12 * x.signers)).toNat, 12 * x.signers) x.l x.k ∧
  (16 ^ 2 * x.signers < x.dev1 ^ 2 ∧ x.dev1 ^ 2 < 2 ^ 35 ∧ 16 ^ 2 * (12 * x.signers) < v2 ∧ v2 < 2 ^ 35)
instance (x : Line) : Decidable x.Holds := by unfold Line.Holds; dsimp only; infer_instance

/-- The same for the variance of polynomial l. -/
def Line.Wide (x : Line) (dev0 : ℤ) : Prop :=
  let v0 : ℤ := 12 * (if dev0 = 0 then x.dev2 else dev0) ^ 2 - x.signers * ((q - 1) / 2 ^ x.bits) ^ 2
  (0 ≤ dev0 ∧ dev0 ≤ 2 ^ 18 ∧ dev0 ≠ x.dev2) ∧ Gauss.FitsPlanes ((v0 - 16 ^ 2 * (12 * x.signers)).toNat, 12 * x.signers) 1 ∧
    16 ^ 2 * (12 * x.signers) < v0 ∧ v0 < 2 ^ 36
instance (x : Line) (d) : Decidable (x.Wide d) := by unfold Line.Wide; dsimp only; infer_instance
def RowGood (r : params.Row) : Prop := (lineOf r).Holds ∧ (lineOf r).Wide r.dev0.val

theorem rows_plain {r : params.Row} (h : IsRow r) :
    (lineOf r).Holds ∧ (lineOf r).Wide 0 ∧ r.number.val = 0 ∧ r.dev0.val = 0 := by
  rcases h with ⟨a, e, m⟩ | ⟨a, e, m⟩ | ⟨a, e, m⟩
  · have : params.ROWS ⦃ a => ∀ r ∈ a.val, (lineOf r).Holds ∧ (lineOf r).Wide 0 ∧ r.number.val = 0 ∧ r.dev0.val = 0 ⦄ := by
      have row : ∀ t n d1 d2 (b lv : I64) c p, |b.val| < 2 ^ 20 → |lv.val| < 2 ^ 20 → params.row65 t n d1 d2 b lv c p ⦃ r =>
          lineOf r = ⟨5, 6, t.val, n.val, t.val, 10, c.val, p.val, d1.val, d2.val, b.val * 10, lv.val * 10⟩ ∧
          r.number.val = 0 ∧ r.dev0.val = 0 ⦄ := by
        intro t n d1 d2 b lv c p h1 h2
        have := abs_lt.1 h1
        have := abs_lt.1 h2
        unfold params.row65
        step as ⟨x, ex⟩
        step as ⟨y, ey⟩
        simp only [lineOf, ex, ey]; exact ⟨rfl, rfl, rfl⟩
      unfold params.ROWS
      iterate 12 (refine spec_bind (row _ _ _ _ _ _ _ _ (by decide) (by decide)) fun _ ⟨_, _, _⟩ => ?_)
      simp only [spec_ok, Array.make, Array.from_val, List.forall_mem_cons, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, *]
      simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
      decide +kernel
    rw [e] at this
    exact (spec_ok _).1 this r m
  · unfold params.ROWS_87 params.row87 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, lineOf, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel
  · unfold params.ROWS_65_GROUPS params.row65_cells11 at e
    simp only [bind_tc_ok, ok.injEq] at e
    subst e
    revert r
    simp only [Array.make, Array.from_val, List.forall_mem_cons, lineOf, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    decide +kernel

theorem rows_hold {r : params.Row} (h : IsRow r) : RowGood r :=
  let ⟨a, b, _, c⟩ := rows_plain h; ⟨a, c ▸ b⟩

theorem lo_le : (lo : ℝ) / 2 ^ 140 ≤ Real.log 2 := by rw [lo]; push_cast; exact log_two_lo
theorem le_hi : Real.log 2 ≤ (hi : ℝ) / 2 ^ 140 := by rw [hi]; push_cast; exact log_two_hi
/-- A product with ln 2 lies between those with its two bounds. -/
theorem between {a : ℝ} (ha : 0 ≤ a) : a * lo ≤ a * Real.log 2 * 2 ^ 140 ∧ a * Real.log 2 * 2 ^ 140 ≤ a * hi := by
  have l := (div_le_iff₀ (by positivity)).1 lo_le
  have u := (le_div_iff₀ (by positivity)).1 le_hi
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left l ha, mul_le_mul_of_nonneg_left u ha⟩
theorem within_unit {L x : ℝ} (h0 : 1 ≤ L) (h1 : (L - 1) * hi ≤ x * (3 * 2 ^ 37) * 2 ^ 140) (h2 : x * (3 * 2 ^ 37) * 2 ^ 140 ≤ (L + 1) * lo) :
    |Glaze.unit * L - x| ≤ Glaze.unit := by
  have a := (between (a := L - 1) (by linarith)).2
  have b := (between (a := L + 1) (by linarith)).1
  rw [Glaze.unit, abs_le]
  constructor <;> linarith

theorem sized {r : params.Row} {d : params.Derived} (h : RowGood r) (D : Derives r d) : Sized r d := by
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩, w0, w1, w2, w3⟩ := h
  obtain ⟨⟨-, -, cell⟩, ⟨em, -, eb, ev⟩, ⟨-, eh⟩, ⟨eL, eW, -⟩, vs, v0⟩ := D
  simp only [lineOf, ← cell] at w0 w1 w2 w3
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at v0
  simp only [lineOf] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  rw [← em] at ev
  simp only [← em, ← eb, ← ev, ← eh, ← eL, ← cell] at s4 s5 s6 s7 s8 s9 s10
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at vs
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := vs
  have p := log_pos
  have m1 : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast s4.2.2.2.2.1
  have m2 : (d.m0.val : ℝ) ≤ 12 := by exact_mod_cast s4.2.2.2.2.2
  have b0 : (0 : ℝ) ≤ d.b.val := by exact_mod_cast s4.1
  have mp : 0 < d.m0.val * Real.log 2 := by positivity
  have quot : ∀ x : ℝ, x / realScale d = x * d.m0.val * Real.log 2 / (6 * 9 ^ 6) := fun x => by rw [realScale]; field_simp
  refine ⟨s1.1, s1.2, s2, ⟨⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.1⟩, s4.2.2.2.2⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, s3.2.2.1, s3.2.2.2.1⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [realScale, le_div_iff₀ mp]
    have := Real.log_two_lt_d9
    nlinarith
  · have c1 : ((d.inverse_scale.val : ℝ) - 2) * (6 * 9 ^ 6) * 2 ^ 14 ≤ d.m0.val * lo := by exact_mod_cast s5.1
    have c2 : (d.m0.val : ℝ) * hi ≤ (d.inverse_scale.val + 2) * (6 * 9 ^ 6) * 2 ^ 14 := by exact_mod_cast s5.2
    have := between (a := d.m0.val) (by linarith)
    rw [quot, abs_le]
    constructor <;> linarith [this.1, this.2]
  · rw [realScale, mul_assoc, div_mul_cancel₀ _ mp.ne']
  · have c1 : ((r.b.val : ℝ) * 2 ^ 18 - 10000) * (6 * 9 ^ 6) * 2 ^ 140 ≤ d.b.val * d.m0.val * lo * 10000 * 2 ^ 18 := by
      exact_mod_cast s6.1
    have c2 : (d.b.val : ℝ) * d.m0.val * hi * 10000 ≤ r.b.val * (6 * 9 ^ 6) * 2 ^ 140 := by exact_mod_cast s6.2
    have := between (a := d.b.val * d.m0.val) (by positivity)
    rw [quot, abs_le]
    constructor <;> linarith [this.1, this.2]
  · have c1 : ((d.half_b2_units.val : ℝ) - 1) * 2 * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 ≤ (d.b.val * d.m0.val) ^ 2 * lo * (3 * 2 ^ 37) := by
      exact_mod_cast s7.1
    have c2 : ((d.b.val : ℝ) * d.m0.val) ^ 2 * hi * (3 * 2 ^ 37) ≤ (d.half_b2_units.val + 1) * 2 * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 := by
      exact_mod_cast s7.2
    have := between (a := (d.b.val * d.m0.val) ^ 2) (by positivity)
    rw [quot, Glaze.unit]
    generalize (d.b.val : ℝ) * d.m0.val = y at c1 c2 this
    have e : (y * Real.log 2 / (6 * 9 ^ 6)) ^ 2 / 2 - Real.log 2 / (3 * 2 ^ 37) * d.half_b2_units.val =
      Real.log 2 / (3 * 2 ^ 37) * (y ^ 2 * Real.log 2 * (3 * 2 ^ 37) / (2 * (6 * 9 ^ 6) ^ 2) - d.half_b2_units.val) := by ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩) <;> linarith [this.1, this.2]
  · have c1 : ((d.level.val : ℝ) - 1) * hi * 1000 ≤ r.level.val * (3 * 2 ^ 37) * 2 ^ 140 := by exact_mod_cast s8.2.1
    have c2 : (r.level.val : ℝ) * (3 * 2 ^ 37) * 2 ^ 140 ≤ (d.level.val + 1) * lo * 1000 := by exact_mod_cast s8.2.2
    exact within_unit (by exact_mod_cast s8.1) (by linarith) (by linarith)
  · rw [eW, show units (350 * 2 ^ 64 / 100) = 2081966214290 by decide +kernel]
    exact within_unit (by norm_num) (by norm_num [hi]) (by norm_num [lo])
  · dsimp only
    rw [a1, a2, a3, a4, show (12 * (r.signers.val : ℤ)).toNat = 12 * r.signers.val by omega, Int.toNat_natCast]
    exact s9
  · simp only [pairs, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rw [a1, a2, a3, a4]
    omega
  · rw [← v0.1] at w1 w2 w3
    refine ⟨?_, by omega, by omega, by omega, w3, fun e => ?_, fun e => ?_⟩
    · rw [v0.2, show (12 * (r.signers.val : ℤ)).toNat = 12 * r.signers.val by omega]; exact w1
    · by_contra c
      have := v0.1
      rw [if_neg c, e, a3] at this
      exact w0.2.2 ((pow_left_inj₀ (n := 2) w0.1 s2.2.2.2.2.1.le (by norm_num)).1 (by linarith))
    · rw [if_pos e] at v0
      exact Prod.ext (IScalar.eq_of_val_eq (v0.1.trans a3.symm)) (IScalar.eq_of_val_eq (v0.2.trans a4.symm))

theorem unit_bounds : 1 / 10 ^ 12 ≤ Glaze.unit ∧ Glaze.unit ≤ 2 / 10 ^ 12 := by
  have := Real.log_two_lt_d9
  have := Real.log_two_gt_d9
  rw [Glaze.unit]
  constructor <;> linarith

theorem setting_ok (g : session.Group) (S : Sized g.row g.derived) (h1 : g.per_block.val ≤ 2 ^ 10)
    (h2 : g.public.pk.length < 2 ^ 30) (h3 : g.proof.salt_bytes.val < 2 ^ 10) : (setting g).Ok g := by
  obtain ⟨u0, u1⟩ := unit_bounds
  have small : ∀ {z : ℤ} {x : ℝ}, |Glaze.unit * z - x| ≤ Glaze.unit → 1 / 10 ^ 11 ≤ x → x ≤ 7 → 0 ≤ z ∧ z < 2 ^ 44 := by
    intro z x h a b
    have := abs_le.1 h
    constructor
    · by_contra c
      have : (z : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 c).le
      nlinarith
    · by_contra c
      have : (2 : ℝ) ^ 44 ≤ z := by exact_mod_cast not_lt.1 c
      nlinarith
  have l0 : (1 : ℝ) ≤ g.row.level.val := by exact_mod_cast S.window.2.2.1
  have l1 : (g.row.level.val : ℝ) ≤ 6000 := by exact_mod_cast S.window.2.2.2.le
  have L := small S.window.1 (by linarith) (by linarith)
  have W := small S.window.2.1 (by norm_num) (by norm_num)
  have H : |g.derived.half_b2_units.val| < 2 ^ 44 := by
    have b0 : (0 : ℝ) ≤ g.derived.b.val := by exact_mod_cast S.scaled.1.1
    have b1 : (g.derived.b.val : ℝ) ≤ 2 ^ 16 := by exact_mod_cast S.scaled.1.2.1.le
    have s := S.scale.1
    have x1 : g.derived.b.val / realScale g.derived ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have x0 : 0 ≤ g.derived.b.val / realScale g.derived := div_nonneg b0 (by linarith)
    have := abs_le.1 S.half
    generalize g.derived.b.val / realScale g.derived = x at x0 x1 this
    have : |(g.derived.half_b2_units.val : ℝ)| < 2 ^ 44 := by
      rw [abs_lt]; constructor <;> nlinarith [this.1, this.2]
    exact_mod_cast this
  refine ⟨?_, h1, ⟨L.1, L.2, W.1, W.2⟩, ⟨S.scaled.1.1, S.scaled.1.2.1, ?_, ?_, H⟩, fun v hv => ?_, ⟨by simpa [setting] using h2, h3⟩,
    S.signers.2.1.trans S.signers.2.2.1, S.spare⟩
  · show 1 ≤ g.row.cell_bits.val ∧ g.row.cell_bits.val ≤ 15
    have := S.sizes.1; omega
  · show 0 ≤ g.derived.m0.val
    have := S.scaled.2; omega
  · show g.derived.m0.val < 2 ^ 20
    have := S.scaled.2; omega
  · have w := S.wide
    rcases List.mem_append.1 (show v ∈ pairs [g.derived.var1, g.derived.var2] ++ [(g.derived.var0.1.val, g.derived.var0.2.val)] from hv)
      with hv | hv
    · have := S.draw.2 v hv
      constructor <;> rw [abs_lt] <;> omega
    · cases List.mem_singleton.1 hv
      constructor <;> rw [abs_lt] <;> dsimp only <;> omega

theorem RowGood.printed {r} (h : RowGood r) : Printed r := by
  obtain ⟨⟨s1, s2, s3, -⟩, w, -⟩ := h
  simp only [lineOf] at s1 s2 s3
  exact ⟨by omega, by omega, by omega, by omega, s2.1, w.1, w.2.1⟩
theorem RowGood.derives {r} (h : RowGood r) : params.derive r ⦃ d => Derives r d ∧ Sized r d ⦄ :=
  spec_mono (derive_spec r h.printed) fun _ D => ⟨D, sized h D⟩
theorem rowsHold : RowsHold :=
  ⟨fun _ hr => (rows_hold hr).derives, setting_ok, by unfold tables.LOW tables.HIGH; decide +kernel, unit_bounds.2.trans (by norm_num)⟩

end Refine.Glaze
