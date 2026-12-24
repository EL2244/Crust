import Refine.GlazeNamed.Statement.Own
import Refine.Glaze.Proof.Wide
/-! # The numbers of the rows -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes q)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Aeneas Aeneas.Std Aeneas.Std.WP Result glaze

/-- The numbers that the crate derives are the roundings that the game takes, with ln 2 between lo and hi over 2^140. -/
def Near (ρ : Row) : Prop :=
  let m := multiplier ρ.bt
  let b := scaled ρ.bt
  let h := Glaze.units (halfSquare ρ.bt)
  let L := Glaze.units (ρ.level * 2 ^ 64 / 1000)
  let C : ℤ := 6 * 9 ^ 6
  m = ρ.m₀ ∧ 1 ≤ m ∧ 0 ≤ b ∧ 1 ≤ L ∧
  (b * 10000 * m * hi ≤ C * ρ.bt * 2 ^ 140 ∧ C * ρ.bt * 2 ^ 140 < (b + 1) * 10000 * m * lo) ∧
  ((2 * h - 1) * C ^ 2 * 2 ^ 140 ≤ (b * m) ^ 2 * (3 * 2 ^ 37) * lo ∧ (b * m) ^ 2 * (3 * 2 ^ 37) * hi < (2 * h + 1) * C ^ 2 * 2 ^ 140) ∧
  ((2 * L - 1) * 1000 * hi ≤ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 ∧ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 < (2 * L + 1) * 1000 * lo) ∧
  (((q : ℤ) - 1) / 2 ^ ρ.bits = ρ.cell ∧ width ρ.ten = ρ.bits) ∧ 256 * ρ.T' ≤ ρ.dev₁ ^ 2 ∧ ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') ≤ 12 * ρ.dev₂ ^ 2 ∧
  (ρ.dev₀ ≠ 0 → ρ.dev₂ ≤ ρ.dev₀)
instance (ρ) : Decidable (Near ρ) := by unfold Near; dsimp only; infer_instance
theorem rows_near : ∀ ρ ∈ rows, Near ρ := by decide +kernel

def line (σ : Row) : Wide.Class × List ℤ :=
  (Wide.c65, [σ.number, σ.T, σ.N, σ.T', σ.bits, σ.dev₁, σ.dev₂, σ.dev₀, σ.bt, σ.level, σ.chain, σ.K, σ.bar].map (↑))
theorem sameRows : SameRows := by
  obtain ⟨a, e, tab, -⟩ := spec_imp_exists Wide.rows_spec
  have is (r) : IsListed r ↔ r ∈ a.val := ⟨fun ⟨b, e', m⟩ => by rw [e, ok.injEq] at e'; exact e' ▸ m, fun m => ⟨a, e, m⟩⟩
  have one : ∀ x ∈ a.val.map Wide.shown, x.1.1 = .MlDsa65 → ∃ σ ∈ rows, x = line σ := by
    rw [tab]
    simp only [List.forall_mem_append, List.forall_mem_flatMap, Wide.centred, Wide.plain, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true, Wide.one87, Wide.rime87, List.forall_mem_map, reduceCtorEq, line, Prod.mk.injEq, true_and, Wide.c65, true_imp_iff]
    repeat' apply And.intro
    all_goals exact List.mem_map.1 (show _ ∈ rows.map (line · |>.2) by decide +kernel) |>.imp fun _ h => ⟨h.1, h.2.symm⟩
  have two : ∀ σ ∈ rows, line σ ∈ a.val.map Wide.shown := by
    rw [tab]
    simp only [List.mem_append, List.mem_flatMap, Wide.centred, Wide.plain, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      List.mem_map, line, Prod.mk.injEq, Wide.c65, Wide.one87, Wide.rime87, reduceCtorEq, false_and, and_false, exists_false, and_self, true_and]
    decide +kernel
  exact ⟨fun r h f => one _ (List.mem_map_of_mem ((is r).1 h)) f, fun σ h => by
    obtain ⟨r, m, e⟩ := List.mem_map.1 (two σ h); exact ⟨r, (is r).2 m, e⟩⟩

/-- A value in nats rounds to z units. -/
theorem units_eq {x : ℝ} {z : ℤ} (h1 : (2 * z - 1) * Real.log 2 ≤ 2 * x * (3 * 2 ^ 37)) (h2 : 2 * x * (3 * 2 ^ 37) < (2 * z + 1) * Real.log 2) :
    Glaze.Game.units x = z := by
  have p := log_pos
  rw [Glaze.Game.units, round_eq_iff, Glaze.unit, div_div_eq_mul_div]
  exact ⟨by rw [le_div_iff₀ p]; linarith, by rw [div_lt_iff₀ p]; linarith⟩
theorem window_eq : Row.window = 2081966214290 := by
  have a := (between (a := 2 * 2081966214290 - 1) (by norm_num)).2
  have b := (between (a := 2 * 2081966214290 + 1) (by norm_num)).1
  norm_num [lo, hi] at a b
  exact units_eq (by push_cast; linarith) (by push_cast; linarith)

/-- The fields of a printed row. -/
theorem Prints.fields {r σ} (h : Prints r σ) : r.format = .MlDsa65 ∧ r.number.val = σ.number ∧ r.t.val = σ.T ∧ r.n.val = σ.N ∧ r.signers.val = σ.T' ∧
    r.cell_bits.val = σ.bits ∧ r.dev1.val = σ.dev₁ ∧ r.dev2.val = σ.dev₂ ∧ r.dev0.val = σ.dev₀ ∧ r.b.val = σ.bt ∧ r.level.val = σ.level ∧
    r.chain.val = σ.chain ∧ r.per_block.val = σ.K ∧ r.bar.val = σ.bar := by
  simp only [Prints, Wide.shown, Wide.c65, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, Nat.cast_inj, and_true] at h
  exact ⟨h.1.1, h.2⟩
/-- The variance b of the row, as integers. -/
abbrev varOf (σ : Row) (b : Fin 3) : ℤ × ℤ := ((Spec.variance σ b).1, (Spec.variance σ b).2)
/-- What the crate derives at a printed row. -/
theorem Prints.derived {r d} {ρ : Row} (h : Prints r ρ) (hρ : ρ ∈ rows) (D : Derives r d) : d.m0.val = ρ.m₀ ∧ d.b.val = ρ.b ∧ d.half_b2_units.val = ρ.half ∧
    d.level.val = ρ.start ∧ d.window.val = Row.window ∧ d.cell.val = ρ.cell ∧ d.inverse_scale.val = inverseScale ρ ∧
    (pairs [d.var1, d.var0, d.var2]).map (fun v => (v.1 - 16 ^ 2 * v.2, v.2)) = [varOf ρ 0, varOf ρ 1, varOf ρ 2] := by
  obtain ⟨-, -, -, -, fs, fc, f1, f2, f0, fb, fl, -⟩ := h.fields
  obtain ⟨n3, n4, n5, n6, n7, n8, n9, ⟨cell, -⟩, p1, p2, p0⟩ := rows_near ρ hρ
  obtain ⟨⟨-, -, ec⟩, ⟨em, -, eb, ei⟩, ⟨-, eh⟩, ⟨eL, eW, -⟩, ev, ew⟩ := D
  rw [fb] at em eb ei eh
  rw [fl] at eL
  rw [fc, cell] at ec
  rw [← em] at ei
  simp only [← em, ← eb, ← eh, ← eL] at n3 n4 n5 n6 n7 n8 n9
  have p := log_pos
  have m1 : (1 : ℝ) ≤ d.m0.val := by exact_mod_cast n4
  have b0 : (0 : ℝ) ≤ d.b.val := by exact_mod_cast n5
  have L1 : (1 : ℝ) ≤ d.level.val := by exact_mod_cast n6
  have sc : ρ.scale = 9 ^ 6 * 6 / (d.m0.val * Real.log 2) := by rw [Row.scale, n3]; norm_cast
  have mp : 0 < d.m0.val * Real.log 2 := by positivity
  have vb : d.b.val = ρ.b := by
    have c1 : (d.b.val : ℝ) * 10000 * d.m0.val * hi ≤ 6 * 9 ^ 6 * ρ.bt * 2 ^ 140 := by exact_mod_cast n7.1
    have c2 : (6 * 9 ^ 6 * ρ.bt * 2 ^ 140 : ℝ) < (d.b.val + 1) * 10000 * d.m0.val * lo := by exact_mod_cast n7.2
    have a := (between (a := d.b.val * 10000 * d.m0.val) (by positivity)).2
    have b := (between (a := (d.b.val + 1) * 10000 * d.m0.val) (by positivity)).1
    rw [Row.b, eq_comm, Int.floor_eq_iff, sc, div_mul_eq_mul_div, div_div, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have vh : d.half_b2_units.val = ρ.half := by
    have c1 : (2 * d.half_b2_units.val - 1 : ℝ) * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 ≤ (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37) * lo := by
      exact_mod_cast n8.1
    have c2 : ((d.b.val : ℝ) * d.m0.val) ^ 2 * (3 * 2 ^ 37) * hi < (2 * d.half_b2_units.val + 1) * (6 * 9 ^ 6) ^ 2 * 2 ^ 140 := by
      exact_mod_cast n8.2
    have a := between (a := (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37)) (by positivity)
    have e : 2 * ((d.b.val / ρ.scale) ^ 2 / 2) * (3 * 2 ^ 37) =
        (d.b.val * d.m0.val) ^ 2 * (3 * 2 ^ 37) * Real.log 2 / (6 * 9 ^ 6) ^ 2 * Real.log 2 := by rw [sc]; field_simp
    rw [Row.half, Row.B, ← vb, eq_comm]
    refine units_eq (e ▸ mul_le_mul_of_nonneg_right ?_ p.le) (e ▸ mul_lt_mul_of_pos_right ?_ p)
    · rw [le_div_iff₀ (by positivity)]; linarith [a.1]
    · rw [div_lt_iff₀ (by positivity)]; linarith [a.2]
  have vL : d.level.val = ρ.start := by
    have c1 : (2 * d.level.val - 1 : ℝ) * 1000 * hi ≤ 2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 := by exact_mod_cast n9.1
    have c2 : (2 * ρ.level * (3 * 2 ^ 37) * 2 ^ 140 : ℝ) < (2 * d.level.val + 1) * 1000 * lo := by exact_mod_cast n9.2
    have a := (between (a := (2 * d.level.val - 1) * 1000) (by linarith)).2
    have b := (between (a := (2 * d.level.val + 1) * 1000) (by linarith)).1
    exact (units_eq (by linarith) (by linarith)).symm
  refine ⟨n3, vb, vh, vL, by rw [eW, window_eq]; decide +kernel, ec, by rw [ei, n3, inverseScale], ?_⟩
  simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true, f1, f2, f0, fs, ec] at ev ew ⊢
  have p3 : ρ.T' * ρ.cell ^ 2 + 256 * (12 * ρ.T') ≤ 12 * (if ρ.dev₀ ≠ 0 then ρ.dev₀ else ρ.dev₂) ^ 2 := by
    split
    · exact p2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (p0 ‹_›) 2))
    · exact p2
  simp only [ev.1.1, ev.1.2, ev.2.1, ev.2.2, ew.1, ew.2, Spec.variance, if_true, Fin.reduceEq, if_false, true_and, false_and, Nat.sub_sub,
    Nat.cast_sub p1, Nat.cast_sub p2, Nat.cast_sub p3, Nat.cast_eq_zero]
  push_cast
  refine ⟨⟨by ring, trivial⟩, ⟨?_, rfl⟩, by ring, rfl⟩
  by_cases c : ρ.dev₀ = 0 <;> simp [c] <;> ring

end Refine.Glaze.Play
