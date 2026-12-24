import Refine.Glaze.Proof.Parts.Rows
import Refine.Glaze.Statement.Parts.Wide
/-! # The numbered rows -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

namespace Wide
theorem listed_eq (n f w a b c bits d e g x y ch pb bar h1 h2 h3) : list.listed n (f, w) (Array.make 3#usize [a, b, c] h1) bits
    (Array.make 3#usize [d, e, g] h2) (Array.make 2#usize [x, y] h3) ch pb bar = ok ⟨f, a, b, c, w, d, e, x, y, ch, bits, pb, n, g, bar⟩ := by
  simp [list.listed, Array.index_usize, Array.make]
theorem listed_same (n f w a bits d e g x y ch pb bar h2 h3) : list.listed n (f, w) (Array.repeat 3#usize a) bits
    (Array.make 3#usize [d, e, g] h2) (Array.make 2#usize [x, y] h3) ch pb bar = ok ⟨f, a, a, a, w, d, e, x, y, ch, bits, pb, n, g, bar⟩ :=
  listed_eq n f w a a a bits d e g x y ch pb bar rfl h2 h3
theorem rows_spec : list.ROWS ⦃ a => (a.val.map shown = (centred.flatMap fun (c, rows) =>
    rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) => (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++
      plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
        (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0])) ∧
    (∀ r ∈ a.val, (lineOf r).Holds ∧ (lineOf r).Wide r.dev0.val ∧ r.n.val - r.t.val ≤ 8) ∧ (a.val.map (·.number.val)).Nodup ⦄ := by
  unfold list.ROWS list.G65 list.ONE list.RIME
  simp only [listed_eq, listed_same, bind_tc_ok, spec_ok, params.WIDTHS_65, params.WIDTHS_RIME_87, params.WIDTHS_ONE_87]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [Array.make, Array.from_val, List.forall_mem_cons, lineOf, UScalar.ofNatCore_val_eq, IScalar.ofInt_val_eq,
      List.not_mem_nil, false_imp_iff, implies_true, and_true]
    iterate 49 refine ⟨by decide +kernel, ?_⟩
    decide +kernel
  · simp only [Array.make, Array.from_val, List.map_cons, List.map_nil, UScalar.ofNatCore_val_eq]
    decide +kernel
theorem tabled : Tabled := spec_mono rows_spec fun _ h => h.1
theorem listed_good {r} (h : IsListed r) : RowGood r ∧ r.n.val - r.t.val ≤ 8 := by
  obtain ⟨a, e, m⟩ := h
  have := rows_spec
  rw [e, spec_ok] at this
  exact ⟨⟨(this.2.1 r m).1, (this.2.1 r m).2.1⟩, (this.2.1 r m).2.2⟩
theorem rowsHold : RowsHold := ⟨fun _ h => (listed_good h).1.derives, fun _ h => (rows_plain h).2.2⟩

theorem row_spec (n) : list.row n ⦃ o => ∀ r, o = some r ↔ IsListed r ∧ r.number = n ⦄ := by
  obtain ⟨a, e, -, -, nd⟩ := spec_imp_exists rows_spec
  have is (r) : IsListed r ↔ r ∈ a.val := ⟨fun ⟨b, e', m⟩ => by rw [e, ok.injEq] at e'; exact e' ▸ m, fun m => ⟨a, e, m⟩⟩
  have one {x y} (hx : x ∈ a.val) (hy : y ∈ a.val) (h : x.number = y.number) : x = y :=
    List.inj_on_of_nodup_map nd hx hy (congrArg (·.val) h)
  unfold list.row list.row_loop
  simp only [e, lift, bind_tc_ok, is]
  refine index_loop _ (fun k (o : Option params.Row) => ∀ r, o = some r ↔ r ∈ a.val.take k ∧ r.number = n) _ _ _ _ (Nat.zero_le _)
    (by simp) ?_ ?_
  · intro i it it' o hi en ho
    have hi : i.val < a.val.length := by simpa using hi
    simp only [list.row_loop.body, en, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have mem : x ∈ a.val := ex ▸ List.getElem_mem hi
    have tk (r) : r ∈ a.val.take (i.val + 1) ↔ r ∈ a.val.take i.val ∨ r = x := by
      rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, ex]
    split
    · rename_i c
      step as ⟨y, ey⟩
      refine ⟨_, rfl, fun r => ?_⟩
      rw [tk, ey, ← ex, Option.some.injEq]
      exact ⟨fun z => z ▸ ⟨.inr rfl, c⟩, fun ⟨z, w⟩ => z.elim (fun z => one mem (List.mem_of_mem_take z) (c.trans w.symm)) Eq.symm⟩
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, fun r => ?_⟩
      rw [tk, ho]
      exact ⟨fun ⟨z, w⟩ => ⟨.inl z, w⟩, fun ⟨z, w⟩ => ⟨z.resolve_right fun e => c (e ▸ w), w⟩⟩
  · intro it it' o en ho
    simp only [list.row_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun r => by rw [ho, List.take_of_length_le (by simp)]⟩

/-- The least multiple of d that m divides. -/
theorem next_spec (d m : I64) (D M : ℕ) (hd : d.val = D) (hm : m.val = M) (h0 : 0 < D) (h1 : 0 < M) (h : Nat.lcm D M ≤ 2520) :
    list.scale_loop0_loop0 d m d ⦃ r => r.val = Nat.lcm D M ⦄ := by
  obtain ⟨u, eu⟩ := Nat.dvd_lcm_left D M
  unfold list.scale_loop0_loop0
  refine loop.spec_decr_nat (fun x : I64 => Nat.lcm D M - x.val.toNat)
    (fun x : I64 => ∃ c : ℕ, 1 ≤ c ∧ c ≤ u ∧ x.val = (D : ℤ) * c) _ _ _ ?_
    ⟨1, le_rfl, Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.lcm_pos h0 h1).ne' eu), by simp [hd]⟩
  rintro x ⟨c, c1, c2, ex⟩
  have le : D * c ≤ Nat.lcm D M := eu ▸ Nat.mul_le_mul_left _ c2
  simp only [list.scale_loop0_loop0.body]
  step as ⟨r, er⟩
  have dv : r.val = 0 ↔ M ∣ D * c := by
    rw [er, ex, hm, ← Int.dvd_iff_tmod_eq_zero]; exact_mod_cast Iff.rfl
  split
  · rename_i z
    have z : ¬ M ∣ D * c := fun w => by simp [IScalar.eq_equiv, dv.2 w] at z
    have lt : c < u := lt_of_le_of_ne c2 (by rintro rfl; exact z (eu ▸ Nat.dvd_lcm_right D M))
    have : D * (c + 1) ≤ Nat.lcm D M := eu ▸ Nat.mul_le_mul_left _ lt
    rw [Nat.mul_succ] at this
    step as ⟨y, ey⟩
    exact ⟨⟨c + 1, by omega, lt, by rw [ey, ex, hd]; push_cast; ring⟩, by omega⟩
  · rename_i z
    have z : M ∣ D * c := dv.1 (by simpa [IScalar.eq_equiv] using z)
    have := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd (Nat.dvd_mul_right D c) z)
    rw [spec_ok]
    dsimp only
    omega
theorem scale_spec (r : params.Row) (h1 : r.t.val ≤ r.n.val) (h2 : r.n.val - r.t.val ≤ 8) :
    list.scale r ⦃ d => d.val = (Finset.Icc 1 (r.n.val - r.t.val + 1)).lcm id ∧ d.val ≤ 2520 ⦄ := by
  have small : ∀ k ≤ 9, 0 < (Finset.Icc 1 k).lcm id ∧ (Finset.Icc 1 k).lcm id ≤ 2520 ∧
      (1 ≤ k → (Finset.Icc 1 k).lcm id = Nat.lcm ((Finset.Icc 1 (k - 1)).lcm id) k) := by decide
  unfold list.scale list.scale_loop0
  step as ⟨i, ei⟩
  step as ⟨e, ee⟩
  refine index_loop _ (fun k (d : I64) => 2 ≤ k ∧ d.val = ((Finset.Icc 1 (k - 1)).lcm id : ℕ)) _ _ _ _ (by show 2 ≤ _; omega)
    ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro j it it' d hj en ⟨j2, hd⟩
    simp only [list.scale_loop0.body, en, lift, bind_tc_ok]
    have s := small j.val (by omega)
    step with next_spec d (UScalar.hcast .I64 j) _ j.val hd (by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)) (small _ (by omega)).1 (by omega)
      (s.2.2 (by omega) ▸ s.2.1) as ⟨x, ex⟩
    exact ⟨_, rfl, by omega, by rw [ex, Nat.add_sub_cancel, s.2.2 (by omega)]⟩
  · rintro it it' d en ⟨-, hd⟩
    simp only [list.scale_loop0.body, en, bind_tc_ok]
    rw [show e.val - 1 = r.n.val - r.t.val + 1 by omega] at hd
    exact (spec_ok _).2 ⟨_, rfl, hd, by have := (small _ (show r.n.val - r.t.val + 1 ≤ 9 by omega)).2.1; omega⟩
theorem finds : Finds := ⟨row_spec, fun r h => scale_spec r (by
  have := (listed_good h).1.1.1; simp only [lineOf] at this; omega) (listed_good h).2⟩
theorem claim : Claim := ⟨tabled, rowsHold, finds⟩
end Wide

end Refine.Glaze
