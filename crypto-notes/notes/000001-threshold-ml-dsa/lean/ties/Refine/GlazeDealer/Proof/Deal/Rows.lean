import Refine.GlazeDealer.Statement.Deal
import Refine.Glaze.Proof.Wide
import Refine.Glaze.Proof.Pins
import Refine.Glaze.Proof.Nonce
/-! # The widths of the rows, and the sampler of pieces -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


/-- The three classes of keys. -/
def Classed (f : params.Format) (w : List ℤ) : Prop :=
  match f with | .MlDsa65 => w = [7200, 1475] | .MlDsa87 => w = [1000, 663] ∨ w = [1000, 1000]
instance (f w) : Decidable (Classed f w) := by unfold Classed; cases f <;> infer_instance
theorem classed {r : params.Row} (h : IsRow r ∨ IsListed r) : Classed r.format (ints r.widths.val) := by
  rcases h with h | ⟨a, e, m⟩
  · have one {N} {x : Result (Std.Array params.Row N)} {a L} (t : x ⦃ a => a.val.map printed = L ⦄) (e : x = .ok a) (m : r ∈ a.val)
        (hL : ∀ c ∈ L, Classed c.1 c.2.1) : Classed r.format (ints r.widths.val) := by
      rw [e, spec_ok] at t
      exact hL _ (t ▸ List.mem_map_of_mem m)
    rcases h with ⟨a, e, m⟩ | ⟨a, e, m⟩ | ⟨a, e, m⟩
    · exact one tabled.1 e m (by decide +kernel)
    · exact one tabled.2.1 e m (by decide +kernel)
    · exact one tabled.2.2 e m (by decide +kernel)
  · have t := Wide.tabled
    rw [Wide.Tabled, e, spec_ok] at t
    have : ∀ c ∈ a.val.map Wide.shown, Classed c.1.1 c.1.2 := by rw [t]; decide +kernel
    exact this _ (List.mem_map_of_mem m)
theorem sized_of {r : params.Row} (h : IsRow r ∨ IsListed r) : ∃ d, params.derive r = ok d ∧ Derives r d ∧ Sized r d :=
  h.elim (fun h => spec_imp_exists (rowsHold.1 r h)) fun h => spec_imp_exists (Wide.rowsHold.1 r h)

open Rime.Lemmas.Sampler (bound) in
theorem pieces_fit {r : params.Row} (h : IsRow r ∨ IsListed r) : let v := variances r
    Gauss.Fits v.1 v.2 (par (setOf r.format)).l (par (setOf r.format)).k ∧ bound v.1.1 v.1.2 ≤ 2 ^ 12 ∧ bound v.2.1 v.2.2 ≤ 2 ^ 12 ∧
    v.1.1 < 2 ^ 30 ∧ v.1.2 < 2 ^ 30 ∧ v.2.1 < 2 ^ 30 ∧ v.2.2 < 2 ^ 30 := by
  have c := classed h
  unfold variances
  revert c
  cases r.format
  · intro c; rw [show ints r.widths.val = _ from c]; decide +kernel
  · rintro (c | c) <;> rw [c] <;> decide +kernel
theorem variances_spec {r : params.Row} (h : IsRow r ∨ IsListed r) : dealer.piece_variances r ⦃ a => ∃ x y, a.val = [x, y] ∧
    (x.1.val, x.2.val, y.1.val, y.2.val) = (((variances r).1.1 : ℤ), ((variances r).1.2 : ℤ), ((variances r).2.1 : ℤ), ((variances r).2.2 : ℤ)) ⦄ := by
  have c := classed h
  obtain ⟨x, y, ea⟩ := List.length_eq_two.1 (show r.widths.val.length = 2 by simp)
  have eb : params.WIDTHS_65.val = [7200#i64, 1475#i64] := by simp [params.WIDTHS_65]
  have ew : core.array.equality.PartialEqArray.eq core.cmp.PartialEqI64 r.widths params.WIDTHS_65 =
      ok (decide (ints r.widths.val = [7200, 1475])) := by
    simp only [core.array.equality.PartialEqArray.eq, ea, eb, ints]
    by_cases a : x.val = 7200 <;> by_cases b : y.val = 1475 <;> simp [a, b, IScalar.eq_equiv, List.allM, List.zip] <;>
      first | rfl | exact bind_tc_ok _ _
  unfold dealer.piece_variances variances
  rw [ew, bind_tc_ok]
  by_cases e : ints r.widths.val = [7200, 1475]
  · simp only [e, decide_true, if_true, spec_ok]
    exact ⟨(5184#i64, 100#i64), (2175625#i64, 1000000#i64), by simp [dealer.PIECE_VARIANCES], by simp⟩
  have v : x.val = 1000 ∧ (y.val = 663 ∨ y.val = 1000) := by
    revert c e
    rw [ea]
    cases r.format <;> simp [Classed, ints] <;> omega
  have r0 : r.widths.index_usize 0#usize = ok x := by simp [Array.index_usize, ea]
  have r1 : r.widths.index_usize 1#usize = ok y := by simp [Array.index_usize, ea]
  simp only [e, decide_false, Bool.false_eq_true, if_false, r0, r1, bind_tc_ok]
  have m1 : x * x ⦃ a => a.val = x.val * x.val ⦄ := by step as ⟨a, e⟩ <;> rcases v with ⟨v1, -⟩ <;> simp [*]
  have m2 : y * y ⦃ a => a.val = y.val * y.val ⦄ := by step as ⟨a, e⟩ <;> rcases v with ⟨-, v2 | v2⟩ <;> simp [*] <;> scalar_tac
  refine spec_bind m1 fun a e1 => spec_bind m2 fun b e2 => (spec_ok _).2 ⟨(a, 1000000#i64), (b, 1000000#i64), rfl, ?_⟩
  rcases v with ⟨v1, v2 | v2⟩ <;> simp [ea, ints, e1, e2, v1, v2]
theorem samplers_spec {r : params.Row} (h : IsRow r ∨ IsListed r) (a : Std.Array (I64 × I64) 2#usize) (x y) (e : a.val = [x, y])
    (ev : (x.1.val, x.2.val, y.1.val, y.2.val) = (((variances r).1.1 : ℤ), ((variances r).1.2 : ℤ), ((variances r).2.1 : ℤ), ((variances r).2.2 : ℤ)))
    (L K : Usize) (eL : L.val = (par (setOf r.format)).l) (eK : K.val = (par (setOf r.format)).k) :
    nonce.Samplers.with_variances a L K ⦃ s => Nonce.Ready s (par (setOf r.format)).l (par (setOf r.format)).k
      ⟨[], 1, 0, 0, (variances r).1, (variances r).2, (variances r).2⟩ ⦄ := by
  obtain ⟨fits, -, -, b⟩ := pieces_fit h
  simp only [Prod.mk.injEq] at ev
  have cast (v : I64) (n : ℕ) (hv : v.val = n) (hn : n < 2 ^ 30) : (IScalar.hcast .U64 v).val = n := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega), hv]; simp
  have r0 : a.index_usize 0#usize = ok x := by simp [Array.index_usize, e]
  have r1 : a.index_usize 1#usize = ok y := by simp [Array.index_usize, e]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  have c1 := cast x1 _ ev.1 b.1; have c2 := cast x2 _ ev.2.1 b.2.1
  have c3 := cast y1 _ ev.2.2.1 b.2.2.1; have c4 := cast y2 _ ev.2.2.2 b.2.2.2
  unfold nonce.Samplers.with_variances
  simp only [r0, r1, lift, bind_tc_ok, uncurry_apply_pair]
  step with Gauss.new_spec (IScalar.hcast .U64 x1, IScalar.hcast .U64 x2) (IScalar.hcast .U64 y1, IScalar.hcast .U64 y2) L K
    (by rw [eL, eK]; dsimp only; rw [c1, c2, c3, c4]; exact fits) as ⟨sh, es⟩
  step with rounder_new_spec as ⟨u, eu⟩
  rw [eL, eK, c1, c2, c3, c4] at es
  exact ⟨es, eu, by rw [if_pos rfl], eL, eK⟩

end Refine.Glaze.Dealer
