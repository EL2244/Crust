import Refine.Pingo.Proof.Names.Lengths
import Refine.PingoHelped.Proof.Low.Rows
import Refine.PingoHelped.Statement.Parts
/-! # The lengths of a masked kappa and of a proof -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem Nm.row_small {d r} (h : OnRow d r) : 50 ≤ r.extra ∧ r.extra ≤ 56 ∧ 0 < r.T ∧ r.T ≤ 17 :=
  (by decide : ∀ r ∈ PingoHelped.rows, 50 ≤ r.extra ∧ r.extra ≤ 56 ∧ 0 < r.T ∧ r.T ≤ 17) r h.2
theorem Nm.turns_pos {Γ : Family} {d} (h : OnRow d Γ.row) : 0 < Γ.turns ∧ Γ.turns ≤ 17 := by
  have := Nm.row_small h
  unfold Family.turns; split <;> omega

variable {Γ : Family} {d : params.Derived} (hw : Words64) (h : OnRow d Γ.row)
include hw h
theorem kappa_len_spec : names.kappa_len d ⦃ r => r.val = (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 ⦄ := by
  have := Nm.row_small h
  have e : widths names.KAPPA_SIZES.to_slice.val d.extra = List.replicate 128 (Relation.kappaSize + Γ.row.extra) := by
    rw [to_slice_val, names.KAPPA_SIZES, Array.repeat_val, widths, nats, List.map_replicate, List.map_replicate, tabled.2.2.1, h.1.extra]
    rfl
  unfold names.kappa_len
  simp only [lift, bind_tc_ok]
  refine spec_mono (packsMasked hw _ d.extra (by simp) ?_).1 fun r hr => ?_
  · intro n hn
    rw [e, List.mem_replicate] at hn
    rw [hn.2, Relation.kappaSize]; omega
  · rw [hr, e, List.sum_replicate, smul_eq_mul]
omit hw in
/-- The widths of the entries of a proof. -/
theorem Nm.entry_widths (s : Std.Array U8 311#usize) (hs : ∀ e : Relation.Entry, (s.val[e.index]!).val = e.size) :
    (∀ n ∈ widths s.val d.extra, 1 ≤ n ∧ n ≤ 120) ∧ (widths s.val d.extra).sum = ∑ e : Relation.Entry, (e.size + Γ.row.extra) := by
  have := Nm.row_small h
  have o := Relation.order_holds.1
  have ls : s.val.length = 311 := s.property
  have w : widths s.val d.extra = (List.range 311).map fun i => (s.val[i]!).val + Γ.row.extra :=
    List.ext_getElem (by rw [widths, List.length_map, nats_length, List.length_map, List.length_range, ls]) fun i h1 _ => by
      simp only [widths, nats, List.getElem_map, List.getElem_range, h.1.extra]; rw [Nm.bang_eq]
  rw [w]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
    obtain ⟨e, -, rfl⟩ := o.surjOn (List.mem_range.1 hi)
    have := Nm.entry_size e
    rw [hs]; omega
  · rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    symm
    exact Finset.sum_nbij Relation.Entry.index (fun e _ => Finset.mem_range.2 (o.mapsTo trivial)) (fun a _ b _ => o.injOn trivial trivial)
      (fun i hi => by obtain ⟨e, -, he⟩ := o.surjOn (Finset.mem_range.1 hi); exact ⟨e, by simp, he⟩) fun e _ => by rw [hs]
theorem proof_len_spec (ℓ : engine.Layout) (ha : ℓ.attempts.val < 2 ^ 16) : names.proof_len d ℓ ⦃ r => r.val =
    32 + 64 * Nat.clog 2 ℓ.attempts.val + ((∑ e : Relation.Entry, (e.size + Γ.row.extra)) + 7) / 8 + 32 * 19 ⦄ := by
  have m := hw.max
  have top : Nat.clog 2 ℓ.attempts.val ≤ 16 := (Nat.clog_le_iff_le_pow (by norm_num)).2 ha.le
  unfold names.proof_len
  step with depth_spec hw ℓ.attempts (by omega) as ⟨i, hi⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with tabled.1 as ⟨s, hs⟩
  obtain ⟨w1, w2⟩ := Nm.entry_widths h s hs
  simp only [lift, bind_tc_ok]
  step with (packsMasked hw s.to_slice d.extra (by simp) (by rw [to_slice_val]; exact w1)).1 as ⟨c, hc⟩
  rw [to_slice_val] at hc
  have : (widths s.val d.extra).sum ≤ 311 * 120 := by
    have := List.sum_le_card_nsmul _ 120 fun n hn => (w1 n hn).2
    rwa [show (widths s.val d.extra).length = 311 by rw [widths, List.length_map, nats_length]; exact s.property, smul_eq_mul] at this
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  step as ⟨e, he⟩
  step as ⟨g, hg⟩
  step as ⟨r, hr⟩
  rw [hr, he, hg, hb, ha, hi, hc, w2, f]
omit hw h in
theorem lengths : Lengths := fun _ _ ℓ hw h ha => ⟨kappa_len_spec hw h, proof_len_spec hw h ℓ ha⟩

end Refine.PingoHelped
