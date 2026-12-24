import Refine.Pingo.Proof.Names.Tree
import Refine.Pingo.Proof.Wire
import Refine.Pingo.Proof.Rows
import Pingo.Relation.Proof.Entries
/-! # The lengths of Roots and of a proof -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem Nm.row_small {d r} (h : OnRow d r) : 50 ≤ r.extra ∧ r.extra ≤ 56 ∧ 0 < r.T ∧ r.T ≤ 17 :=
  (by decide : ∀ r ∈ Coin.rows.take 10, 50 ≤ r.extra ∧ r.extra ≤ 56 ∧ 0 < r.T ∧ r.T ≤ 17) r h.2
theorem Nm.entry_size (e : Relation.Entry) : e.size ≤ 63 := by
  rcases e with (_ | _) | e
  · exact (by decide : 9 ≤ 63)
  · exact (by decide : 31 ≤ 63)
  · cases e <;> simp only [Relation.Entry.size, Sum.elim_inr, Relation.Later.size] <;> first | omega | (split <;> omega)
theorem Nm.turns_pos {Γ : Family} {d} (h : OnRow d Γ.row) : 0 < Γ.turns ∧ Γ.turns ≤ 17 := by
  have := Nm.row_small h
  unfold Family.turns; split <;> omega
theorem Nm.active_mod (Γ : Family) (b : ℕ) (p : Place Γ) : Γ.Active (b % Γ.turns) p ↔ Γ.Active b p := by
  simp only [Family.Active, Family.seat, Nat.mod_mod]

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
theorem turns_len_spec (ℓ : engine.Layout) : names.turns d.row ℓ ⦃ r => r.val = min ℓ.blocks.val Γ.turns ⦄ := by
  have t := (seats Γ ⟨0, (Nm.row_small h).2.2.1⟩ d h).1
  unfold names.turns
  step with t as ⟨i, hi⟩
  split
  · rename_i c
    have : ℓ.blocks.val < i.val := c
    simp only [spec_ok]; omega
  · rename_i c
    have : ¬ ℓ.blocks.val < i.val := c
    exact spec_mono t fun r hr => by omega
theorem roots_len_spec (ℓ : engine.Layout) (hb : ℓ.blocks.val < 2 ^ 16) (p : Place Γ) (x : Usize) (hx : x.val = p) :
    names.roots_len d ℓ x ⦃ r => r.val = (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 *
      ((List.range (min ℓ.blocks.val Γ.turns)).filter (Γ.Active · p)).length + 64 * ((List.range ℓ.blocks.val).filter (Γ.Active · p)).length ⦄ := by
  have m := hw.max
  obtain ⟨t, st, -⟩ := seats Γ p d h
  obtain ⟨tp, tq⟩ := Nm.turns_pos h
  have kl := kappa_len_spec hw h
  have kb : (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 ≤ 1120 := by have := Nm.row_small h; rw [Relation.kappaSize]; omega
  generalize (128 * (Relation.kappaSize + Γ.row.extra) + 7) / 8 = κ at *
  have cnt : ∀ k, ((List.range (k + 1)).filter (Γ.Active · p)).length =
      ((List.range k).filter (Γ.Active · p)).length + if Γ.Active k p then 1 else 0 := fun k => by
    rw [List.range_succ, List.filter_append, List.length_append]; by_cases c : Γ.Active k p <;> simp [c]
  have le : ∀ k, ((List.range k).filter (Γ.Active · p)).length ≤ k := fun k => (List.length_filter_le _ _).trans (by simp)
  unfold names.roots_len
  step with turns_len_spec h ℓ as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun o => o.val = κ * ((List.range n.val).filter (Γ.Active · p)).length) ?_ fun o ho => ?_
  · unfold names.roots_len_loop0
    refine index_loop _ (fun k o => o.val = κ * ((List.range k).filter (Γ.Active · p)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' o hi e ho
      simp only [names.roots_len_loop0.body, e, bind_tc_ok]
      step with (st i (by omega)).2 p x hx as ⟨s, s1, _⟩
      have : o.val ≤ 1120 * 17 := ho ▸ Nat.mul_le_mul kb ((le _).trans (by omega))
      refine spec_bind (Pₘ := fun y => y.val = if Γ.Active i.val p then κ else 0) ?_ fun y hy => ?_
      · by_cases c : Γ.Active i.val p
        · rw [if_pos c]; cases s
          exacts [absurd (s1.2 c) (by simp), kl]
        · rw [if_neg c]; cases s
          exacts [(spec_ok _).2 rfl, absurd (s1.1 rfl) c]
      · have : y.val ≤ 1120 := by rw [hy]; split <;> omega
        step as ⟨z, hz⟩
        refine ⟨z, rfl, ?_⟩
        rw [hz, ho, hy, cnt, Nat.mul_add]; split <;> simp
    · intro it it' o e ho
      simpa [names.roots_len_loop0.body, e] using ho
  · have bo : o.val ≤ 1120 * 17 := ho ▸ Nat.mul_le_mul kb ((le _).trans (by omega))
    rw [← hn, ← ho]
    unfold names.roots_len_loop1
    refine index_loop _ (fun k y => y.val = o.val + 64 * ((List.range k).filter (Γ.Active · p)).length) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' y hi e hy
      simp only [names.roots_len_loop1.body, e, bind_tc_ok]
      step with t as ⟨a, ha⟩
      step as ⟨b, hb'⟩
      step with (st b (by rw [hb', ha]; exact Nat.mod_lt _ tp)).2 p x hx as ⟨s, s1, _⟩
      rw [hb', ha, Nm.active_mod] at s1
      have := le i.val
      refine spec_bind (Pₘ := fun z => z.val = if Γ.Active i.val p then 64 else 0) ?_ fun z hz => ?_
      · by_cases c : Γ.Active i.val p
        · rw [if_pos c]; cases s
          exacts [absurd (s1.2 c) (by simp), (spec_ok _).2 rfl]
        · rw [if_neg c]; cases s
          exacts [(spec_ok _).2 rfl, absurd (s1.1 rfl) c]
      · have : z.val ≤ 64 := by rw [hz]; split <;> omega
        step as ⟨w, hw'⟩
        refine ⟨w, rfl, ?_⟩
        rw [hw', hy, hz, cnt]; split <;> omega
    · intro it it' y e hy
      simpa [names.roots_len_loop1.body, e] using hy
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

end Refine.Pingo
