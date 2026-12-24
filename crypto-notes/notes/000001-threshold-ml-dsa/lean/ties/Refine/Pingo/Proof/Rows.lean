import Refine.Pingo.Proof.Rows.Derive
import Pingo.Coin.Main
/-! # Rows, turns and the window -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Coin

/-- The ranges of a row of the crate. -/
structure Bounds (r : Row) : Prop where
  sizes : r.Sizes
  values : r.Values
  T : 5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25 ∧ 2 ≤ r.f ∧ 3 ≤ r.active
  Bt : 2 ^ 17 < r.Bt ∧ r.Bt < 2 ^ 19
  half : r.half < 2 ^ 64 ∧ r.theta < 2 ^ 64
  extra : 50 ≤ r.extra ∧ r.extra ≤ 56
theorem OnRow.bounds {d r} (h : OnRow d r) : Bounds r := by
  have m := List.mem_of_mem_take h.2
  have : ∀ r ∈ rows.take 10, (5 ≤ r.T ∧ r.T ≤ 17 ∧ r.N ≤ 25 ∧ 2 ≤ r.f ∧ 3 ≤ r.active) ∧ (2 ^ 17 < r.Bt ∧ r.Bt < 2 ^ 19) ∧
    (r.half < 2 ^ 64 ∧ r.theta < 2 ^ 64) ∧ 50 ≤ r.extra ∧ r.extra ≤ 56 := by decide +kernel
  obtain ⟨a, b, c, e⟩ := this r h.2
  exact ⟨Coin.rowSizes.2 r m, Coin.rowValues r m, a, b, c, e⟩

variable {Γ : Family} {d : params.Derived}
theorem turns_le (h : OnRow d Γ.row) : 0 < Γ.turns ∧ Γ.turns ≤ Γ.row.T := by
  have := h.bounds.T; unfold Family.turns; split <;> omega
theorem turns_spec (h : OnRow d Γ.row) : params.Row.turns d.row ⦃ n => n.val = Γ.turns ⦄ := by
  have h1 := h.1.T; have h2 := h.1.active
  unfold params.Row.turns Family.turns
  simp only [UScalar.eq_equiv, h1, h2]
  split <;> simp [h1]
theorem seat_val (j : Place Γ) {n : ℕ} (hn : n < Γ.turns) (a : Slot Γ) : (Γ.seat j n a).val = (n + a) % Γ.row.T := by
  simp [Family.seat, Nat.mod_eq_of_lt hn]

theorem actives_spec (h : OnRow d Γ.row) (j : Place Γ) (n : Usize) (hn : n.val < Γ.turns) :
    params.Row.actives d.row n ⦃ v => nats v.val = List.ofFn fun a => (Γ.seat j n.val a).val ⦄ := by
  have h1 := h.1.T; have h2 := h.1.active; have := h.bounds.T; have := h.bounds.sizes.active; have := turns_le h
  have big := @usize_big
  unfold params.Row.actives params.Row.actives_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec Usize) => nats o.val = (List.range k).map fun a => (n.val + a) % Γ.row.T) _ _ _ _
    (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' o hi e ho
    have lo : o.val.length = i.val := by simpa using congrArg List.length ho
    simp only [params.Row.actives_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨c, rfl, ?_⟩
    rw [hc, nats_append, ho, List.range_succ, List.map_append]
    simp [nats, hb, ha, h1]
  · intro it it' o e ho
    simp only [params.Row.actives_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨o, rfl, ho.trans ?_⟩
    rw [h2]
    exact List.ext_getElem (by simp) fun i _ _ => by simp [seat_val j hn]

theorem slot_spec (h : OnRow d Γ.row) (j : Place Γ) (n : Usize) (hn : n.val < Γ.turns) (p : Place Γ) (x : Usize) (hx : x.val = p) :
    names.slot d.row n x ⦃ s => (s.isSome ↔ Γ.Active n.val p) ∧ ∀ a ∈ s, ∃ h, Γ.seat j n.val ⟨a.val, h⟩ = p ⦄ := by
  have h1 := h.1.T; have h2 := h.1.active; have := h.bounds.T; have := h.bounds.sizes.active; have := turns_le h
  have big := @usize_big
  have hp := p.isLt
  have back (s : ℕ) (hs : s = (p.val + Γ.row.T - n.val) % Γ.row.T) : (n.val + s) % Γ.row.T = p.val := by
    rw [hs, Nat.add_mod_mod, show n.val + (p.val + Γ.row.T - n.val) = p.val + Γ.row.T by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  unfold names.slot
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs⟩
  rw [hb, ha, hx, h1] at hs
  split
  · have hl : s.val < Γ.row.active := by scalar_tac
    have e (q : Place Γ) : Γ.seat q n.val ⟨s.val, hl⟩ = p := Fin.ext (by rw [seat_val q hn]; exact back _ hs)
    simp only [spec_ok, Option.isSome_some, true_iff, Option.mem_def, Option.some.injEq]
    exact ⟨⟨_, e p⟩, fun a e' => e' ▸ ⟨hl, e j⟩⟩
  · have hl : ¬ s.val < Γ.row.active := by scalar_tac
    simp only [spec_ok, Option.isSome_none, Bool.false_eq_true, false_iff, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true]
    rintro ⟨a, e⟩
    have e := congrArg Fin.val e
    rw [seat_val p hn] at e
    have la := a.isLt
    refine hl (hs ▸ ?_)
    rw [← e]
    by_cases c : n.val + a.val < Γ.row.T
    · rw [Nat.mod_eq_of_lt c, show n.val + a.val + Γ.row.T - n.val = a.val + Γ.row.T by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; exact la
    · rw [Nat.mod_eq_sub_mod (a := n.val + a.val) (by omega), Nat.mod_eq_of_lt (a := n.val + a.val - Γ.row.T) (by omega),
        show n.val + a.val - Γ.row.T + Γ.row.T - n.val = a.val by omega, Nat.mod_eq_of_lt (by omega)]; exact la

theorem in_window_spec {r : Row} (h : IsRow d r) (v : U32) :
    params.Derived.in_window d v ⦃ b => (b = true ↔ r.InWindow (v.val : Coin.Score)) ⦄ := by
  have := SCORE_BITS_val
  have h1 := h.v0; have h2 := h.v1
  unfold params.Derived.in_window Row.InWindow
  step as ⟨i, ei⟩
  have vi : i.val = 2 ^ 13 := by rw [ei, this]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨w, ew⟩
  rw [ZMod.val_natCast, ← vi, ← ew, ← h1, ← h2]
  simp only [lift, bind_tc_ok]
  split <;> simp only [spec_ok] <;> scalar_tac

theorem passes_spec {r : Row} (h : IsRow d r) (c : U16) (s : Slice U16) (hs : s.length < 2 ^ 15) : names.passes d c s ⦃ b =>
    (b = true ↔ r.InWindow (Coin.total (c.val : Coin.Score) Finset.univ fun a : Fin s.length => (s.val[a.val]!).val)) ⦄ := by
  unfold names.passes
  simp only [lift, bind_tc_ok]
  have l : names.passes_loop ⟨0#usize, s.len⟩ s (UScalar.cast .U32 c) ⦃ v =>
      v.val = c.val + ∑ a ∈ Finset.range s.length, (s.val[a]!).val ⦄ := by
    unfold names.passes_loop
    refine spec_mono (index_loop _ (fun k (v : U32) => v.val = c.val + ∑ a ∈ Finset.range k, (s.val[a]!).val ∧ v.val ≤ (k + 1) * 65535)
      (fun v => v.val = c.val + ∑ a ∈ Finset.range s.length, (s.val[a]!).val) _ _ _ (by simp) ⟨by simp, by scalar_tac⟩ ?_ ?_) fun _ e => e
    · intro i it it' v hi e ⟨h1, h2⟩
      have hi : i.val < s.val.length := by simpa using hi
      simp only [names.passes_loop.body, e, lift, bind_tc_ok]
      step as ⟨x, hx⟩
      have : (UScalar.cast .U32 x).val = x.val := by simp
      step as ⟨y, hy⟩
      refine ⟨y, rfl, ?_, by scalar_tac⟩
      rw [hy, this, h1, Finset.sum_range_succ, getElem!_pos s.val _ hi, hx, add_assoc]
    · intro it it' v e ⟨h1, _⟩
      simpa [names.passes_loop.body, e] using h1
  step with l as ⟨v, hv⟩
  refine spec_mono (in_window_spec h v) fun b hb => ?_
  rw [hb, hv, Coin.total, Finset.sum_range]
  push_cast; rfl

theorem seats : Seats := fun _ j _ h =>
  ⟨turns_spec h, fun n hn => ⟨actives_spec h j n hn, slot_spec h j n hn⟩, passes_spec h.1⟩

end Refine.Pingo
