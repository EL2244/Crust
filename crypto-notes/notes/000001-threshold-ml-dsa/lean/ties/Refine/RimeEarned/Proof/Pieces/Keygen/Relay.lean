import Refine.RimeEarned.Proof.Pieces.Keygen.Close
/-! # The relay -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

theorem relay_new_spec (C : Computes φ) (d : Slice U8) :
    keygen.Relay.new d ⦃ (Gives (runs φ).relay · (Board.start φ <$> describe φ (bytes d.val))) ⦄ := by
  unfold keygen.Relay.new
  rw [map_eq_pure_bind]
  refine spec_bind (read_description_spec C d) fun r hr => try_then hr (fun _ => residual_err _) fun _ _ _ h => ?_
  exact spec_bind (board_new_spec h) fun b hb => (spec_ok _).2 ⟨hb.1, by simp [Board.start, Board.round]⟩
theorem takes_spec (C : Computes φ) {x : keygen.Relay} (h : IsBoard φ x.run t) (j : U16) (b : Slice U8) :
    keygen.Relay.takes x j b ⦃ r => r = true ↔ t.Takes φ j.val (bytes b.val) ⦄ := by
  unfold keygen.Relay.takes Board.Takes
  rw [Description.parties, List.mem_range'_1]
  split
  swap
  · next c => exact (spec_ok _).2 ⟨fun x => (by cases x), fun x => absurd (show j ≥ 1#u16 by have := x.1.1; scalar_tac) c⟩
  next c =>
  refine spec_bind (parties_spec h.d) fun n hn => ?_
  split
  swap
  · next c => exact (spec_ok _).2 ⟨fun x => (by cases x), fun x => absurd (show j ≤ n by have := x.1.2; scalar_tac) c⟩
  next c' =>
  have hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.N := ⟨by scalar_tac, by scalar_tac⟩
  exact spec_mono (fits_spec C h j hj b) fun r hr => by rw [hr, and_iff_right (show 1 ≤ j.val ∧ j.val < 1 + t.d.ρ.N by omega)]
theorem takes_all_spec (C : Computes φ) {x : keygen.Relay} (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8))
    (hv : v.val.length = t.d.ρ.N) :
    keygen.Relay.takes_all x v ⦃ b => b = true ↔ ∀ j ∈ t.d.parties, t.Takes φ j (owned v.val)[j - 1]! ⦄ := by
  unfold keygen.Relay.takes_all keygen.Relay.takes_all_loop
  have := h.N
  have n : v.len.val = t.d.ρ.N := by simpa using hv
  refine spec_mono (all_loop _ (fun a => t.Takes φ (a + 1) (owned v.val)[a]!) _ _ true (by simp) ?_ ?_) fun b hb => ?_
  · intro a it it' fine _ ha en
    unfold nextOf at en
    simp only [keygen.Relay.takes_all_loop.body, en, bind_tc_ok, lift]
    cases fine
    · exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · refine spec_bind (party_spec a (by omega)) fun j hj => ?_
      step as ⟨m, hm⟩
      refine spec_bind (takes_spec C h j _) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hr, hj, deref_val, hm, owned_get _ (by omega)]
  · intro it it' fine en
    unfold nextOf at en
    simp [keygen.Relay.takes_all_loop.body, en]
  · rw [hb, Description.parties, n]
    simp only [true_and, List.mem_range'_1]
    refine ⟨fun c j hj => ?_, fun c a _ ha => c (a + 1) (by omega)⟩
    have := c (j - 1) (by simp) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
theorem joined_spec (C : Computes φ) {x : keygen.Relay} (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) :
    keygen.Relay.joined x v ⦃ (Gives Same · (t.join φ (owned v.val))) ⦄ := by
  unfold keygen.Relay.joined Board.join
  have := h.N
  have en := h.d.row.n
  dsimp only
  split
  · next c =>
    rw [need_neg (by rw [owned_length]; intro e; simp [UScalar.eq_equiv, e, en] at c)]
    exact (spec_ok _).2 rfl
  next c =>
  have lv : v.val.length = t.d.ρ.N := by simpa [UScalar.eq_equiv, en] using c
  rw [need_pos (by rw [owned_length, lv]), ok_bind]
  refine spec_bind (takes_all_spec C h v lv) fun b hb => ?_
  split_ifs with c
  swap
  · rw [need_neg (mt hb.2 c)]; exact (spec_ok _).2 rfl
  have fl : (owned v.val).flatten.length ≤ 2 ^ 25 * (owned v.val).length := by
    rw [List.length_flatten, Nat.mul_comm]
    refine (List.sum_le_card_nsmul _ (2 ^ 25) fun n hn => ?_).trans (by simp)
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hn
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb'
    rw [owned_length, lv] at ha
    have := (hb.1 c (a + 1) (by rw [Description.parties, List.mem_range'_1]; omega)).2.1
    have := h.bodyLen_le (a + 1)
    rw [Nat.add_sub_cancel, getElem!_pos (owned v.val) a (by rw [owned_length]; omega)] at *
    omega
  rw [owned_length, lv] at fl
  rw [need_pos (hb.1 c)]
  exact spec_bind (concat_spec v (by omega)) fun all ha => (spec_ok _).2 ha
theorem relay_round_spec (C : Computes φ) (x t) (v : Slice (alloc.vec.Vec U8)) (h : (runs φ).relay x t) : keygen.Relay.round x v ⦃ r x' =>
    Gives (fun out z => Same out z.1 ∧ (runs φ).relay x' z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → (runs φ).relay x' t ⦄ := by
  unfold keygen.Relay.round Board.relay
  have e := h.1.round.1
  split
  · next c =>
    rw [need_neg (by have : 7 < x.run.round.val := c; omega)]
    exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  next c =>
  have c : t.round ≤ 7 := by have : ¬ 7 < x.run.round.val := c; omega
  rw [need_pos c, ok_bind]
  refine spec_bind (joined_spec C h.1 v) fun r hr => ?_
  rcases cases_of hr with ⟨all, z, rfl, ez, ha⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 ⟨rfl, fun _ _ => h⟩))
  refine then_ok (spec_bind (entries_spec h.1 _) fun r hr => ?_)
  rw [ok_bind, deref_bytes ha] at *
  rcases cases_of hr with ⟨es, e, rfl, ez, he⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 ⟨rfl, fun _ _ => h⟩))
  refine then_ok (spec_bind (close_spec C h.1 (by omega) _ _ (by rw [deref_val]; exact he)) ?_)
  rintro ⟨r, b⟩ ⟨g, g'⟩
  rw [ok_bind, deref_bytes ha] at *
  rcases cases_of g with ⟨_, t', rfl, ez, h'⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap; · exact then_err (then_leave ((spec_ok _).2 ⟨rfl, fun _ _ => by rw [g' _ rfl]; exact h⟩))
  exact then_ok ((spec_ok _).2 ⟨⟨ha, h'.1, by have := h'.2.2.2; show t'.round ≤ 8; omega⟩, fun _ c => by cases c⟩)
theorem relay_finish_spec (C : Computes φ) (x t) (v : Slice (alloc.vec.Vec U8)) (h : (runs φ).relay x t) :
    keygen.Relay.finish x v ⦃ (Gives (fun p z =>
      (bytes p.record.val, bytes p.first.val, bytes p.signatures.val) = z) · (t.finish φ (owned v.val))) ⦄ := by
  unfold keygen.Relay.finish Board.finish
  have e := h.1.round.1
  split
  · next c =>
    rw [need_neg fun c' => by simp [UScalar.eq_equiv, e, c'] at c]
    exact (spec_ok _).2 rfl
  · next c =>
    have c : t.round = 8 := by simpa [UScalar.eq_equiv, e] using c
    rw [need_pos c, ok_bind]
    refine spec_bind (joined_spec C h.1 v) fun r g => try_then g (fun _ => residual_err _) fun out z _ a => ?_
    refine spec_bind (vec_bytes (deref_bytes (h.1.record (by omega)).1)) fun w hw => (spec_ok _).2 ?_
    show (_, _, _) = (_, _, _)
    rw [hw, (h.1.first (by omega)).1, a]
end Refine.RimeEarned.Pieces.Keygen
