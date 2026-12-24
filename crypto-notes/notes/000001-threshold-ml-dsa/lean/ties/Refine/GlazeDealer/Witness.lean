import Refine.GlazeDealer.Witness.Zero
import Refine.GlazeDealer.Proof.Signs
import Refine.GlazeDealer.Proof.Entries
import Refine.GlazeDealer.Proof.Keys.Ready
/-! # Witnesses and controls -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical

theorem zero_assembled {r d π p A u} {M : List dealer.Member} (h : IsRow r) (D : Derives r d) (S : Glaze.Sized r d) (suits : Suits r p u)
    (hπ : Proved π) (whole : Whole r p A u M) (len : M.length = r.signers.val)
    (zero : ∀ m ∈ M, m.rest.val.map ip = .replicate (polys r) 0) : (assembled r d π p A u M).isOk := by
  have sp := S.spare
  have dd := Witness.lcm9 (r.n.val - r.t.val + 1) (by omega)
  rw [assembled, if_pos ⟨len, suits, hπ, whole⟩]
  refine checked_passes _ _ fun m hm => ?_
  have sc := (whole.apart m hm).1
  have s : 1 ≤ (restOf m).scale.val ∧ (restOf m).scale.val ≤ 2520 :=
    ⟨by show 1 ≤ m.scale.val; rw [sc, scaleOf]; omega, by show m.scale.val ≤ _; rw [sc, scaleOf]; omega⟩
  have e : polys r = (Listed.rowOf d).l + (Listed.rowOf d).k := by simp only [polys, ← D.format.1]; rfl
  rw [Listed.designed, if_pos ⟨(whole.sized m hm).2.1, D.format.1.symm, s.1⟩, Listed.verdict, if_pos ⟨e ▸ (whole.sized m hm).2.1, s⟩,
    show (restOf m).x.val.map ip = _ from zero m hm, e]
  exact Listed.met r d (.inl h) D _ s.1
theorem met : Met := by
  intro hw r d ed L hL
  obtain ⟨π, hπ⟩ := Argument.premises.1 L hL
  by_cases hr : IsRow r ∨ IsListed r
  swap
  · let t : Slice Ints := .from (.replicate (Mldsa.par (setOf r.format)).k Witness.none256)
      (by have := hw.max; rw [List.length_replicate]; cases r.format <;> exact le_trans (by decide) Witness.big)
    have ht : ∀ x ∈ t.val, x = Witness.none256 := fun x hx => by
      rw [Slice.from_val] at hx; exact (List.mem_replicate.1 hx).2
    obtain ⟨p, -, -, key, -⟩ := spec_imp_exists ((publics hw r.format (.repeat _ 0#u8)).2 t t (by simp [t])
      fun x hx v hv => by
        rw [ht x hx, Witness.ip_none] at hv
        obtain rfl := (Vector.mem_replicate.1 hv).2
        decide)
    exact ⟨π, p, _, none, .new _, hπ, ⟨fun _ => key, by rw [key.pk]; cases r.format <;> decide⟩,
      fun h => (hr (.inr h)).elim, fun h => (hr (.inl h)).elim⟩
  obtain ⟨d', e', D, S⟩ := spec_imp_exists (hr.elim (rowsHold.1 r) (Wide.rowsHold.1 r))
  obtain rfl := ok_inj (ed.symm.trans e')
  obtain ⟨p, A, u, M, given, suits, whole, len, zero, -⟩ := parts_met hw S
  have sp := S.spare
  have dd := Witness.lcm9 (r.n.val - r.t.val + 1) (by omega)
  have lens (m) (hm : m ∈ M.val) : (restOf m).x.length = polys r ∧ 1 ≤ (restOf m).scale.val ∧ (restOf m).scale.val ≤ 2520 := by
    have := (whole.apart m hm).1
    exact ⟨(whole.sized m hm).2.1, by show 1 ≤ m.scale.val; rw [this, scaleOf]; omega, by show m.scale.val ≤ _; rw [this, scaleOf]; omega⟩
  refine ⟨π, p, A, u, M, hπ, given, fun h => ⟨?_, installed_met hw h suits.1.1 (given.1 suits.1.1) suits.1.2⟩, fun h => ?_⟩
  · obtain ⟨l, ⟨c, hc⟩, named, free⟩ := Play.list_for r h
    refine ⟨l, c, hc, ?_⟩
    rw [entries, if_pos ⟨⟨named, len, .inl free⟩, suits, whole⟩]
    refine checked_passes _ _ fun m hm => ?_
    have e : polys r = (Listed.rowOf d).l + (Listed.rowOf d).k := by simp only [polys, ← D.format.1]; rfl
    rw [Listed.verdict, if_pos (e ▸ lens m hm), show (restOf m).x.val.map ip = _ from (zero m hm).2, e]
    exact Listed.met r d (.inr h) D _ (lens m hm).2.1
  · exact zero_assembled h D S suits ⟨L, hL, hπ⟩ whole len fun m hm => (zero m hm).2
theorem readyMet : ReadyMet := by
  intro hw r h
  obtain ⟨π, hπ⟩ := Argument.premises.1 Argument.level192 (by simp [Argument.levels])
  obtain ⟨d, ed, D, S⟩ := spec_imp_exists (rowsHold.1 r h)
  obtain ⟨p, A, u, M, given, suits, whole, len, zero, sym⟩ := parts_met hw S
  let X := Witness.zeros
  have ok := zero_assembled h D S suits ⟨_, by simp [Argument.levels], hπ⟩ whole len fun m hm => (zero m hm).2
  obtain ⟨y, ey, told⟩ := spec_imp_exists ((assembles r π p u M).2 d A hw h ed given)
  cases e : assembled r d π p A (u.map (·.val)) M.val with
  | error _ => rw [e] at ok; cases ok
  | ok κ =>
  rw [e] at told
  cases y with
  | Err _ => exact told.elim
  | Ok y =>
  obtain ⟨tk, t, s, L, eg, made, ready⟩ := assembled_ready hw h ed e told
  refine ⟨X, group r π p u d t s none, A, L, y.2.val, rfl, rfl, made, ready, fun k hk k' hk' => ?_, fun n => ?_,
    M, y.2, by rw [← eg]; exact ey, rfl⟩
  · obtain ⟨m, hm, a1, -, -, a2⟩ := left tk hk
    obtain ⟨m', hm', b1, -, -, b2⟩ := left tk hk'
    simp only [keyOf, a1, a2, b1, b2, sym m hm m' hm']
  · have := tk.length_eq
    have sg := S.signers
    rw [n, show M.val.length = _ from len] at this
    simp at this; omega
theorem control : Unsummed := unsummed

end Refine.Glaze.Dealer
