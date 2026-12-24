import Refine.Pingo.Proof.Engine.Circuit.Plan
/-! # Constants, wires and forms -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
variable {τ : Tower} {W m : ℕ}

theorem table_eq : circuit.TABLE = ok 113#usize := by
  have : circuit.TABLE ⦃ x => x = 113#usize ⦄ := by unfold circuit.TABLE; step*
  obtain ⟨x, e, rfl⟩ := spec_imp_exists this; exact e
theorem e_eq : circuit.E = ok 226#usize := by
  have : circuit.E ⦃ x => x = 226#usize ⦄ := by unfold circuit.E; rw [table_eq]; simp only [bind_tc_ok]; step*
  obtain ⟨x, e, rfl⟩ := spec_imp_exists this; exact e
theorem blocks_spec (b : Usize) (h : b.val < 5) : Array.index_usize circuit.BLOCKS b ⦃ x => x.val = blk b.val ⦄ := by
  step as ⟨x, hx⟩
  have : ∀ k < 5, (circuit.BLOCKS.val[k]!).val = blk k := by unfold circuit.BLOCKS; decide +kernel
  rw [hx, ← this _ h, getElem!_pos circuit.BLOCKS.val _ (by simpa using h)]
theorem starts_spec (b : Usize) (h : b.val < 5) : Array.index_usize circuit.STARTS b ⦃ x => x.val = sta b.val ⦄ := by
  step as ⟨x, hx⟩
  have : ∀ k < 5, (circuit.STARTS.val[k]!).val = sta k := by unfold circuit.STARTS; decide +kernel
  rw [hx, ← this _ h, getElem!_pos circuit.STARTS.val _ (by simpa using h)]
theorem blk_sta (b : ℕ) (h : b < 5) : 8 ≤ blk b ∧ blk b ≤ 9 ∧ sta b + blk b ≤ 43 := by
  rcases b with _ | _ | _ | _ | _ | k <;> first | decide | omega

theorem val_nil (w) : val τ W w [] = 0 := funext fun _ => by simp [val]
theorem val_append (w l l') : val τ W w (l ++ l') = val τ W w l + val τ W w l' := funext fun _ => by simp [val]
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {l l' a b} (h : List.Forall₂ R l l') (hab : R a b) : List.Forall₂ R (l ++ [a]) (l' ++ [b]) :=
  List.rel_append h (.cons hab .nil)

theorem bits16_succ (v b k) : bits16 v b (k + 1) = bits16 v b k ||| (v[k]! >>> b % 2 ^ 16 &&& 1) <<< k % 2 ^ 16 := by
  simp [bits16, List.range_succ]
theorem bits_spec (values : Std.Array U64 16#usize) (b : Usize) (hb : b.val < 64) :
    circuit.forms_loop0_loop0 ⟨0#usize, 16#usize⟩ values b 0#u16 ⦃ f => f.val = bits16 (nats values.val) b.val 16 ⦄ := by
  unfold circuit.forms_loop0_loop0
  refine index_loop _ (fun k (f : U16) => f.val = bits16 (nats values.val) b.val k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' f hi e hf
    simp only [circuit.forms_loop0_loop0.body, e, bind_tc_ok, lift]
    have hi : i.val < 16 := hi
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    have ex : (nats values.val)[i.val]! = x.val := by rw [hx, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]
    rw [bits16_succ, ← hf, ex, UScalar.val_or, hz, UScalar.val_and, UScalar.cast_val_eq, hy]
    simp [U16.size, U16.numBits]
  · intro it it' f e hf
    simp only [circuit.forms_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hf⟩
theorem forms_spec (values : Std.Array U64 16#usize) (w : Usize) (hw : w.val ≤ 64) :
    circuit.forms values w ⦃ v => nats v.val = (List.range w.val).map (formOf (nats values.val)) ⦄ := by
  unfold circuit.forms circuit.forms_loop0
  have big := @usize_big
  refine index_loop _ (fun k (v : alloc.vec.Vec U16) => nats v.val = (List.range k).map (formOf (nats values.val))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have vl : v.val.length = i.val := by simpa [nats] using congrArg List.length hv
    simp only [circuit.forms_loop0.body, e, bind_tc_ok, lift]
    step with bits_spec values i (by omega) as ⟨f, hf⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, List.range_succ, List.map_append, ← hv]
    simp only [nats, List.map_append, List.map_cons, List.map_nil, formOf, fold16, UScalar.val_xor, UScalar.val_and, ha, hb, hc, hd, hf]
    simp [U16.size, U16.numBits]
  · intro it it' v e hv
    simp only [circuit.forms_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

variable {c : circuit.Circuit} (h : Shape W m c)
include h
theorem get_wire (i : Usize) (hi : i.val < c.wires.length) :
    c.wires.index_usize i ⦃ w => IsWire τ W m w (val τ W c.wires.val [i.val]) ⦄ := by
  step as ⟨w, hw⟩
  have hi' : i.val < c.wires.val.length := hi
  refine ⟨by rw [hw]; exact h.each _ (List.getElem_mem _), fun k _ => ?_⟩
  simp only [val, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [getElem!_pos c.wires.val i.val hi', hw]
theorem zero_wire : small.Wire.zero c.words ⦃ w => IsWire τ W m w (val τ W c.wires.val []) ⦄ := by
  have := h.words; have := h.small; have big := @usize_big
  rw [val_nil]
  exact spec_mono (zero_spec τ (n := m) c.words (by omega)) fun _ e => h.words ▸ e
theorem form_spec (t : Usize) (ht : t.val < 2) (f : U16) :
    circuit.Circuit.form c t f ⦃ w => IsWire τ W m w (val τ W c.wires.val (formList t.val f.val)) ⦄ := by
  unfold circuit.Circuit.form circuit.Circuit.form_loop
  have cnt := h.count
  have big := @usize_big
  step with zero_wire (τ := τ) h as ⟨z, hz⟩
  refine index_loop _ (fun k (w : small.Wire) => IsWire τ W m w (val τ W c.wires.val (((List.range k).filter f.val.testBit).map (113 * t.val + ·))))
    _ _ _ _ (by simp) hz ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < 16 := hi
    simp only [circuit.Circuit.form_loop.body, e, bind_tc_ok, lift, table_eq]
    step as ⟨x, hx⟩
    have bit : (x &&& 1#u16 = 1#u16) ↔ f.val.testBit i.val = true := by
      rw [UScalar.eq_equiv, UScalar.val_and, hx, Nat.testBit]
      simp [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
    split
    · rename_i c1
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step with get_wire (τ := τ) h b (by omega) as ⟨u, hu⟩
      step with add_spec τ h.room hw hu as ⟨v, hv⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, List.map_append, val_append, List.filter_cons_of_pos (bit.1 c1)]
      have : b.val = 113 * t.val + i.val := by rw [hb, ha]; simp [mul_comm]
      simpa [this] using hv
    · rename_i c1
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (fun e => c1 (bit.2 e))]
      simpa using hw
  · intro it it' w e hw
    simp only [circuit.Circuit.form_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hw⟩
end Cc

end Refine.Pingo.Eng
