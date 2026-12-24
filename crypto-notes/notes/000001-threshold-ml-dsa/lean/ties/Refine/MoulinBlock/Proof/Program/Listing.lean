import Refine.MoulinUnaided.Proof.Program.Listing
import Refine.MoulinBlock.Proof.Program.Rows
import Block.Joined.Proof.Placing.Ok
/-! # The slots of stacks and rows -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable [moulin_unaided.Ext] {k : Kind} {R : Run} {p : program.Program}

theorem c_cases (k : Kind) : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
theorem copies_small (hk : k = .block) : k.copies ≤ k.cts ∧ k.cts ≤ 656 := by
  have := Block.Joined.Placing.copies_le (k := k); have := (Block.Joined.Placing.counts (k := k)).2.2; unfold Kind.cts at *; omega
theorem address_below (hk : k = .block) {x : Name} (hx : x.Uses k) : k.address x < 16384 * k.cts := by
  have := Block.Joined.Placing.address_lt hx; omega
theorem name_wire (hk : k = .block) (g : Good R p) (one : oneAt p = oneOf k) {x : Name} (hx : x.Uses k) :
    k.address x < p.wires.val := by
  have := address_below hk hx
  have := (g.toFormed.den_base (R := R) (w := oneAt p) le_rfl).2.2
  unfold oneOf at one; omega

section Stacks
variable (hk : k = .block) {T : mac.Stacks} (h : StacksAre k T) {v j : Usize}
include h
theorem stack_width (hv : v.val / 16384 < k.stacks) : T.masks_at v ⦃ x => x.val = k.width (v.val / 16384) ⦄ := by
  unfold mac.Stacks.masks_at
  have := slots_val
  step as ⟨i, hi⟩
  rw [slots_val] at hi
  exact hi ▸ nats_index h.masks (hi ▸ hv)
include hk
theorem stack_key (hl : Block.Joined.Placing.Lane k v.val j.val) : T.key v j ⦃ x => x.val = k.atPlace v.val j.val ⦄ := by
  have b := Block.Joined.Placing.at_lt hl; have := copies_small hk; have := slots_val
  rw [Block.Joined.Placing.at_div] at b
  unfold mac.Stacks.key
  step as ⟨i, hi⟩
  rw [slots_val] at hi
  refine spec_bind (nats_index h.first (hi ▸ hl.1)) fun a ha => ?_
  rw [hi] at ha
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [h5, h3, h4, h2, ha, slots_val]; rfl
theorem stack_mask (hl : Block.Joined.Placing.Lane k v.val (3 + j.val)) : T.mask v j ⦃ x => x.val = k.atPlace v.val (3 + j.val) ⦄ := by
  have b := Block.Joined.Placing.at_lt hl; have := copies_small hk; have := slots_val; have := keys_val
  rw [Block.Joined.Placing.at_div] at b
  unfold mac.Stacks.mask
  step as ⟨i, hi⟩
  rw [slots_val] at hi
  refine spec_bind (nats_index h.first (hi ▸ hl.1)) fun a ha => ?_
  rw [hi] at ha
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  rw [h5, h3, h4, h2, h1, ha, slots_val, keys_val, Nat.add_assoc]; rfl
end Stacks

theorem span_lt {w i : ℕ} (hi : i < w) : i / k.c < span k w ∧ k.c * (i / k.c) < w := by
  unfold span; rcases c_cases k with e | e <;> rw [e] <;> omega
theorem mask_address (r : RowId) {i : ℕ} (hi : i < r.size) :
    k.address (.mask (maskAt r i)) = k.atPlace (k.rowAt r (i / k.c)) (3 + i % k.c) := by
  simp only [Kind.address, maskAt, Kind.fixed, Option.getD_some, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
theorem key_address (r : RowId) (u : Fin r.size) (l : Fin 3) : k.address (.mask (.key r u l)) = k.atPlace (k.rowAt r u) l := rfl

section Rows
variable (hk : k = .block) {S : mac.Placed} {n w : ℕ} {ρ : ℕ → RowId} (h : Sited k S n w ρ) {r i l : Usize}
include h
theorem Sited.slot_lt {r u : ℕ} (hr : r < n) (hu : u < span k w) : span k w * r + u < n * span k w := by
  have := Nat.mul_le_mul_left (span k w) (show r + 1 ≤ n from hr)
  rw [Nat.mul_comm n]; rw [Nat.mul_succ] at this; omega
theorem Sited.place_at {r u : ℕ} (hr : r < n) (hu : u < span k w) :
    S.places.val[span k w * r + u]!.val = k.rowAt (ρ r) u := by
  rw [nats_get h.places (h.slot_lt hr hu), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hu]; rfl
theorem Sited.size_pos {r : ℕ} (hr : r < n) : 0 < w := (h.uses r hr).2 ▸ Nat.pos_of_ne_zero (NeZero.ne _)
include hk
theorem Sited.lane {r i j : ℕ} (hr : r < n) (hi : i < w) (hj : j < 3 + k.c ∧ (w = 1 → j < 4)) :
    Block.Joined.Placing.Lane k (k.rowAt (ρ r) (i / k.c)) j :=
  Block.Joined.Placing.row_lane (h.uses r hr).1 ((h.uses r hr).2 ▸ (span_lt hi).2) ((h.uses r hr).2 ▸ hj)
theorem width_spec (hr : r.val < n) :
    S.width r ⦃ x => 0 < x.val ∧ ∀ i < w, i / x.val = i / k.c ∧ i % x.val = i % k.c ∧ (i < x.val ↔ i / k.c = 0) ⦄ := by
  have pos := h.size_pos hr
  have sp := (span_lt (k := k) pos).1
  have lane := h.lane hk (j := 0) hr pos (by omega)
  rw [Nat.zero_div] at sp lane
  unfold mac.Placed.width
  refine spec_bind (nats_index h.starts (by omega)) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (index_at _ (by rw [castSize, ha, nats_len h.places]; exact h.slot_lt hr sp)) fun b hb => ?_
  rw [castSize, ha] at hb
  have e : (UScalar.cast .Usize b).val = k.rowAt (ρ r) 0 := by rw [castSize, hb]; exact h.place_at hr sp
  refine spec_mono (stack_width h.stacked (e ▸ lane.1)) fun x hx => ?_
  rw [e] at hx
  have c := c_cases k
  have : x.val = k.c ∨ w = 1 ∧ x.val = 1 := by
    have f := Block.Joined.Placing.row_facts (u := 0) (h.uses r hr).1 (by rw [(h.uses r hr).2]; omega)
    rcases Block.Joined.Placing.width_cases (k := k) (k.rowAt (ρ r) 0 / 16384) with a | a
    · exact .inl (hx.trans a.2)
    · refine .inr ⟨?_, hx.trans a.2⟩
      rcases e : Block.Joined.Placing.gapNo k (ρ r) 0 with _ | y <;> rw [e] at f
      · exact absurd f.2 (by omega)
      · rcases f.2.2 with b | b
        · rw [← (h.uses r hr).2, b]
        · have := (Block.Joined.Placing.gap_facts y).2.2.1.2 b; rw [← f.2.1] at this; omega
  rcases this with e | ⟨e, e'⟩
  · rw [e]; exact ⟨by omega, fun i _ => ⟨rfl, rfl, by rcases c with c | c <;> rw [c] <;> omega⟩⟩
  · rw [e']; refine ⟨by omega, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    simp
theorem slot_spec' (hr : r.val < n) (hi : i.val < w) : S.slot r i ⦃ v => v.val = span k w * r.val + i.val / k.c ⦄ := by
  have lt := h.slot_lt hr (span_lt (k := k) hi).1
  have := nats_len h.places
  unfold mac.Placed.slot
  refine spec_bind (nats_index h.starts (by omega)) fun a ha => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (width_spec hk h hr) fun x hx => ?_
  have := hx.1
  step as ⟨y, hy⟩
  rw [(hx.2 _ hi).1] at hy
  have e := castSize a
  step as ⟨z, hz⟩
  rw [hz, e, ha, hy]
theorem place_spec (hr : r.val < n) (hi : i.val < w) : S.place r i ⦃ v => v.val = k.rowAt (ρ r) (i.val / k.c) ⦄ := by
  unfold mac.Placed.place
  refine spec_bind (slot_spec' hk h hr hi) fun a ha => ?_
  refine spec_bind (index_at _ (by rw [ha, nats_len h.places]; exact h.slot_lt hr (span_lt hi).1)) fun b hb => spec.ret ?_
  rw [castSize, hb, ha]; exact h.place_at hr (span_lt hi).1
theorem lane_small {v j : ℕ} (l : Block.Joined.Placing.Lane k v j) : k.atPlace v j < 2 ^ 32 := by
  have := Block.Joined.Placing.at_lt l; have := copies_small hk; omega
theorem mask_spec (hr : r.val < n) (hi : i.val < w) : S.mask r i ⦃ a => a.val = k.address (.mask (maskAt (ρ r) i)) ⦄ := by
  have c := c_cases k
  have lane := h.lane hk (j := 3 + i.val % k.c) hr hi ⟨by rcases c with c | c <;> rw [c] <;> omega, fun e => by
    have : i.val = 0 := by omega
    simp [this]⟩
  unfold mac.Placed.mask
  refine spec_bind (place_spec hk h hr hi) fun a ha => ?_
  refine spec_bind (width_spec hk h hr) fun x hx => ?_
  have := hx.1
  step as ⟨y, hy⟩
  rw [(hx.2 _ hi).2.1] at hy
  refine spec_bind (stack_mask hk h.stacked (by rw [ha, hy]; exact lane)) fun z hz => ?_
  rw [ha, hy] at hz
  refine spec_mono (slot_spec (hz ▸ lane_small hk h lane)) fun t ht => ?_
  rw [ht, hz, mask_address _ ((h.uses r hr).2 ▸ hi)]
theorem key_beside_spec (hr : r.val < n) (hi : i.val < w) (hl : l.val < 3) :
    S.key_beside r i l ⦃ a => a.val = k.address (.mask (.key (ρ r) (.ofNat _ (i.val / k.c)) ⟨l, hl⟩)) ⦄ := by
  have lane := h.lane hk (j := l.val) hr hi ⟨by omega, fun _ => by omega⟩
  unfold mac.Placed.key_beside
  refine spec_bind (place_spec hk h hr hi) fun a ha => ?_
  refine spec_bind (stack_key hk h.stacked (by rw [ha]; exact lane)) fun z hz => ?_
  rw [ha] at hz
  refine spec_mono (slot_spec (hz ▸ lane_small hk h lane)) fun t ht => ?_
  rw [ht, hz, key_address, Fin.val_ofNat, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt ((h.uses r hr).2 ▸ hi))]
theorem key_spec (hr : r.val < n) (hl : l.val < 3) :
    S.key r l ⦃ a => a.val = k.address (.mask (.key (ρ r) (ρ r).first ⟨l, hl⟩)) ⦄ :=
  spec_mono (key_beside_spec hk h (i := 0#usize) hr (h.size_pos hr) hl) fun a ha => by
    rw [ha, key_address, key_address]; simp [RowId.first]
end Rows
end Refine.MoulinBlock.Prog
