import Refine.MoulinUnaided.Proof.Program.Sites
import MoulinUnaided.Proof.Placing.A5
/-! # Steps that form lists, and the slots of stacks and rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
variable [Ext] {k : Kind} {R : Run} {p : program.Program}

theorem bind_ok {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | div => simp at h
  | vis e k => simp at h
theorem spec_and {α : Type} {x : Result α} {P Q : α → Prop} (h : x ⦃ a => P a ⦄) (h' : ∀ a, x = ok a → Q a) :
    x ⦃ a => P a ∧ Q a ⦄ := by
  obtain ⟨a, e, ha⟩ := spec_imp_exists h
  rw [e]; exact spec.ret ⟨ha, h' a e⟩

/-- A step that forms lists alone. -/
structure Listed (R : Run) (p p' : program.Program) (c : ℕ) : Prop where
  quiet : Quiet R p p' c
  nodes : p'.nodes = p.nodes
  opening : p'.opening = p.opening
theorem Listed.trans {p' p'' c c'} (h : Listed R p p' c) (h' : Listed R p' p'' c') : Listed R p p'' (c + c') :=
  ⟨by simpa using h.quiet.trans h'.quiet, h'.nodes.trans h.nodes, h'.opening.trans h.opening⟩
theorem Listed.weaken {p' c c'} (h : Listed R p p' c) (hc : c ≤ c') : Listed R p p' c' :=
  ⟨h.quiet.weaken hc le_rfl, h.nodes, h.opening⟩
theorem Listed.later {p' c} (h : Listed R p p' c) : Later R p p' := h.quiet.toLater
theorem Listed.good {p' c} (h : Listed R p p' c) : Good R p' := h.quiet.good
theorem Listed.room {p' c d} (h : Listed R p p' c) (room : Room p (c + d)) : Room p' d := by
  have := h.quiet.size; unfold Room at room ⊢; omega
theorem Listed.oneAt {p' c} (h : Listed R p p' c) : oneAt p' = oneAt p := by unfold Prog.oneAt; rw [h.later.layout]
theorem list_frame {l : Slice U32} {r} (h : p.list l = ok r) : r.2.nodes = p.nodes ∧ r.2.opening = p.opening := by
  have tail {a : Result U32} {b : Result (alloc.vec.Vec U32)} {c : Result (alloc.vec.Vec U32)} {d : Result U32}
      {e : alloc.vec.Vec U32 → Result U32}
      (h : (do
        let a ← a; let v ← b; let v1 ← c; let i3 ← d; let i5 ← e v1
        ok ((⟨a, i3, 1#u32, i5⟩ : program.Wires), { p with lists := v, greatest := v1 })) = ok r) :
      r.2.nodes = p.nodes ∧ r.2.opening = p.opening := by
    obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h
    obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  unfold program.Program.list at h
  obtain ⟨⟨t, u⟩, -, h⟩ := bind_ok h
  simp only [Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨b, -, h⟩ := bind_ok h
    split at h
    · exact tail h
    · obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h
      obtain rfl := Result.ok_injective h; exact ⟨rfl, rfl⟩
  · exact tail h
theorem list_listed (g : Good R p) {l : Slice U32} (hl : ∀ w ∈ l.val, w.val < p.wires.val) (room : Room p (l.val.length + 1)) :
    p.list l ⦃ r => Listed R p r.2 (l.val.length + 1) ∧ At r.2 r.1 l.val.length fun i => l.val[i]!.val ⦄ :=
  spec_mono (spec_and (list_spec g hl room) fun _ => list_frame) fun _ h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2⟩
theorem concat_listed (g : Good R p) {parts : Slice program.Wires} {n} (h : ∀ ws ∈ parts.val, Valid p ws)
    (hn : (parts.val.flatMap (wiresOf p)).length = n) (room : Room p (n + 1)) :
    p.concat parts ⦃ r => Listed R p r.2 (n + 1) ∧ At r.2 r.1 n fun i => (parts.val.flatMap (wiresOf p))[i]! ⦄ :=
  spec_mono (spec_and (Q := fun r => r.2.nodes = p.nodes ∧ r.2.opening = p.opening) (concat_spec g h hn room) fun _ e => by
    unfold program.Program.concat at e
    obtain ⟨_, -, e⟩ := bind_ok e
    exact list_frame e) fun _ h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2⟩
/-- A list of n wires, given by their numbers. -/
theorem list_at (g : Good R p) {l : Slice U32} {n : ℕ} {a : ℕ → ℕ} (len : l.val.length = n) (ha : ∀ i < n, l.val[i]!.val = a i)
    (lt : ∀ i < n, a i < p.wires.val) (room : Room p (n + 1)) : p.list l ⦃ r => Listed R p r.2 (n + 1) ∧ At r.2 r.1 n a ⦄ := by
  subst len
  refine spec_mono (list_listed g (fun w hw => ?_) room) fun r hr => ⟨hr.1, hr.2.congr ha⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [← getElem!_pos l.val i hi, ha i hi]; exact lt i hi

/-! ## Tables of numbers -/
theorem nats_len {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : nats l = (List.range n).map f) :
    l.length = n := by simpa [nats] using congrArg List.length h
theorem nats_get {ty : UScalarTy} {l : List (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : nats l = (List.range n).map f) {i : ℕ}
    (hi : i < n) : l[i]!.val = f i := by
  have len := nats_len h
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_eq_getElem (len ▸ hi)] at this
  rw [getElem!_pos l i (len ▸ hi)]; exact Option.some.inj this
theorem index_at {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i hi) fun x h => by rw [h, getElem!_pos v.val _ hi]
theorem nats_index {ty : UScalarTy} {v : alloc.vec.Vec (UScalar ty)} {n : ℕ} {f : ℕ → ℕ} (h : nats v.val = (List.range n).map f)
    {i : Usize} (hi : i.val < n) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ x => x.val = f i.val ⦄ :=
  spec_mono (index_at v (nats_len h ▸ hi)) fun x e => by rw [e, nats_get h hi]
theorem c_cases (k : Kind) : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
theorem copies_small (hk : k.Valid) : k.copies ≤ k.cts ∧ k.cts ≤ 176 := by
  have := MoulinUnaided.Proof.Placing.copies_le (k := k); have := (MoulinUnaided.Proof.Placing.counts hk).2.2; unfold Kind.cts at *; omega
theorem address_below (hk : k.Valid) {x : Name} (hx : x.Uses k) : k.address x < 16384 * k.cts := by
  have := MoulinUnaided.Proof.Placing.address_lt hk hx; omega
theorem name_wire (hk : k.Valid) (g : Good R p) (one : oneAt p = oneOf k) {x : Name} (hx : x.Uses k) :
    k.address x < p.wires.val := by
  have := address_below hk hx
  have := (g.toFormed.den_base (R := R) (w := oneAt p) le_rfl).2.2
  unfold oneOf at one; omega

section Stacks
variable (hk : k.Valid) {T : mac.Stacks} (h : StacksAre k T) {v j : Usize}
include h
theorem stack_width (hv : v.val / 16384 < k.stacks) : T.masks_at v ⦃ x => x.val = k.width (v.val / 16384) ⦄ := by
  unfold mac.Stacks.masks_at
  have := slots_val
  step as ⟨i, hi⟩
  rw [slots_val] at hi
  exact hi ▸ nats_index h.masks (hi ▸ hv)
include hk
theorem stack_key (hl : MoulinUnaided.Proof.Placing.Lane k v.val j.val) : T.key v j ⦃ x => x.val = k.atPlace v.val j.val ⦄ := by
  have b := MoulinUnaided.Proof.Placing.at_lt hk hl; have := copies_small hk; have := slots_val
  rw [MoulinUnaided.Proof.Placing.at_div] at b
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
theorem stack_mask (hl : MoulinUnaided.Proof.Placing.Lane k v.val (3 + j.val)) : T.mask v j ⦃ x => x.val = k.atPlace v.val (3 + j.val) ⦄ := by
  have b := MoulinUnaided.Proof.Placing.at_lt hk hl; have := copies_small hk; have := slots_val; have := keys_val
  rw [MoulinUnaided.Proof.Placing.at_div] at b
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
variable (hk : k.Valid) {S : mac.Placed} {n w : ℕ} {ρ : ℕ → RowId} (h : Sited k S n w ρ) {r i l : Usize}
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
    MoulinUnaided.Proof.Placing.Lane k (k.rowAt (ρ r) (i / k.c)) j :=
  MoulinUnaided.Proof.Placing.row_lane hk (h.uses r hr).1 ((h.uses r hr).2 ▸ (span_lt hi).2) ((h.uses r hr).2 ▸ hj)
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
    have f := MoulinUnaided.Proof.Placing.row_facts hk (u := 0) (h.uses r hr).1 (by rw [(h.uses r hr).2]; omega)
    rcases MoulinUnaided.Proof.Placing.width_cases (k := k) (k.rowAt (ρ r) 0 / 16384) with a | a
    · exact .inl (hx.trans a.2)
    · refine .inr ⟨?_, hx.trans a.2⟩
      rcases e : MoulinUnaided.Proof.Placing.gapNo k (ρ r) 0 with _ | y <;> rw [e] at f
      · exact absurd f.2 (by omega)
      · rcases f.2.2 with b | b
        · rw [← (h.uses r hr).2, b]
        · have := (MoulinUnaided.Proof.Placing.gap_facts hk y).2.2.1.2 b; rw [← f.2.1] at this; omega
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
theorem lane_small {v j : ℕ} (l : MoulinUnaided.Proof.Placing.Lane k v j) : k.atPlace v j < 2 ^ 32 := by
  have := MoulinUnaided.Proof.Placing.at_lt hk l; have := copies_small hk; omega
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
end Refine.MoulinUnaided.Prog
