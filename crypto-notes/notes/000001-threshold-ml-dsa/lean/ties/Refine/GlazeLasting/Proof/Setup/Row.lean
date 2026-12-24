import Refine.GlazeLasting.Proof.Setup.Layout
import Refine.MoulinUnaided.Proof.Program.Keep
import Refine.MoulinUnaided.Proof.Program.Links
/-! # The one MAC row of a set-up -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Setup.Prg
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc Classical
open MoulinUnaided MoulinUnaided.Prog MoulinUnaided.Prog.Pl
open _root_.Moulin (Fp coords)
variable {S : mac.Placed} {T : mac.Stacks} {R : Run} {p : program.Program}

/-- One row of 8,204 masks, with mask k at place k. -/
structure Row (S : mac.Placed) : Prop where
  (one : Single S.stacks) (rows : S.rows.val = 1) (masks : S.masks.val = 8204)
  (places : nats S.places.val = (List.range 8204).map id) (starts : nats S.starts.val = (List.range 2).map (8204 * ·))
theorem kv : mac.KEYS.val = 3 := by simp [mac.KEYS]
theorem none_val : mac.NONE.val = 2 ^ 32 - 1 := by unfold mac.NONE; rw [max32]; simp [U32.max, U32.numBits]
theorem _root_.Refine.GlazeLasting.Setup.Single.first (h : Single T) : nats T.first.val = (List.range 1).map fun _ => 0 := by rw [h.1]; rfl
theorem _root_.Refine.GlazeLasting.Setup.Single.wide (h : Single T) : nats T.masks.val = (List.range 1).map fun _ => 1 := by rw [h.2]; rfl
theorem single_at (h : Single T) {v : Usize} (hv : v.val < 16384) : T.masks_at v ⦃ a => a.val = 1 ⦄ := by
  unfold mac.Stacks.masks_at
  exact spec_bind (div_is Pl.slots_val (by decide)) fun s hs => nats_vec_at h.wide (by omega)
theorem single_key (h : Single T) {v l : Usize} (hv : v.val < 16384) (hl : l.val < 3) : T.key v l ⦃ a => a.val = 16384 * l.val + v.val ⦄ := by
  unfold mac.Stacks.key
  refine spec_bind (div_is Pl.slots_val (by decide)) fun s hs => spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := l.val) (by omega) (by omega)) fun b hb => spec_bind (mul_is (n := 16384 * l.val) (by rw [hb, Pl.slots_val]) (by omega)) fun c hc => ?_
  exact spec_bind (rem_is Pl.slots_val (by decide)) fun d hd => add_is (by omega) (by omega)
theorem single_mask (h : Single T) {v g : Usize} (hv : v.val < 16384) (hg : g.val = 0) : T.mask v g ⦃ a => a.val = 16384 * 3 + v.val ⦄ := by
  have := kv
  unfold mac.Stacks.mask
  refine spec_bind (div_is Pl.slots_val (by decide)) fun s hs => spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := 3) (by omega) (by omega)) fun b hb => spec_bind (add_is (n := 3) (by omega) (by omega)) fun b' hb' => ?_
  refine spec_bind (mul_is (n := 16384 * 3) (by rw [hb', Pl.slots_val]) (by omega)) fun c hc => ?_
  exact spec_bind (rem_is Pl.slots_val (by decide)) fun d hd => add_is (by omega) (by omega)

variable [moulin_unaided.Ext]
section
variable (a : Row S) {r k l : Usize} (hr : r.val = 0)
include a hr
theorem Row.width : S.width r ⦃ x => x.val = 1 ⦄ := by
  unfold mac.Placed.width
  refine spec_bind (nats_vec_at a.starts (by omega)) fun i hi => spec_bind (to_usize _) fun j hj => ?_
  refine spec_bind (nats_vec_at a.places (by omega)) fun x hx => spec_bind (to_usize _) fun y hy => single_at a.one ?_
  simp only [id] at hx; omega
theorem Row.slot (hk : k.val < 8204) : S.slot r k ⦃ x => x.val = k.val ⦄ := by
  unfold mac.Placed.slot
  refine spec_bind (nats_vec_at a.starts (by omega)) fun i hi => spec_bind (to_usize _) fun j hj => spec_bind (a.width hr) fun w hw => ?_
  exact spec_bind (div_is hw (by decide)) fun d hd => add_is (by omega) (by omega)
theorem Row.place (hk : k.val < 8204) : S.place r k ⦃ x => x.val = k.val ⦄ := by
  unfold mac.Placed.place
  exact spec_bind (a.slot hr hk) fun i hi => spec_bind (nats_vec_at a.places (by omega)) fun x hx => spec.ret (by rw [castSize, hx, id, hi])
theorem Row.mask (hk : k.val < 8204) : S.mask r k ⦃ x => x.val = 16384 * 3 + k.val ⦄ := by
  unfold mac.Placed.mask
  refine spec_bind (a.place hr hk) fun i hi => spec_bind (a.width hr) fun w hw => spec_bind (rem_is hw (by decide)) fun d hd => ?_
  exact spec_bind (single_mask a.one (by omega) (by omega)) fun x hx => spec_mono (slot_spec (by omega)) fun y hy => by omega
theorem Row.beside (hk : k.val < 8204) (hl : l.val < 3) : S.key_beside r k l ⦃ x => x.val = 16384 * l.val + k.val ⦄ := by
  unfold mac.Placed.key_beside
  exact spec_bind (a.place hr hk) fun i hi => spec_bind (single_key a.one (by omega) hl) fun x hx => spec_mono (slot_spec (by omega)) fun y hy => by omega
theorem Row.key (hl : l.val < 3) : S.key r l ⦃ x => x.val = 16384 * l.val ⦄ := spec_mono (a.beside (k := 0#usize) hr (by simp) hl) fun _ h => by simpa using h
end

theorem row_new (h : Single T) {v : alloc.vec.Vec U32} (hv : nats v.val = (List.range 8204).map id) {m : Usize} (hm : m.val = 8204) :
    mac.Placed.new T v 1#usize m ⦃ S => Row S ∧ S.links.val.length = 8204 ∧ nats S.carried.val = (List.range 8204).map fun _ => 2 ^ 32 - 1 ⦄ := by
  have lv := Pl.nats_len hv
  unfold mac.Placed.new mac.Placed.new_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (range_loop _ 1 (fun i (x : alloc.vec.Vec U32 × Usize) => nats x.1.val = (List.range (i + 1)).map (8204 * ·) ∧ x.2.val = 8204 * i)
    (fun x => nats x.1.val = (List.range 2).map (8204 * ·) ∧ x.2.val = 8204) _ _ rfl (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, t⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have i0 : i.val = 0 := by omega
    rw [i0] at h1 h2 ⊢
    simp only [mac.Placed.new_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at hv (by omega)) fun x hx => spec_bind (to_usize _) fun y hy => ?_
    simp only [id] at hx
    refine spec_bind (single_at h (by omega)) fun c hc => spec_bind (ceil_is hc (by decide)) fun d hd => ?_
    refine spec_bind (add_is (n := 8204) (by omega) (by omega)) fun u hu => spec_bind (to_u32 (by omega)) fun w hw => ?_
    exact spec_bind (push_is _ _ (by rw [Pl.nats_len h1]; omega)) fun s' hs' => spec.ret ⟨_, rfl, hs' ▸ nats_push h1 (by omega), hu⟩
  · rintro it ⟨s, t⟩ e h
    simp only [mac.Placed.new_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, h⟩
  rintro ⟨s, t⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (assert_ok (UScalar.eq_of_val_eq (by simp; omega))) fun _ _ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun x ⟨hx, _⟩ => spec_bind (mul_is (n := 8204) (by simp; omega) (by omega)) fun c hc => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun y ⟨hy, _⟩ => ?_
  rw [stacks_clone, bind_tc_ok]
  refine spec.ret ⟨⟨h, rfl, hm, hv, h1⟩, by rw [hx, List.length_replicate, h2], nats_of (by rw [hy, List.length_replicate, hc]) fun i hi => ?_⟩
  dsimp only
  rw [hy, getElem!_pos _ i (by rw [List.length_replicate]; omega), List.getElem_replicate, none_val]

variable {A : ℕ → Val} {ws : program.Wires}
theorem quiet_then {p' p'' c c' new m} (q : Quiet R p p' c) (s : Step R p' p'' c' new m) : Step R p p'' (c + c') new m := by simpa using q.trans s
theorem list_slots (g : Good R p) {v : alloc.vec.Vec U32} {n : ℕ} {f : ℕ → ℕ} (hv : nats v.val = (List.range n).map f) (lt : ∀ i < n, f i ≤ oneAt p)
    (room : Room p (n + 1)) : p.list v.deref ⦃ r => Quiet R p r.2 (n + 1) ∧ At r.2 r.1 n f ⦄ := by
  have len := Pl.nats_len hv
  have := list_spec g (l := v.deref) (fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simp only [deref_val] at hi ⊢
    rw [← getElem!_pos v.val i hi, nats_at hv (len ▸ hi)]; exact (g.toFormed.den_base (lt i (len ▸ hi))).2.2) (by rwa [deref_val, len])
  rw [deref_val, len] at this
  exact spec_mono this fun r h => ⟨h.1, h.2.congr fun i hi => nats_at hv hi⟩
theorem row_carry (a : Row S) (hc : nats S.carried.val = (List.range 8204).map fun _ => 2 ^ 32 - 1) (g : Good R p) (cts : 4 ≤ p.layout.ciphertexts.val)
    (h : Has R p ws 8192 A) (rdy : Rdys p ws) (fresh : ∀ i < 8192, ¬ Used p (16384 * 3 + i)) (room : Room p (2 ^ 16)) :
    S.carry_in_row p 0#usize ws ⦃ y => Step R p y.2 (2 ^ 16) ((List.range 8192).map fun i => A i - cell (16384 * 3 + i)) (upTo 8192 (16384 * 3 + ·)) ∧
      Row y.1 ∧ y.1.links = S.links ∧ nats y.1.carried.val = (List.range 8204).map fun k => if k < 8192 then p.count.val + k else 2 ^ 32 - 1 ⦄ := by
  have len := h.len; have small := g.toFormed.count_lt
  unfold mac.Placed.carry_in_row mac.Placed.carry_in_row_loop0 mac.Placed.carry_in_row_loop1
  refine spec_bind (len_spec ws) fun _ _ => spec_bind (len_spec ws) fun n hn => ?_
  refine spec_bind (range_loop _ 8192 (fun i (x : alloc.vec.Vec U32) => nats x.val = (List.range i).map (16384 * 3 + ·))
    (fun x => nats x.val = (List.range 8192).map (16384 * 3 + ·)) _ _ (hn.trans len) (by simp) rfl ?_ ?_) fun v hv => ?_
  · rintro i it it' s hi e hs
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    refine spec_bind (add_is (n := i.val) (by simp) (by omega)) fun j hj => spec_bind (a.mask rfl (by omega)) fun w hw => ?_
    exact spec_bind (push_is _ _ (by rw [Pl.nats_len hs]; omega)) fun s' hs' => spec.ret ⟨_, rfl, hs' ▸ nats_push hs (by omega)⟩
  · rintro it s e hs
    simp only [mac.Placed.carry_in_row_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hs⟩
  refine spec_bind (list_slots g hv (fun i hi => by unfold oneAt; omega) (by unfold Room at *; omega)) ?_
  rintro ⟨m, p1⟩ ⟨q1, m1⟩
  have s1 := q1.size; have c1 := q1.count_eq g
  refine spec_bind (open_masked_spec q1.good (h.mono q1.toLater) (rdy.mono h.valid q1.toLater)
    ⟨m1, fun i hi => by rw [q1.layout]; omega, fun i hi u => (q1.used _ u).elim (fresh i hi) id, fun i _ j _ e => by omega⟩ (by unfold Room at *; dsimp only at *; omega)) ?_
  rintro ⟨o, p2⟩ ⟨q2, o1, -⟩
  simp only [Std.uncurry_apply_pair]
  replace o1 : o.first.val = p.count.val := by dsimp only at o1 c1; rw [o1, c1]; rfl
  refine spec_bind (len_spec ws) fun n' hn' => spec_bind (range_loop _ 8192 (fun i (x : mac.Placed) => Row x ∧ x.links = S.links ∧
    nats x.carried.val = (List.range 8204).map fun k => if k < i then p.count.val + k else 2 ^ 32 - 1) _ _ _ (hn'.trans len) (by simp) ⟨a, rfl, nats_congr hc fun _ _ => (if_neg (Nat.not_lt_zero _)).symm⟩ ?_ ?_)
    fun x hx => spec.ret ⟨(quiet_then q1 q2).weaken (by omega) le_rfl, hx⟩
  · rintro i it it' s hi e ⟨b1, b2, b3⟩
    have := b1.masks; have l3 := Pl.nats_len b3
    simp only [mac.Placed.carry_in_row_loop1.body, mac.Placed.note, e, bind_tc_ok, bind_assoc_eq]
    refine spec_bind (add_is (n := i.val) (by simp) (by omega)) fun j hj => spec_bind (Usize.add_spec (by have := usize_big; omega)) fun t ht => ?_
    refine spec_bind (mul_is (n := 0) (by simp) (by omega)) fun z hz => spec_bind (add_is (n := i.val) (by omega) (by omega)) fun u hu => ?_
    refine spec_bind (vec_put _ (by omega)) ?_
    rintro ⟨_, back⟩ hb
    simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
    refine spec.ret ⟨_, rfl, ⟨b1.one, b1.rows, b1.masks, b1.places, b1.starts⟩, b2, nats_of (by rw [hb]; simpa using l3) fun k hk => ?_⟩
    dsimp only at hb ⊢
    rw [hb, bang_set (by omega), hu]
    split_ifs with c1 c2 c2
    · rw [cast32 (by omega), ht, o1, c1]
    · omega
    · rw [nats_at b3 hk, if_pos (by omega)]
    · rw [nats_at b3 hk, if_neg (by omega)]
  · rintro it s e hs
    simp only [mac.Placed.carry_in_row_loop1.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hs⟩
end Refine.GlazeLasting.Setup.Prg
