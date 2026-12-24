import Refine.GraupelKeygen.Proof.Program.PlaceTaken
import Refine.MoulinUnaided.Proof.Program.Stacks
/-! # Stacks, rows and the slots that they take -/
noncomputable section
namespace Refine.GraupelKeygen.Program.Place
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust graupel_keygen moulin_mpc Finset Classical
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog.Pl Layout
open Refine.MoulinUnaided.Prog (LayoutIs placesOf layout_new)
variable {S : mac.Stacks}

theorem stacks_new {m : Slice Usize} (hm : nats m.val = (List.range 6).map fun _ => 3) : mac.Stacks.new m ⦃ S => StacksAre S ⦄ := by
  unfold mac.Stacks.new
  refine spec_bind (Pₘ := fun f => nats f.val = (List.range 6).map (6 * ·)) ?_ fun f hf => ?_
  · unfold mac.Stacks.new_loop
    have hl : m.len.val = 6 := by simpa using nats_len hm
    refine index_loop _ (fun i (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = (List.range i).map (6 * ·) ∧ x.2.val = 6 * i)
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' ⟨f, a⟩ hi e ⟨h1, h2⟩
      rw [hl] at hi
      dsimp only at h1 h2
      simp only [mac.Stacks.new_loop.body, e, bind_tc_ok]
      refine spec_bind (push_is f a (by rw [nats_len h1]; omega)) fun f' hf' => ?_
      refine spec_bind (nats_slice_at hm hi) fun w hw => ?_
      refine spec_bind (add_is (n := 6) (by rw [keys_val, hw]) (by omega)) fun b hb => ?_
      refine spec_bind (add_is (n := 6 * (i + 1)) (by omega) (by omega))
        fun c hc => (spec_ok _).2 ⟨_, rfl, hf' ▸ nats_push h1 h2, hc⟩
    · rintro it it' ⟨f, a⟩ e ⟨h1, -⟩
      simp only [mac.Stacks.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl ▸ h1⟩
  · refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize m fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨hf, ?_⟩
    rw [hv] at hm; exact hm
section
variable (h : StacksAre S)
include h
theorem stacks_count : mac.Stacks.count S ⦃ n => n.val = 6 ⦄ := (spec_ok _).2 (by simpa using nats_len h.first)
theorem stacks_ciphertexts : mac.Stacks.ciphertexts S ⦃ a => a.val = 36 ⦄ := by
  unfold mac.Stacks.ciphertexts
  refine spec_bind (stacks_count h) fun n hn => ?_
  refine spec_bind (sub_is (n := 5) (by simp; omega)) fun l hl => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := 33) (by rw [keys_val, ha, hl]) (by omega)) fun b hb => ?_
  refine spec_bind (nats_vec_at h.masks (by omega)) fun c hc => ?_
  exact add_is (by rw [hb, hc]) (by omega)
theorem stacks_masks_at {v : Usize} (hv : v.val < 98304) : mac.Stacks.masks_at S v ⦃ a => a.val = 3 ⦄ := by
  unfold mac.Stacks.masks_at
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  exact nats_vec_at h.masks (by omega)
theorem stacks_key {v l : Usize} (hv : v.val < 98304) (hl : l.val < 6) : mac.Stacks.key S v l ⦃ a => a.val = stack v l ⦄ := by
  unfold mac.Stacks.key stack
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := 6 * (v / 16384) + l) (by rw [ha]) (by omega)) fun b hb => ?_
  refine spec_bind (mul_is (n := 16384 * (6 * (v / 16384) + l)) (by rw [hb, slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
theorem stacks_mask {v g : Usize} (hv : v.val < 98304) (hg : g.val < 3) : mac.Stacks.mask S v g ⦃ a => a.val = stack v (3 + g) ⦄ := by
  unfold mac.Stacks.mask stack
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := 6 * (v / 16384) + 3) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
  refine spec_bind (add_is (n := 6 * (v / 16384) + (3 + g)) (by rw [hb]; omega) (by omega)) fun b' hb' => ?_
  refine spec_bind (mul_is (n := 16384 * (6 * (v / 16384) + (3 + g))) (by rw [hb', slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
omit h in
/-- The pairs of keys and masks of the stacks below n. -/
def rowPairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun s => (List.range 3).flatMap fun j =>
  (List.range 3).map fun l => (6 * s + l, 6 * s + 3 + j)
theorem stacks_pairs : mac.Stacks.pairs S ⦃ p => twos p.val = rowPairs 6 ⦄ := by
  unfold mac.Stacks.pairs
  refine spec_bind (stacks_count h) fun n hn => ?_
  unfold mac.Stacks.pairs_loop0
  refine index_loop _ (fun s (p : alloc.vec.Vec _) => twos p.val = rowPairs s ∧ p.val.length ≤ 9 * s) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro s it it' p hs e ⟨h1, h2⟩
    rw [hn] at hs
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at h.masks hs) fun a ha => ?_
    refine spec_bind (mul_is (n := 3 * 3) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
    refine spec_bind (Pₘ := fun p' => twos p'.val = rowPairs (s + 1) ∧ p'.val.length ≤ 9 * (s + 1)) ?_
      fun p' hp' => (spec_ok _).2 ⟨_, rfl, hp'⟩
    unfold mac.Stacks.pairs_loop0_loop0
    refine index_loop _ (fun g (q : alloc.vec.Vec _) => twos q.val = rowPairs s ++
      ((List.range g).map fun g => (6 * s.val + g % 3, 6 * s.val + 3 + g / 3)) ∧ q.val.length ≤ 9 * s + g)
      _ _ _ _ (by simp) ⟨by simpa using h1, by simpa using h2⟩ ?_ ?_
    · rintro g it it' q hg e ⟨q1, q2⟩
      rw [hb] at hg
      simp only [mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (nats_vec_at h.first hs) fun x hx => ?_
      refine spec_bind (rem_is keys_val (by decide)) fun y hy => ?_
      refine spec_bind (add_is (n := 6 * s + g % 3) (by rw [hx, hy]) (by omega)) fun u hu => ?_
      refine spec_bind (nats_vec_at h.first hs) fun x' hx' => ?_
      refine spec_bind (add_is (n := 6 * s + 3) (by rw [hx', keys_val]) (by omega)) fun y' hy' => ?_
      refine spec_bind (div_is keys_val (by decide)) fun d hd => ?_
      refine spec_bind (add_is (n := 6 * s + 3 + g / 3) (by rw [hy', hd]) (by omega)) fun v hv => ?_
      refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hq']; simp; omega⟩
      rw [hq', twos_push _ (a := u) (b := v) rfl, q1, hu, hv, List.range_succ, List.map_append, List.append_assoc]; rfl
    · rintro it it' q e ⟨q1, q2⟩
      simp only [mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [q1, hb, rowPairs, rowPairs, List.range_succ (n := s), List.flatMap_append, List.flatMap_singleton,
        three_each fun j l => (6 * s.val + l, 6 * s.val + 3 + j)]
  · rintro it it' p e ⟨h1, -⟩
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h1⟩
theorem placed_new {n s first : ℕ} (pos : 0 < s) (top : first + n * s ≤ 98304) {places : alloc.vec.Vec U32}
    (hp : nats places.val = (List.range (n * s)).map (first + ·)) {rows masks : Usize} (hn : rows.val = n) (hm : masks.val = 3 * s) :
    mac.Placed.new S places rows masks ⦃ P => Sited P n (3 * s) first ∧ ∀ a ∈ P.carried.val, a.val = U32.max ⦄ := by
  have le : ∀ r ≤ n, s * r ≤ n * s := fun r hr => by rw [mul_comm]; exact Nat.mul_le_mul_right s hr
  have rows_le : n ≤ n * s := Nat.le_mul_of_pos_right n pos
  have third : 3 * s / 3 = s := by omega
  unfold mac.Placed.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => nats x.1.val = (List.range (n + 1)).map (s * ·) ∧ x.2.val = s * n) ?_ ?_
  · unfold mac.Placed.new_loop
    refine index_loop _ (fun r (x : alloc.vec.Vec U32 × Usize) => nats x.1.val = (List.range (r + 1)).map (s * ·) ∧
      x.2.val = s * r) _ _ _ _ (by simp) ⟨by simp [alloc.slice.Slice.into_vec, nats], rfl⟩ ?_ ?_
    · rintro r it it' ⟨st, a⟩ hr e ⟨h1, h2⟩
      rw [hn] at hr
      dsimp only at h1 h2
      have nx := le (r + 1) hr
      have sx : s * (r.val + 1) = s * r.val + s := by ring
      simp only [mac.Placed.new_loop.body, e, bind_tc_ok]
      refine spec_bind (nats_vec_at hp (by omega)) fun v hv => ?_
      refine spec_bind (to_usize v) fun v' hv' => ?_
      refine spec_bind (stacks_masks_at h (by omega)) fun c hc => ?_
      refine spec_bind (ceil_is hc (by decide)) fun d hd => ?_
      refine spec_bind (add_is (n := s * (r + 1)) (by omega) (by omega)) fun a' ha' => ?_
      refine spec_bind (to_u32 (by omega)) fun b hb => ?_
      refine spec_bind (push_is st b (by rw [nats_len h1]; omega)) fun st' hs => (spec_ok _).2 ⟨_, rfl, ?_, ha'⟩
      exact hs ▸ nats_push h1 (hb.trans ha')
    · rintro it it' ⟨st, a⟩ e hx
      simp only [mac.Placed.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ hx⟩
  · rintro ⟨st, a⟩ ⟨h1, h2⟩
    have e : a = places.len := UScalar.eq_of_val_eq (by rw [h2, mul_comm]; simpa using (nats_len hp).symm)
    subst e
    refine spec_bind (assert_ok rfl) fun _ _ => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun links hl => ?_
    have three : n * (3 * s) = 3 * (n * s) := by ring
    refine spec_bind (mul_is (n := n * (3 * s)) (by rw [hn, hm]) (by omega)) fun b hb => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun carried hc => ?_
    refine spec_bind (of_eq (stacks_clone S)) fun S' e => ?_
    subst e
    refine (spec_ok _).2 ⟨⟨h, hn, hm, third.symm ▸ h1, third.symm ▸ hp, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [hl.1, third]; simpa using nats_len hp
    · rw [hc.1]; simpa using hb
    · rw [hc.1] at hx; rw [List.eq_of_mem_replicate hx]; unfold mac.NONE; exact max32
end

section Rows
variable [Ext] {P : mac.Placed} {n s first : ℕ} (h : Sited P n (3 * s) first) (top : first + n * s ≤ 98304) {r i l : Usize}
  (hr : r.val < n) (hi : i.val < 3 * s)
include h top hr hi
theorem row_room : s * r.val + s ≤ n * s := by
  have := Nat.mul_le_mul_left s (show r.val + 1 ≤ n from hr)
  rw [Nat.mul_comm n]; rw [Nat.mul_succ] at this; exact this
theorem width_spec : P.width r ⦃ x => x.val = 3 ⦄ := by
  have third : 3 * s / 3 = s := by omega
  have st := h.starts; have pl := h.places; rw [third] at st pl
  have := row_room h top hr hi
  unfold mac.Placed.width
  refine spec_bind (nats_vec_at st (by omega)) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
  refine spec_bind (nats_vec_at pl (by omega)) fun b hb => spec_bind (to_usize b) fun b' hb' => ?_
  exact stacks_masks_at h.stacked (by omega)
theorem place_spec : P.place r i ⦃ v => v.val = first + s * r + i / 3 ⦄ := by
  have third : 3 * s / 3 = s := by omega
  have st := h.starts; have pl := h.places; rw [third] at st pl
  have := row_room h top hr hi
  unfold mac.Placed.place mac.Placed.slot
  simp only [bind_assoc]
  refine spec_bind (nats_vec_at st (by omega)) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
  refine spec_bind (width_spec h top hr hi) fun x hx => spec_bind (div_is hx (by decide)) fun y hy => ?_
  refine spec_bind (add_is (n := s * r + i / 3) (by omega) (by omega)) fun z hz => ?_
  refine spec_bind (nats_vec_at pl (by omega)) fun b hb => (spec_ok _).2 ?_
  rw [Prog.castSize]; omega
theorem mask_spec : P.mask r i ⦃ a => a.val = stack (first + s * r + i / 3) (3 + i % 3) ⦄ := by
  have := row_room h top hr hi
  unfold mac.Placed.mask
  refine spec_bind (place_spec h top hr hi) fun a ha => spec_bind (width_spec h top hr hi) fun x hx => ?_
  refine spec_bind (rem_is hx (by decide)) fun y hy => spec_bind (stacks_mask h.stacked (by omega) (by omega)) fun z hz => ?_
  rw [ha, hy] at hz
  exact spec_mono (Prog.slot_spec (by rw [hz]; unfold stack; omega)) fun t ht => ht.trans hz
theorem key_beside_spec (hl : l.val < 3) : P.key_beside r i l ⦃ a => a.val = stack (first + s * r + i / 3) l ⦄ := by
  have := row_room h top hr hi
  unfold mac.Placed.key_beside
  refine spec_bind (place_spec h top hr hi) fun a ha => spec_bind (stacks_key h.stacked (by omega) (by omega)) fun z hz => ?_
  rw [ha] at hz
  exact spec_mono (Prog.slot_spec (by rw [hz]; unfold stack; omega)) fun t ht => ht.trans hz
end Rows

/-- The slots that the first m masks of the stacks take, with the keys of their places. -/
def Rowed (m a : ℕ) : Prop := a / 16384 % 6 < 3 ∧ 3 * (16384 * (a / 16384 / 6) + a % 16384) < m ∨
  3 ≤ a / 16384 % 6 ∧ 3 * (16384 * (a / 16384 / 6) + a % 16384) + (a / 16384 % 6 - 3) < m
/-- The first l keys of place v. -/
def Keyed (v l a : ℕ) : Prop := a % 16384 = v % 16384 ∧ 6 * (v / 16384) ≤ a / 16384 ∧ a / 16384 < 6 * (v / 16384) + l
theorem eq_stack {x v j : ℕ} (hj : j < 6) : x = stack v j ↔ 16384 * (x / 16384 / 6) + x % 16384 = v ∧ x / 16384 % 6 = j := by
  unfold stack
  constructor
  · rintro rfl; omega
  · rintro ⟨rfl, rfl⟩; omega
section Take
variable [Ext] {P : mac.Placed} {n s first : ℕ} (h : Sited P n (3 * s) first) (top : first + n * s ≤ 98304) {r i : Usize}
  (hr : r.val < n) {t : placement.Taken}
include h top hr
theorem take_keys (hi : i.val < 3 * s) {N : ℕ → Prop} (ht : Tk t N)
    (body : Span × placement.Taken → Result (ControlFlow (Span × placement.Taken) placement.Taken))
    (hb : ∀ it t, body (it, t) = placement.take_rows_loop0_loop0_loop0.body P r i it t)
    (new : ∀ a, Keyed (first + s * r + i / 3) 3 a → ¬ N a) :
    loop body (⟨0#usize, mac.KEYS⟩, t) ⦃ t' => Tk t' fun x => N x ∨ Keyed (first + s * r + i / 3) 3 x ⦄ := by
  have := row_room h top hr hi
  refine index_loop _ (fun l t' => Tk t' fun x => N x ∨ Keyed (first + s * r + i / 3) l x) _ _ _ _ (by simp)
    (ht.congr fun a => (or_iff_left (by unfold Keyed; simp)).symm) ?_ ?_
  · intro l it it' u hl e hu
    rw [keys_val] at hl
    simp only [hb, placement.take_rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (key_beside_spec h top hr hi hl) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
    rw [ha] at ha'
    have top' : first + s * r.val + i.val / 3 < 98304 := by omega
    generalize first + s * r.val + i.val / 3 = v at *
    refine spec_bind (take_spec hu ?_ (by rw [ha']; unfold stack; omega)) fun u' hu' => (spec_ok _).2 ⟨_, rfl, hu'.congr fun x => ?_⟩
    · rw [ha']
      rintro (c | c)
      · exact new _ (by unfold Keyed stack; omega) c
      · unfold Keyed stack at c; omega
    · rw [ha', or_assoc]; refine or_congr_right ?_
      unfold Keyed stack; omega
  · intro it it' u e hu
    simp only [hb, placement.take_rows_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, keys_val ▸ hu⟩
theorem take_row {m : Usize} (hm : m.val = 3 * s) (ht : Tk t (Rowed (3 * (first + s * r)))) :
    placement.take_rows_loop0_loop0 ⟨0#usize, m⟩ t P r ⦃ t' => Tk t' (Rowed (3 * (first + s * r + s))) ⦄ := by
  unfold placement.take_rows_loop0_loop0
  refine index_loop _ (fun i t' => Tk t' (Rowed (3 * (first + s * r) + i))) _ _ _ _ (by simp) ht ?_ ?_
  · intro i it it' u hi e hu
    rw [hm] at hi
    have := row_room h top hr hi
    simp only [placement.take_rows_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (mask_spec h top hr hi) fun a ha => spec_bind (to_usize a) fun a' ha' => ?_
    rw [ha] at ha'
    refine spec_bind (take_spec hu (by rw [ha']; unfold Rowed stack; omega) (by rw [ha']; unfold stack; omega)) fun u' hu' => ?_
    rw [ha'] at hu'
    have keys (z : i.val % 3 = 0) (body : Span × placement.Taken → Result (ControlFlow (Span × placement.Taken) placement.Taken)) (hb : ∀ it t, body (it, t) = placement.take_rows_loop0_loop0_loop0.body P r i it t) :
        loop body (⟨0#usize, mac.KEYS⟩, u') ⦃ t' => Tk t' (Rowed (3 * (first + s * r) + (i + 1))) ⦄ :=
      spec_mono (take_keys h top hr hi hu' body hb fun a => by unfold Keyed Rowed stack; omega) fun v hv =>
        hv.congr fun a => by unfold Keyed Rowed stack; omega
    refine ite_spec (fun z => ?_) fun z => ?_
    · exact spec_bind (keys (by rw [z]; simp) _ fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
    have pos : 0 < i.val := by have : i.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e); omega
    refine spec_bind (place_spec h top hr hi) fun p hp => ?_
    refine spec_bind (sub_is (n := i - 1) (by simp; omega)) fun i' hi' => ?_
    refine spec_bind (place_spec h top hr (by omega)) fun p' hp' => ?_
    have same : p = p' ↔ i.val % 3 ≠ 0 := by rw [UScalar.eq_equiv, hp, hp', hi']; omega
    refine ite_spec (fun z => ?_) fun z => ?_
    · have z : i.val % 3 = 0 := by by_contra y; simp [same.2 y] at z
      exact spec_bind (keys z _ fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨_, rfl, hv⟩
    · have z : i.val % 3 ≠ 0 := same.1 (UScalar.eq_of_val_eq (by simpa using z))
      exact (spec_ok _).2 ⟨_, rfl, hu'.congr fun x => by
        rw [eq_stack (by omega)]; unfold Rowed
        have six : x / 16384 % 6 < 6 := by omega
        generalize 16384 * (x / 16384 / 6) + x % 16384 = v, x / 16384 % 6 = j at six ⊢
        clear * - z six; omega⟩
  · intro it it' u e hu
    simp only [placement.take_rows_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hm] at hu; rwa [mul_add 3 _ s]⟩
omit hr in
theorem take_rows_spec (ht : Tk t (Rowed (3 * first))) :
    placement.take_rows t P ⦃ t' => Tk t' (Rowed (3 * (first + s * n))) ⦄ := by
  unfold placement.take_rows mac.Placed.impl.rows placement.take_rows_loop0
  rw [bind_tc_ok]
  refine index_loop _ (fun r t' => Tk t' (Rowed (3 * (first + s * r)))) _ _ _ _ (by simp) ht ?_ ?_
  · intro r it it' u hr e hu
    rw [h.rows] at hr
    simp only [placement.take_rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (of_eq (a := P.masks) rfl) fun m hm => ?_
    exact spec_bind (take_row h top hr (hm ▸ h.masks) hu) fun v hv => (spec_ok _).2 ⟨_, rfl, by rwa [mul_add s, mul_one, ← add_assoc]⟩
  · intro it it' u e hu
    simp only [placement.take_rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.rows ▸ hu⟩
end Take
end Refine.GraupelKeygen.Program.Place
