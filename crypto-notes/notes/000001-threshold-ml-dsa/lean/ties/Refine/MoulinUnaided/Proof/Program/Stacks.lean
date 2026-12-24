import Refine.MoulinUnaided.Proof.Program.Small
/-! # src/mac.rs: stacks, and the placing of a set of rows -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Pl
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout _root_.MoulinUnaided.Proof.Placing
open _root_.MoulinUnaided.Box (Trit Tn)
variable {k : Kind} {S : mac.Stacks}

theorem stacks_new (hk : k.Valid) {m : Slice Usize} (hm : nats m.val = (List.range k.stacks).map k.width) :
    mac.Stacks.new m ⦃ S => StacksAre k S ⦄ := by
  have z := sizes hk
  unfold mac.Stacks.new
  refine spec_bind (Pₘ := fun f => nats f.val = (List.range k.stacks).map k.first) ?_ fun f hf => ?_
  · unfold mac.Stacks.new_loop
    have hl : m.len.val = k.stacks := by simpa using nats_len hm
    refine index_loop _ (fun i (x : alloc.vec.Vec Usize × Usize) => nats x.1.val = (List.range i).map k.first ∧ x.2.val = k.first i)
      _ _ _ _ (by simp) ⟨rfl, by simp [Kind.first]⟩ ?_ ?_
    · rintro i it it' ⟨f, a⟩ hi e ⟨h1, h2⟩
      rw [hl] at hi
      have := first_le hk hi
      simp only [mac.Stacks.new_loop.body, e, bind_tc_ok]
      refine spec_bind (push_is f a (by rw [nats_len h1]; omega)) fun f' hf' => ?_
      refine spec_bind (nats_slice_at hm hi) fun w hw => ?_
      refine spec_bind (add_is (n := 3 + k.width i) (by rw [keys_val, hw]) (by omega)) fun b hb => ?_
      refine spec_bind (add_is (n := k.first (i + 1)) (by rw [hb, first_succ]; exact congrArg (· + _) h2) (by rw [first_succ]; omega))
        fun c hc => (spec_ok _).2 ⟨_, rfl, hf' ▸ nats_push h1 h2, hc⟩
    · rintro it it' ⟨f, a⟩ e ⟨h1, -⟩
      simp only [mac.Stacks.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hl ▸ h1⟩
  · refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize m fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨hf, ?_⟩
    rw [hv] at hm; exact hm
theorem stacks_count (h : StacksAre k S) : mac.Stacks.count S ⦃ n => n.val = k.stacks ⦄ :=
  (spec_ok _).2 (by simpa using nats_len h.first)
theorem stacks_first (h : StacksAre k S) {s : Usize} (hs : s.val < k.stacks) : mac.Stacks.impl.first S s ⦃ a => a.val = k.first s ⦄ :=
  nats_vec_at h.first hs
theorem stacks_ciphertexts (hk : k.Valid) (h : StacksAre k S) : mac.Stacks.ciphertexts S ⦃ a => a.val = k.copies ⦄ := by
  have z := sizes hk
  have := first_le hk (s := k.stacks - 1) (by omega)
  have e : k.copies = k.first (k.stacks - 1) + (3 + k.width (k.stacks - 1)) := by
    rw [← first_succ, show k.stacks - 1 + 1 = k.stacks by omega]; rfl
  unfold mac.Stacks.ciphertexts
  refine spec_bind (stacks_count h) fun n hn => ?_
  refine spec_bind (sub_is (n := k.stacks - 1) (by simp; omega)) fun l hl => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := k.first l + 3) (by rw [keys_val, ha]) (by rw [hl]; omega)) fun b hb => ?_
  refine spec_bind (nats_vec_at h.masks (by omega)) fun c hc => ?_
  exact add_is (by rw [hb, hc, hl]; omega) (by omega)
theorem stacks_masks_at (h : StacksAre k S) {v : Usize} (hv : v.val / 16384 < k.stacks) :
    mac.Stacks.masks_at S v ⦃ a => a.val = k.width (v.val / 16384) ⦄ := by
  unfold mac.Stacks.masks_at
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  exact hs ▸ nats_vec_at h.masks (hs ▸ hv)
theorem stacks_key (hk : k.Valid) (h : StacksAre k S) {v l : Usize} (hv : v.val / 16384 < k.stacks) (hl : l.val ≤ 6) :
    mac.Stacks.key S v l ⦃ a => a.val = k.atPlace v l ⦄ := by
  have z := sizes hk
  have := first_le hk hv
  unfold mac.Stacks.key Kind.atPlace
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (hs ▸ hv)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := k.first (v / 16384) + l) (by rw [ha]) (by omega)) fun b hb => ?_
  refine spec_bind (mul_is (n := 16384 * (k.first (v / 16384) + l)) (by rw [hb, slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
theorem stacks_mask (hk : k.Valid) (h : StacksAre k S) {v g : Usize} (hv : v.val / 16384 < k.stacks) (hg : g.val ≤ 3) :
    mac.Stacks.mask S v g ⦃ a => a.val = k.atPlace v (3 + g) ⦄ := by
  have z := sizes hk
  have := first_le hk hv
  unfold mac.Stacks.mask Kind.atPlace
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (hs ▸ hv)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := k.first (v / 16384) + 3) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
  refine spec_bind (add_is (n := k.first (v / 16384) + (3 + g)) (by rw [hb]; omega) (by omega)) fun b' hb' => ?_
  refine spec_bind (mul_is (n := 16384 * (k.first (v / 16384) + (3 + g))) (by rw [hb', slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
/-- The pairs of keys and masks of the stacks below n. -/
def rowPairs (k : Kind) (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun s => (List.range (k.width s)).flatMap fun j =>
  (List.range 3).map fun l => (k.first s + l, k.first s + 3 + j)
theorem three_each {α : Type} (f : ℕ → ℕ → α) (w : ℕ) : ((List.range w).flatMap fun j => (List.range 3).map fun l => f j l) =
    (List.range (w * 3)).map fun g => f (g / 3) (g % 3) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ (n := w), List.flatMap_append, ih, show (w + 1) * 3 = w * 3 + 1 + 1 + 1 by ring]
    simp only [List.range_succ, List.map_append, List.flatMap_cons, List.flatMap_nil, List.range_zero, List.map_cons, List.map_nil,
      List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
    rw [show w * 3 / 3 = w by omega, show (w * 3 + 1) / 3 = w by omega, show (w * 3 + 1 + 1) / 3 = w by omega,
      show w * 3 % 3 = 0 by omega, show (w * 3 + 1) % 3 = 1 by omega, show (w * 3 + 1 + 1) % 3 = 2 by omega]
theorem stacks_pairs (hk : k.Valid) (h : StacksAre k S) : mac.Stacks.pairs S ⦃ p => twos p.val = rowPairs k k.stacks ⦄ := by
  have z := sizes hk
  unfold mac.Stacks.pairs
  refine spec_bind (stacks_count h) fun n hn => ?_
  unfold mac.Stacks.pairs_loop0
  refine index_loop _ (fun s (p : alloc.vec.Vec _) => twos p.val = rowPairs k s ∧ p.val.length ≤ 9 * s) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro s it it' p hs e ⟨h1, h2⟩
    rw [hn] at hs
    have w := width_le k s; have := first_le hk hs
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at h.masks hs) fun a ha => ?_
    refine spec_bind (mul_is (n := k.width s * 3) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
    refine spec_bind (Pₘ := fun p' => twos p'.val = rowPairs k (s + 1) ∧ p'.val.length ≤ 9 * (s + 1)) ?_
      fun p' hp' => (spec_ok _).2 ⟨_, rfl, hp'⟩
    unfold mac.Stacks.pairs_loop0_loop0
    refine index_loop _ (fun g (q : alloc.vec.Vec _) => twos q.val = rowPairs k s ++
      ((List.range g).map fun g => (k.first s + g % 3, k.first s + 3 + g / 3)) ∧ q.val.length ≤ 9 * s + g)
      _ _ _ _ (by simp) ⟨by simpa using h1, by simpa using h2⟩ ?_ ?_
    · rintro g it it' q hg e ⟨q1, q2⟩
      rw [hb] at hg
      simp only [mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (nats_vec_at h.first hs) fun x hx => ?_
      refine spec_bind (rem_is keys_val (by decide)) fun y hy => ?_
      refine spec_bind (add_is (n := k.first s + g % 3) (by rw [hx, hy]) (by omega)) fun u hu => ?_
      refine spec_bind (nats_vec_at h.first hs) fun x' hx' => ?_
      refine spec_bind (add_is (n := k.first s + 3) (by rw [hx', keys_val]) (by omega)) fun y' hy' => ?_
      refine spec_bind (div_is keys_val (by decide)) fun d hd => ?_
      refine spec_bind (add_is (n := k.first s + 3 + g / 3) (by rw [hy', hd]) (by omega)) fun v hv => ?_
      refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hq']; simp; omega⟩
      rw [hq', twos_push _ (a := u) (b := v) rfl, q1, hu, hv, List.range_succ, List.map_append, List.append_assoc]; rfl
    · rintro it it' q e ⟨q1, q2⟩
      simp only [mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [q1, hb, rowPairs, rowPairs, List.range_succ (n := s), List.flatMap_append, List.flatMap_singleton,
        three_each fun j l => (k.first s + l, k.first s + 3 + j)]
  · rintro it it' p e ⟨h1, -⟩
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h1⟩
theorem stacks_clone (S : mac.Stacks) : mac.Stacks.Insts.CoreCloneClone.clone S = ok S := by
  unfold mac.Stacks.Insts.CoreCloneClone.clone
  rw [clone_vec (fun _ => rfl), bind_tc_ok, clone_vec (fun _ => rfl), bind_tc_ok]

theorem span_facts {w : ℕ} (hw : 0 < w) : 0 < span k w ∧ span k w ≤ w ∧ ∀ u, u < span k w ↔ k.c * u < w := by
  unfold span; rcases c_cases k with h | h <;> rw [h] <;> refine ⟨by omega, by omega, fun u => by omega⟩
/-- A row's first place lies in a stack that gives the row span places. -/
theorem row_width (hk : k.Valid) {r : RowId} (hr : r.Uses k) : k.rowAt r 0 / 16384 < k.stacks ∧
    (r.size + k.width (k.rowAt r 0 / 16384) - 1) / k.width (k.rowAt r 0 / 16384) = span k r.size := by
  have pos : 0 < r.size := by cases r <;> simp [RowId.size]
  refine ⟨(row_lane hk hr (j := 0) (by omega) ⟨by omega, fun _ => by omega⟩).1, ?_⟩
  have f := row_facts hk hr (u := 0) (by omega)
  have key : r.size = 1 ∨ k.rowAt r 0 / 16384 ≤ k.full := by
    cases g : gapNo k r 0 with
    | none => rw [g] at f; exact .inr f.2
    | some w => rw [g] at f; exact f.2.2.imp id fun h => f.2.1 ▸ (gap_facts hk w).2.2.1.2 h
  have c := c_cases k
  unfold span
  rcases key with h | h
  · rcases width_cases (k := k) (k.rowAt r 0 / 16384) with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e, h] <;> rcases c with c | c <;> simp [c]
  · rw [((width_cases _).resolve_right (by omega)).2]
theorem placed_new (hk : k.Valid) (h : StacksAre k S) {n w : ℕ} {ρ : ℕ → RowId} (uses : ∀ r < n, (ρ r).Uses k ∧ (ρ r).size = w)
    (apart : ∀ r < n, ∀ r' < n, ρ r = ρ r' → r = r') (hw : 0 < w) (small : n * w < 2 ^ 20) {places : alloc.vec.Vec U32}
    (hp : nats places.val = (List.range (n * span k w)).map fun i => k.rowAt (ρ (i / span k w)) (i % span k w))
    {rows masks : Usize} (hn : rows.val = n) (hm : masks.val = w) :
    mac.Placed.new S places rows masks ⦃ P => Sited k P n w ρ ∧ ∀ a ∈ P.carried.val, a.val = U32.max ⦄ := by
  obtain ⟨s0, s1, -⟩ := span_facts (k := k) hw
  have le : ∀ r ≤ n, span k w * r ≤ n * w := fun r hr => by rw [mul_comm]; exact Nat.mul_le_mul hr s1
  have rows_le : n ≤ n * w := Nat.le_mul_of_pos_right n hw
  unfold mac.Placed.new
  simp only [lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun x => nats x.1.val = (List.range (n + 1)).map (span k w * ·) ∧ x.2.val = span k w * n) ?_ ?_
  · unfold mac.Placed.new_loop
    refine index_loop _ (fun r (x : alloc.vec.Vec U32 × Usize) => nats x.1.val = (List.range (r + 1)).map (span k w * ·) ∧
      x.2.val = span k w * r) _ _ _ _ (by simp) ⟨by simp [alloc.slice.Slice.into_vec, nats], rfl⟩ ?_ ?_
    · rintro r it it' ⟨st, a⟩ hr e ⟨h1, h2⟩
      rw [hn] at hr
      dsimp only at h1 h2
      have lt : a.val < n * span k w := by rw [h2, mul_comm n]; exact Nat.mul_lt_mul_of_pos_left hr s0
      have nx := le (r + 1) hr
      obtain ⟨w1, w2⟩ := row_width hk (uses r hr).1
      simp only [mac.Placed.new_loop.body, e, bind_tc_ok]
      refine spec_bind (nats_vec_at hp lt) fun v hv => ?_
      rw [h2, Nat.mul_div_cancel_left _ s0, Nat.mul_mod_right] at hv
      refine spec_bind (to_usize v) fun v' hv' => ?_
      rw [hv] at hv'
      refine spec_bind (stacks_masks_at h (hv' ▸ w1)) fun c hc => ?_
      rw [hv'] at hc
      refine spec_bind (ceil_is hc (width_le k _).1) fun d hd => ?_
      rw [hm, ← (uses r hr).2, w2, (uses r hr).2] at hd
      refine spec_bind (add_is (n := span k w * (r + 1)) (by rw [h2, hd]; ring) (by omega)) fun a' ha' => ?_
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
    refine spec_bind (mul_is (n := n * w) (by rw [hn, hm]) (by omega)) fun b hb => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun carried hc => ?_
    refine spec_bind (of_eq (stacks_clone S)) fun S' e => ?_
    subst e
    refine (spec_ok _).2 ⟨⟨h, hn, hm, uses, apart, h1, hp, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [hl.1]; simpa using nats_len hp
    · rw [hc.1]; simpa using hb
    · rw [hc.1] at hx; rw [List.eq_of_mem_replicate hx]; unfold mac.NONE; exact max32
end Refine.MoulinUnaided.Prog.Pl
