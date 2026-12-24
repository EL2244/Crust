import Refine.GlazeEngine.Proof.Defs
import Refine.MoulinUnaided.Proof.Program.Stacks
/-! # Stacks of three masks -/
noncomputable section
namespace Refine.GlazeEngine.Prog.Site
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc Classical
open Refine.MoulinUnaided.Prog.Pl
variable {S : mac.Stacks} {n : ℕ}

theorem keys_val : mac.KEYS.val = 3 := by unfold mac.KEYS; rfl
structure StacksAre (n : ℕ) (S : mac.Stacks) : Prop where
  few : n ≤ 352
  first : nats S.first.val = (List.range n).map (6 * ·)
  masks : nats S.masks.val = (List.range n).map fun _ => 3
theorem stacks_new (few : n ≤ 352) {m : Slice Usize} (hm : nats m.val = (List.range n).map fun _ => 3) :
    mac.Stacks.new m ⦃ S => StacksAre n S ⦄ := by
  unfold mac.Stacks.new
  refine spec_bind (Pₘ := fun f => nats f.val = (List.range n).map (6 * ·)) ?_ fun f hf => ?_
  · unfold mac.Stacks.new_loop
    have hl : m.len.val = n := by simpa using nats_len hm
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
  · refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize m fun _ _ => rfl) fun v hv => (spec_ok _).2 ⟨few, hf, ?_⟩
    rw [hv] at hm; exact hm
/-- The pairs of keys and masks of the stacks below n. -/
def rowPairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun s => (List.range 9).map fun g => (6 * s + g % 3, 6 * s + (3 + g / 3))
variable (h : StacksAre n S)
include h
theorem stacks_count : mac.Stacks.count S ⦃ c => c.val = n ⦄ := (spec_ok _).2 (by simpa using nats_len h.first)
theorem stacks_ciphertexts (pos : 0 < n) : mac.Stacks.ciphertexts S ⦃ a => a.val = 6 * n ⦄ := by
  have := h.few
  unfold mac.Stacks.ciphertexts
  refine spec_bind (stacks_count h) fun c hc => ?_
  refine spec_bind (sub_is (n := n - 1) (by simp; omega)) fun l hl => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  refine spec_bind (add_is (n := 6 * (n - 1) + 3) (by rw [keys_val, ha, hl]) (by omega)) fun b hb => ?_
  refine spec_bind (nats_vec_at h.masks (by omega)) fun c hc => ?_
  exact add_is (by rw [hb, hc]; omega) (by omega)
theorem stacks_key {v l : Usize} (hv : v.val / 16384 < n) (hl : l.val < 6) :
    mac.Stacks.key S v l ⦃ a => a.val = 16384 * (6 * (v.val / 16384) + l.val) + v.val % 16384 ⦄ := by
  have := h.few
  unfold mac.Stacks.key
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := 6 * (v / 16384) + l) (by rw [ha]) (by omega)) fun b hb => ?_
  refine spec_bind (mul_is (n := 16384 * (6 * (v / 16384) + l)) (by rw [hb, slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
theorem stacks_mask {v g : Usize} (hv : v.val / 16384 < n) (hg : g.val < 3) :
    mac.Stacks.mask S v g ⦃ a => a.val = 16384 * (6 * (v.val / 16384) + (3 + g.val)) + v.val % 16384 ⦄ := by
  have := h.few
  unfold mac.Stacks.mask
  refine spec_bind (div_is slots_val (by decide)) fun s hs => ?_
  refine spec_bind (nats_vec_at h.first (by omega)) fun a ha => ?_
  rw [hs] at ha
  refine spec_bind (add_is (n := 6 * (v / 16384) + 3) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
  refine spec_bind (add_is (n := 6 * (v / 16384) + (3 + g)) (by rw [hb]; omega) (by omega)) fun b' hb' => ?_
  refine spec_bind (mul_is (n := 16384 * (6 * (v / 16384) + (3 + g))) (by rw [hb', slots_val]) (by omega)) fun c hc => ?_
  refine spec_bind (rem_is slots_val (by decide)) fun d hd => ?_
  exact add_is (by rw [hc, hd]) (by omega)
theorem stacks_pairs : mac.Stacks.pairs S ⦃ p => twos p.val = rowPairs n ⦄ := by
  have := h.few
  unfold mac.Stacks.pairs
  refine spec_bind (stacks_count h) fun c hn => ?_
  unfold mac.Stacks.pairs_loop0
  refine index_loop _ (fun s (p : alloc.vec.Vec _) => twos p.val = rowPairs s ∧ p.val.length ≤ 9 * s) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro s it it' p hs e ⟨h1, h2⟩
    rw [hn] at hs
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    refine spec_bind (nats_vec_at h.masks hs) fun a ha => ?_
    refine spec_bind (mul_is (n := 9) (by rw [ha, keys_val]) (by omega)) fun b hb => ?_
    refine spec_bind (Pₘ := fun p' => twos p'.val = rowPairs (s + 1) ∧ p'.val.length ≤ 9 * (s + 1)) ?_
      fun p' hp' => (spec_ok _).2 ⟨_, rfl, hp'⟩
    unfold mac.Stacks.pairs_loop0_loop0
    refine index_loop _ (fun g (q : alloc.vec.Vec _) => twos q.val = rowPairs s ++
      ((List.range g).map fun g => (6 * s.val + g % 3, 6 * s.val + (3 + g / 3))) ∧ q.val.length ≤ 9 * s + g)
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
      refine spec_bind (add_is (n := 6 * s + (3 + g / 3)) (by rw [hy', hd]; omega) (by omega)) fun v hv => ?_
      refine spec_bind (push_is q _ (by omega)) fun q' hq' => (spec_ok _).2 ⟨_, rfl, ?_, by rw [hq']; simp; omega⟩
      rw [hq', twos_push _ (a := u) (b := v) rfl, q1, hu, hv, List.range_succ (n := g), List.map_append, List.append_assoc]; rfl
    · rintro it it' q e ⟨q1, q2⟩
      simp only [mac.Stacks.pairs_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
      rw [q1, hb, rowPairs, rowPairs, List.range_succ (n := s), List.flatMap_append, List.flatMap_singleton]
  · rintro it it' p e ⟨h1, -⟩
    simp only [mac.Stacks.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h1⟩
end Refine.GlazeEngine.Prog.Site
