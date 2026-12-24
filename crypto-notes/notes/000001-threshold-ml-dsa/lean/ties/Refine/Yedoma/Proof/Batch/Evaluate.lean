import Refine.Yedoma.Proof.Batch.Loops
import Rust.YedomaEngine.Funs.Batch
/-! # The points of a polynomial in the digits -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points

theorem evaluate_facts {a w n l} (h : evaluate a w n = some l) : Residues 1021 n l := by
  obtain ⟨-, rfl⟩ := given_eq.1 h
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ (by decide)
theorem add_times_spec (row points : Slice U32) (w : U32) (len : row.val.length ≤ points.val.length)
    (h : ∀ l < row.val.length, (nats row.val)[l]! + (nats points.val)[l]! * w.val < 2 ^ 32) :
    batch.add_times row points w ⦃ r => nats r.val = (List.range row.val.length).map fun l =>
      (nats row.val)[l]! + (nats points.val)[l]! * w.val ⦄ := by
  unfold batch.add_times batch.add_times_loop
  refine set_loop (·.val) _ _ _ row ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.add_times_loop.body, e]
  intro i it it' y hi hi' e hy
  have := h _ hi
  rw [nats_get _ _ hi, nats_get _ _ (by omega)] at this ⊢
  simp only [batch.add_times_loop.body, e, lift, bind_tc_ok]
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨s, hs⟩
  refine ⟨_, rfl, core.num.U32.wrapping_add u (core.num.U32.wrapping_mul v w), by simp [hs], ?_⟩
  rw [← hy, ← hu, ← hv] at this ⊢
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Mldsa.size32]
  omega
/-- The calls on the run give the points of the powers. -/
theorem evaluate_spec [X : Engine] {all l} (S : OnShort) (run : X.Run) (powers : Slice seed_engine.program.Wire) (weights row : Slice U32)
    (hp : List.Forall₂ (fun w v => ∃ s, X.run_residues run w = ok s ∧ nats s.val = v) powers.val all)
    (h : evaluate all (nats weights.val) row.val.length = some l) : batch.evaluate run powers weights row ⦃ r => nats r.val = l ⦄ := by
  obtain ⟨⟨h1, h2, h3, h4⟩, rfl⟩ := given_eq.1 h
  simp only [nats_length] at h1 h2
  have la := hp.length_eq
  have big := usize_big
  have hw : ∀ i < weights.val.length, (nats weights.val)[i]! < 1021 := fun i hi => by rw [nats_get _ _ hi]; exact under_nats h3 _ _
  set g : ℕ → ℕ → ℕ := fun k l => (nats weights.val)[0]! + ∑ i ∈ Finset.range k, (all[i]!)[l]! * (nats weights.val)[i + 1]! with hg
  have term : ∀ i < all.length, ∀ l < row.val.length, (all[i]!)[l]! * (nats weights.val)[i + 1]! ≤ 1021 * 1021 := fun i hi l hl => by
    obtain ⟨a, b⟩ := h4 all[i] (List.getElem_mem hi)
    rw [getElem!_pos all i hi, getElem!_pos all[i] l (by omega)]
    exact Nat.mul_le_mul (b _ (List.getElem_mem _)).le (hw _ (by omega)).le
  have bound : ∀ k ≤ all.length, ∀ l < row.val.length, g k l < 2 ^ 32 := fun k hk l hl => by
    have := Finset.sum_le_card_nsmul (Finset.range k) (fun i => (all[i]!)[l]! * (nats weights.val)[i + 1]!) (1021 * 1021)
      fun i hi => term i (by simp at hi; omega) l hl
    have := hw 0 (by omega)
    simp only [Finset.card_range, smul_eq_mul, hg] at *
    omega
  unfold batch.evaluate batch.evaluate_loop0 batch.evaluate_loop1 batch.evaluate_loop2
  refine spec_bind (set_loop (·.val) _ (g 0) _ row (by simp) ?_ fun it it' y e => by simp [batch.evaluate_loop0.body, e]) fun r1 e1 => ?_
  · intro i it it' y hi hi' e _
    simp only [batch.evaluate_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨s, hs⟩
    exact ⟨_, rfl, u, by simp [hs], by simp [hg, hu, nats, show 0 < weights.val.length by omega]⟩
  refine spec_bind (index_loop _ (fun k (y : Slice U32) => nats y.val = (List.range row.val.length).map (g k))
    (fun y => nats y.val = (List.range row.val.length).map (g all.length)) _ _ _ (by simp) e1 ?_ ?_) fun r2 e2 => ?_
  · intro i it it' y hi e hy
    have hi : i.val < powers.val.length := by simpa using hi
    have ly : y.val.length = row.val.length := by simpa using congrArg List.length hy
    obtain ⟨s, hs, hs'⟩ := List.Forall₂.get hp hi (by omega)
    have hs' : nats s.val = all[i.val]! := by rw [hs', getElem!_pos]; rfl
    simp only [batch.evaluate_loop1.body, e, bind_tc_ok]
    step as ⟨w, hw'⟩
    rw [show yedoma.seed_engine.run.Run.residues run w = ok s by rw [hw']; exact hs]
    simp only [bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨c, hc⟩
    have next : ∀ l < row.val.length, (nats y.val)[l]! + (nats s.val)[l]! * c.val = g (i.val + 1) l := fun l hl => by
      rw [hy, hs', hc, ← nats_get, hj]
      simp [hg, hl, Finset.sum_range_succ, Nat.add_assoc]
    step with add_times_spec y s c (by
      have := (h4 _ (List.getElem_mem (show i.val < all.length by omega))).1
      rw [← getElem!_pos, ← hs', nats_length] at this; omega)
      (fun l hl => by rw [next l (by omega)]; exact bound _ (by omega) l (by omega)) as ⟨z, hz⟩
    exact ⟨_, rfl, by rw [hz, ly]; exact List.map_congr_left fun l hl => next l (List.mem_range.1 hl)⟩
  · intro it it' y e hy
    simp only [batch.evaluate_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [la] using hy⟩
  have l2 : r2.val.length = row.val.length := by simpa using congrArg List.length e2
  rw [← l2]
  refine set_loop (·.val) _ _ _ r2 ?len ?_ ?last
  case len => simp
  case last => exact fun it it' y e => by simp [batch.evaluate_loop2.body, e]
  intro i it it' y hi hi' e hy
  simp only [batch.evaluate_loop2.body, e, bind_tc_ok]
  step as ⟨u, hu⟩
  step with S.1 u as ⟨v, hv⟩
  step as ⟨s, hs⟩
  refine ⟨_, rfl, v, by simp [hs], ?_⟩
  rw [hv, hu, hy, ← nats_get, e2]
  simp [hg, show i.val < row.val.length by omega]

end Refine.Yedoma.Proof.Batch
