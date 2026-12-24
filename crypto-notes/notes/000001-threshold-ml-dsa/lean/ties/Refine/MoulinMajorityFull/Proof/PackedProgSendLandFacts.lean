import Refine.MoulinMajorityFull.Proof.PackedProgSendBoard
open Common MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog}

theorem aloft_unpack {c : moulin_majority_full.packed.program.Packed} (h : Aloft c t seat keeps V vq cov γ n mw ms) :
    ∃ c0 ms0, Is c0 t seat keeps V vq cov γ n mw ms0 ∧ Boardable c0 t seat V γ n mw ∧ n ≤ 11 ∧ Keeps ms0 ms ∧
      Prog.Is c.summed ms ∧ ms.Fine (ptsS t V) ∧
      c = { c0 with next := c.next, zeros := c.zeros, in_transit := c.in_transit, summed := c.summed } ∧
      flat (c.in_transit.val.map (·.2.1)) = opensIn t (γ 3) n ∧ (∀ x ∈ c.in_transit.val, 0 < x.2.1.covers.val.length) ∧
      c.in_transit.val.length = c0.wide.claims.val.length - c0.wide.received.val ∧
      c.in_transit.val.map (·.1.val) = (placed (placesTo t n) (c.in_transit.val.map (·.2.1))).map (·.1) ∧
      (∀ p ∈ placed (placesTo t n) (c.in_transit.val.map (·.2.1)), p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
        ∃ e ∈ c0.named.val.drop c0.next.val, e.1.val = p.1 ∧ e.2.1 = p.2) ∧
      (∀ x ∈ c.in_transit.val, EndsOk x.2.1.kind x.2.2) ∧
      c.next.val ≤ c0.named.val.length ∧
      (∀ i, c0.next.val ≤ i → i < c.next.val → ∀ e, c0.named.val[i]? = some e → e.1.val < placesTo t n + openedIn t n) ∧
      (∀ i, c.next.val ≤ i → ∀ e, c0.named.val[i]? = some e → placesTo t n + openedIn t n ≤ e.1.val) ∧
      c.zeros.val = start t (max (n + 1) 4) ∧
      (c0.named.val.take c.next.val).drop c0.next.val =
        c.in_transit.val.filter (fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) ∧
      c.in_transit.val.map (·.2.1.covers.val.length) = (waitRecs c0.wide).map (·.len.val) := by
  obtain ⟨c0, r, c1, ms0, hI0, hB0, hn, hbd, hc, hsIs, hsF, hKp⟩ := h
  obtain ⟨r', e', b1, b2, b3, -, -, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := spec_imp_exists (board_run hI0 hB0 hn)
  rw [hbd] at e'
  have er : (r, c1) = r' := by simpa using e'
  subst er
  have hfl : c.in_transit = c1.in_transit := by rw [hc]
  have hnx : c.next = c1.next := by rw [hc]
  have hzs : c.zeros = c1.zeros := by rw [hc]
  simp only at b1 b2 b3 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16
  rw [← b8] at b1 b2 b3 b7 b9 b16
  refine ⟨c0, ms0, hI0, hB0, hn, hKp, hsIs, hsF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc]; conv_lhs => rw [b6]
  all_goals (try rw [hfl]) <;> (try rw [hnx]) <;> (try rw [hzs])
  exacts [b1, fun x hx => b2 _ (List.mem_map_of_mem hx), by simpa using b3, b7, b9, b10, b11, b12, b13, b14, b15, by simpa [Function.comp_def] using b16]
end Refine.MoulinMajorityFull.Packed
