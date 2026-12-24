import LowerBounds.Votes.Proof.Cert.Uniform
/-! Many hits on open secrets are unlikely. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] {m : ℕ}
variable {W : World Ω Party S X Pub m}

omit [Fintype X] in
theorem start_fibre (θ : ℝ) (ω0 ω : Ω) :
    W.clo θ (W.cell ω) ω = W.clo θ (W.cell ω0) ω0 ↔ ω ∈ W.clo θ (W.cell ω0) ω0 := by
  constructor
  · intro h; rw [← h]; exact W.mem_clo (by simp [World.cell])
  · intro h
    have hD : W.pub ω = W.pub ω0 := by
      have := W.clo_subset (θ := θ) (W.cell ω0) ω0 h; simpa [World.cell] using this
    have hc : W.cell ω = W.cell ω0 := by ext u; simp [World.cell, hD]
    rw [hc]; exact W.clo_cell h

omit [Fintype X] in
theorem start_D {θ : ℝ} {ω0 ω : Ω} (h : ω ∈ W.clo θ (W.cell ω0) ω0) : W.pub ω = W.pub ω0 := by
  have := W.clo_subset (θ := θ) (W.cell ω0) ω0 h; simpa [World.cell] using this

theorem hopB [Nonempty Y] {s QV QE : ℕ} (Sc : Scheme W O Y s QV QE) {θ : ℝ} (hθ : 0 ≤ θ) (hQ : QV * θ < 1) (g : ℕ) :
    HopB Sc θ g := by
  unfold HopB PL
  set r := g + 1
  set bound : ℝ := (QV.choose r : ℝ) * (θ / (1 - QV * θ)) ^ r
  have hpos : 0 < 1 - (QV:ℝ) * θ := by linarith
  have hb0 : 0 ≤ bound := mul_nonneg (by positivity) (pow_nonneg (div_nonneg hθ hpos.le) _)
  set N : ℝ := (Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y) * 2 ^ s
  have hcard : (Fintype.card ((Fin m → Y) × (Pt m X O → Y) × Cert s) : ℝ) = N := by
    simp [N, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
  have hN : 0 < N := by rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hper : ∀ t : (Fin m → Y) × (Pt m X O → Y) × Cert s,
      ∑ ω, W.w ω * (if r ≤ W.lc θ ω ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1))
        (W.clo θ (W.cell ω) ω) then 1 else 0) ≤ ∑ ω, bound * W.w ω := by
    intro t
    apply sum_le_of_fibres univ (fun ω => W.clo θ (W.cell ω) ω)
    intro ω0 _
    have hset : (univ.filter fun ω => W.clo θ (W.cell ω) ω = W.clo θ (W.cell ω0) ω0) =
        W.cellM (W.clo θ (W.cell ω0) ω0) [] := by
      ext ω; rw [mem_filter, W.mem_cellM]; simp [start_fibre θ ω0 ω]
    rw [hset]
    have hs : ∑ ω ∈ W.cellM (W.clo θ (W.cell ω0) ω0) [], W.w ω * (if r ≤ W.lc θ ω
          ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω) then 1 else 0) =
        ∑ ω ∈ W.cellM (W.clo θ (W.cell ω0) ω0) [], W.w ω * (if r ≤ W.lc θ ω
          ((Sc.V (W.pub ω0) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω0) ω0) then 1 else 0) := by
      apply sum_congr rfl
      intro ω hω
      have hω' := (W.mem_cellM.1 hω).1
      rw [start_D hω', (start_fibre θ ω0 ω).2 hω']
    rw [hs, ← mul_sum]
    exact partB W hθ hQ t.1 t.2.1 _ QV (Sc.V_bnd _ _ _) _ [] r (W.clo_closed _ _) (by simp)
  have hsum1 : ∑ ω, bound * W.w ω = bound := by rw [← mul_sum, W.w_sum, mul_one]
  have hswap : ∑ ω, W.w ω * ((univ.filter fun t : (Fin m → Y) × (Pt m X O → Y) × Cert s =>
        r ≤ W.lc θ ω ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω)).card / N) =
      (∑ t : (Fin m → Y) × (Pt m X O → Y) × Cert s, ∑ ω, W.w ω * (if r ≤ W.lc θ ω
        ((Sc.V (W.pub ω) t.1 t.2.2).asked (gOf W ω t.1 t.2.1)) (W.clo θ (W.cell ω) ω) then 1 else 0)) / N := by
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro ω _
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter, mul_div_assoc', ← mul_sum]
    congr 1
    simp
  rw [hswap, div_le_iff₀ hN]
  calc _ ≤ ∑ _t : (Fin m → Y) × (Pt m X O → Y) × Cert s, bound := sum_le_sum fun t _ => (hper t).trans hsum1.le
    _ = bound * N := by rw [sum_const, card_univ, nsmul_eq_mul, hcard, mul_comm]

end
end LowerBounds.Votes.Cert
