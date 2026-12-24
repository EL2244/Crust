import KeyMoves.Proof.RowsDefs

/-! # True points and cells along a course, as coefficients -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {tr : List (State T)}

/-- A symmetric map of degree `d` in each variable has symmetric coefficients. -/
theorem Rings.Ok.sym_coef {R : Rings T} (h : R.Ok e₁ e₂ e₃) {N : Type} [AddCommGroup N] [Module T.A N] {Q : Finset ℕ} (hQ : R.Points Q) {d : ℕ}
    (hd : #Q = d + 1) {M : T.A → T.A → N} (sym : ∀ x y, M x y = M y x) (deg : ∀ x, Deg d (M x)) : ∃ m : ℕ → ℕ → N, (∀ a b, m a b = m b a) ∧
      ∀ x y, M x y = poly ((List.range (d + 1)).map fun a => poly ((List.range (d + 1)).map (m a)) y) x := by
  have coef (i : ℕ) : ∃ l : ℕ → T.A, i ∈ Q → ∀ x, R.weight Q i x = ∑ a ∈ range (d + 1), x ^ a * l a := by
    by_cases hi : i ∈ Q
    · obtain ⟨l, hl⟩ := deg_iff.1 (R.deg_weight hi)
      exact ⟨l, fun _ x => by rw [hl, hd]; rfl⟩
    · exact ⟨0, fun n => absurd n hi⟩
  choose l hl using coef
  have open_ (x y) : M x y = ∑ b ∈ range (d + 1), y ^ b • ∑ j ∈ Q, l j b • M x (R.pt j) := by
    rw [← h.through_deg hQ (by omega) (deg x) y, Rings.through]
    simp only [smul_sum, smul_smul]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => by rw [hl j hj, sum_smul]
  refine ⟨fun a b => ∑ i ∈ Q, ∑ j ∈ Q, (l i a * l j b) • M (R.pt i) (R.pt j), fun a b => ?_, fun x y => ?_⟩
  · exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm, sym])
  rw [sym, open_, poly_range]
  refine sum_congr rfl fun a _ => congrArg _ ?_
  rw [poly_range, sum_congr rfl fun i _ => by rw [sym, open_]]
  simp only [smul_sum, smul_smul]
  exact sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_left_comm])

theorem RowsTrue.always (h : Trace D C k tr) (g : RowsTrue D C k tr) : TrueState D C k tr := fun K name key => by
  obtain ⟨F, ⟨c, len, e⟩, zero, all⟩ := g K name key
  refine ⟨c, len, ?_, fun s hs p j seat => ⟨fun v held => ?_, fun G hG hk row hr u hu => ?_⟩⟩
  · rw [← zero, e, poly_at_zero]; cases c <;> simp at len ⊢
  · rw [(all s hs p j seat).1 v held, e, ring_eq h hs seat]; rfl
  · rw [(all s hs p j seat).2 G hG hk row hr u hu, e, ring_eq h hs seat]; rfl
theorem RowsTrue.last {st} (h : Trace D C k (st :: tr)) (g : RowsTrue D C k (st :: tr)) : TrueState D C k [st] := fun K name key =>
  (g.always h K name key).imp fun _ a => ⟨a.1, a.2.1, fun s hs => a.2.2 s (List.mem_singleton.1 hs ▸ .head _)⟩
theorem CellsTrue.always (hD : D.Ok e₁ e₂ e₃) (h : Trace D C k tr) (g : CellsTrue D tr) : TrueRows D tr := fun K name => by
  by_cases e : ∃ s ∈ tr, ∃ p j x y, (s.place p).seat = some (K, j) ∧ (s.place p).rows.lookup name = some x ∧ x.row = some y
  swap; · exact ⟨0, fun _ _ => rfl, fun s hs p j a x b y c => (e ⟨s, hs, p, j, x, y, a, b, c⟩).elim⟩
  obtain ⟨s, hs, p, j, x, y, a, b, c⟩ := e
  obtain ⟨-, -, -, -, -, -, ⟨e, -⟩ | ⟨row, sh, e, -⟩⟩ := h.rows_stored hD.names hs (mem_of_lookup b)
  · cases c.symm.trans e
  obtain rfl : name = D.H (.sheet sh) := congrArg Prod.fst e
  obtain ⟨M, sym, deg, all⟩ := g K sh
  have ok := (h.seat_ok hs a).2.2.2.1
  obtain ⟨m, m₁, m₂⟩ := (hD.rings K.setting.profile).sym_coef (ok.lines (least_subset (K.f + 1) K.all)).points
    (card_least (by rw [K.card_all]; have := ok.2.2.1; omega)) sym deg
  exact ⟨m, m₁, fun s hs p j a x b y c u => by rw [(all s hs p j a x b).1 y c u, m₂, ring_eq h hs a]; rfl⟩

end KeyMoves
