import KeyMoves.Proof.RowsDefs

/-! # The tests of rounds 4 to 6, and what they give for the values that stand before the coin -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

/-- The lists in the transcript of a run at the commit point, and the tests that they passed. -/
structure Run.Tested (D : Design T) (R : Rings T) (r : Run T) (old new : Com T) (th : T.Name) (c c' : List T.B) (row : ℕ → List T.B) : Prop where
  th : r.th = D.H (.combs (D.H (.coins th c)) c' (listed r.sets.2 row))
  (coin : r.coin = c.headD 0) (len : c.length = old.f + 1) (share : r.me.new = false → poly c (R.pt r.me.index) = r.share)
  (len' : c'.length = old.f + 1) (lens : ∀ j ∈ r.sets.2, (row j).length = new.f + 1)
  sym : ∀ j ∈ r.sets.2, ∀ u ∈ r.sets.2, poly (row j) (R.pt u) = poly (row u) (R.pt j)
  zero : R.through (least (new.f + 1) r.sets.2) (fun j => (row j).headD 0) 0 = c'.headD 0
  own : if r.me.new then row r.me.index = r.row.map (R.Comb r.coin) else poly c' (R.pt r.me.index) = R.Comb r.coin r.mask
  rows : r.rows = listed (least (new.f + 1) r.sets.2) row
theorem Trace.tested (h : Trace D C k tr) (a : Was tr p n r) (e : r.Rows old new) (h7 : 7 ≤ r.step) :
    ∃ th c c' row, r.Tested D (D.at p) old new th c c' row := by
  refine (h.onRun (P := fun r => r.Rows old new → (r.step = 6 → ∃ th c, r.th = D.H (.coins th c) ∧ r.coin = c.headD 0 ∧ c.length = old.f + 1 ∧
    (r.me.new = false → poly c ((D.at p).pt r.me.index) = r.share)) ∧ (7 ≤ r.step → ∃ th c c' row, r.Tested D (D.at p) old new th c c' row))
    a (fun r h _ => ⟨by omega, by omega⟩) ?_ e).2 h7
  intro s pre x r r' _ _ _ next ih e
  cases next <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> dsimp only at h <;> try omega
  case combine.refine_1 rows len own => cases (rows.unique e).1; exact ⟨_, _, rfl, rfl, len, own⟩
  case commit.refine_2 step rows len lens sym zero own =>
    obtain ⟨rfl, rfl⟩ := rows.unique e
    obtain ⟨th, c, a, b, c', d⟩ := (ih e).1 step
    exact ⟨th, c, _, _, congrArg (fun t => D.H (.combs t _ _)) a, b, c', d, len, lens, sym, zero, own, rfl⟩
  all_goals
    obtain ⟨th, c, c', row, g⟩ := (ih e).2 (by omega)
    exact ⟨th, c, c', row, g.th, g.coin, g.len, g.share, g.len', g.lens, g.sym, g.zero, g.own, g.rows⟩

theorem deg_of_card {M : Type} [AddCommGroup M] [Module T.A M] {R : Rings T} {Q : Finset ℕ} {d : ℕ} (h : #Q = d + 1) (y : ℕ → M) : Deg d (R.through Q y) :=
  (R.deg_through Q y).mono (by omega)
namespace Stand
variable {z : Stand T} {γ : T.B} {c : List T.B} {row : ℕ → List T.B}
/-- Lists that passed the row test at all roles outside `C`. -/
structure Passes (D : Design T) (z : Stand T) (γ : T.B) (c : List T.B) (row : ℕ → List T.B) : Prop where
  (points : (D.ring z.old).Points z.S) (points' : (D.ring z.old).Points z.S')
  (many : z.old.f + 1 ≤ #(z.S \ z.old.bad D)) (many' : z.new.f + 1 ≤ #(z.S' \ z.new.bad D))
  (len : c.length = z.old.f + 1) (lens : ∀ j ∈ z.S', (row j).length = z.new.f + 1)
  sym : ∀ j ∈ z.S', ∀ u ∈ z.S', poly (row j) ((D.ring z.old).pt u) = poly (row u) ((D.ring z.old).pt j)
  zero : (D.ring z.old).through (least (z.new.f + 1) z.S') (fun j => (row j).headD 0) 0 = c.headD 0
  old : ∀ i ∈ z.S \ z.old.bad D, poly c ((D.ring z.old).pt i) = (D.ring z.old).Comb γ (z.mask i)
  new : ∀ j ∈ z.S' \ z.new.bad D, row j = (z.row j).map ((D.ring z.old).Comb γ)
theorem Passes.comb_row (g : z.Passes D γ c row) (hj : j ∈ z.S' \ z.new.bad D) (y : T.A) : (D.ring z.old).Comb γ (poly (z.row j) y) = poly (row j) y := by
  rw [g.new j hj]; exact (poly_map ((D.ring z.old).combL γ) _ _).symm
theorem Passes.comb_low (hD : D.Ok e₁ e₂ e₃) (g : z.Passes D γ c row) (x) : (D.ring z.old).Comb γ (z.low D x) = poly c x := by
  have sub := least_subset (z.old.f + 1) (z.S \ z.old.bad D)
  rw [← (hD.rings z.old.setting.profile).through_deg (g.points.mono (sub.trans sdiff_subset)) (d := z.old.f) (by rw [card_least g.many]; omega)
    (Deg.poly g.len.le) x]
  exact (((D.ring z.old).through_map ((D.ring z.old).combL γ) ..).symm).trans (Rings.through_congr _ (fun i hi => (g.old i (sub hi)).symm) _)
/-- The listed rows are the checks of the polynomial through the rows outside `C`. -/
theorem Passes.comb_grid (hD : D.Ok e₁ e₂ e₃) (g : z.Passes D γ c row) (x y) : (D.ring z.old).Comb γ (z.grid D x y) =
    (D.ring z.old).through (least (z.new.f + 1) z.S') (fun j => poly (row j) y) x := by
  have hR : (D.ring z.old).Ok e₁ e₂ e₃ := hD.rings _
  have sub := least_subset (z.new.f + 1) (z.S' \ z.new.bad D)
  have c₀ := card_least g.many'
  have c₁ : #(least (z.new.f + 1) z.S') = z.new.f + 1 := card_least (g.many'.trans (card_le_card sdiff_subset))
  have pts := g.points'.mono (sub.trans sdiff_subset)
  refine (((D.ring z.old).through_map ((D.ring z.old).combL γ) ..).symm).trans ?_
  refine hR.deg_unique pts (d := z.new.f) (by omega) (deg_of_card c₀ _) (deg_of_card c₁ _) (fun j hj => ?_) x
  rw [hR.through_at pts _ hj, (hR.grid g.points' (least_subset _ _) c₁ (row := fun j => poly (row j)) (fun j hj => Deg.poly (g.lens j hj).le) g.sym).2 j
    (sdiff_subset (sub hj))]
  exact g.comb_row (sub hj) y
theorem Passes.flaw (hD : D.Ok e₁ e₂ e₃) (g : z.Passes D γ c row) {y} (h : z.Flaw D y) : (D.ring z.old).Comb γ y = 0 := by
  have sub (a b) : (D.ring z.old).Comb γ (a - b) = (D.ring z.old).Comb γ a - (D.ring z.old).Comb γ b := map_sub ((D.ring z.old).combL γ) a b
  rcases h with ⟨j, hj, u, hu, rfl⟩ | ⟨i, hi, rfl⟩ | rfl <;> rw [sub, sub_eq_zero]
  · rw [g.comb_row hj, g.comb_row hu, g.sym j (sdiff_subset hj) u (sdiff_subset hu)]
  · rw [g.comb_low hD, g.old i hi]
  · simp only [g.comb_low hD, g.comb_grid hD, poly_at_zero, g.zero]
/-- With no luck the run is good, and no false cell passes. -/
theorem Passes.good (hD : D.Ok e₁ e₂ e₃) (g : z.Passes D γ c row) (no : ¬ z.Lucky D γ) :
    (∀ x y, z.grid D x y = z.grid D y x) ∧ (∀ x, Deg z.new.f (z.grid D x)) ∧ Deg z.old.f (z.low D) ∧ z.grid D 0 0 = z.low D 0 ∧
    (∀ i ∈ z.S \ z.old.bad D, z.mask i = z.low D ((D.ring z.old).pt i)) ∧
    (∀ j ∈ z.S' \ z.new.bad D, ∀ y, poly (z.row j) y = z.grid D ((D.ring z.old).pt j) y) ∧
    ∀ j ∈ z.new.all, ∀ u ∈ z.new.all, (D.ring z.old).Comb γ (z.gap D j u) = 0 → z.gap D j u = 0 := by
  have none : ¬ ∃ y, z.Flaw D y ∧ y ≠ 0 := fun e => no ((if_pos e).mpr fun _ => g.flaw hD)
  have zero {a b} (h : z.Flaw D (a - b)) : a = b := sub_eq_zero.1 (by_contra fun e => none ⟨_, h, e⟩)
  obtain ⟨sym, back⟩ := (hD.rings z.old.setting.profile).grid (g.points'.mono sdiff_subset) (least_subset _ _) (card_least g.many')
    (row := fun j => poly (z.row j)) (fun j hj => Deg.poly (by simpa [g.new j hj] using (g.lens j (sdiff_subset hj)).le))
    fun j hj u hu => zero (.inl ⟨j, hj, u, hu, rfl⟩)
  exact ⟨sym, fun x => (deg_of_card (card_least g.many') _).congr fun y => sym y x, deg_of_card (card_least g.many) _, zero (.inr (.inr rfl)), fun i hi => zero (.inr (.inl ⟨i, hi, rfl⟩)),
    fun j hj y => (back j hj y).symm, fun j hj u hu e => by_contra fun ne => no ((if_neg none).mpr ⟨j, hj, u, hu, ne, e⟩)⟩
end Stand

end KeyMoves
