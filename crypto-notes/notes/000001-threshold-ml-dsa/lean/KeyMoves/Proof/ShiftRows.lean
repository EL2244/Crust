import KeyMoves.Proof.ShiftTools

/-! # A shift commutes with the steps of a resharing from round 4 on -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {σ : Shift T} {st : State T} {t t' : Pos T → Val T} {A : Prop} {p n : ℕ}

theorem Rings.Comb_add (R : Rings T) (γ : T.B) (a b : Cell T) : R.Comb γ (a + b) = R.Comb γ a + R.Comb γ b := map_add (R.combL γ) a b
theorem Rings.Comb_row (R : Rings T) (γ : T.B) {row : List (Cell T)} {g : ℕ → Cell T} (h : ∀ i < row.length, R.Comb γ (g i) = 0) :
    (row.mapIdx fun i c => c + g i).map (R.Comb γ) = row.map (R.Comb γ) :=
  List.ext_getElem (by simp) fun i h₁ _ => by simp [R.Comb_add, h i (by simpa using h₁)]

theorem openCoin_shift {hash} (h : A → ∀ r ∈ (st.place p).runs n, r.me.new = false → σ.share p n = 0) :
    Moved σ t t' A (openCoin D st p n hash) (openCoin D (st.shift σ) p n hash) := by
  refine .bind (rowsRun_shift p n 4) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  refine .guard (by simp only [State.shift, List.map_map]; rfl) fun _ => .guard .rfl fun _ => .done (fun hA => ?_) fun _ => State.putRun_eq ?_
  · rw [Run.shift_high hs.ge]; dsimp only
    cases e : r.me.new
    · rw [h hA r hr e, add_zero]
    · rfl
  · cases r; cases hs; rfl
theorem combine_shift {c} (h : ∀ r ∈ (st.place p).runs n, r.step = 5 → (r.me.new = false → σ.share p n = 0) ∧
      (A → (∀ h < r.row.length, (D.at p).Comb (c.headD 0) (σ.row p n h) = 0) ∧ (D.at p).Comb (c.headD 0) (σ.mask p n) = 0)) :
    Moved σ t t' A (combine D st p n c) (combine D (st.shift σ) p n c) := by
  refine .bind (rowsRun_shift p n 5) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  obtain ⟨h₁, h₂⟩ := h r hr hs
  refine .guard ?_ fun _ => .done (fun hA => ?_) fun _ => State.putRun_eq ?_
  · rw [Run.shift_high (r := r) (by omega)]
    exact and_congr_right fun _ => imp_congr_right fun e => by simp only [h₁ e, add_zero]
  · rw [Run.shift_high (r := r) (by omega)]; dsimp only
    cases r.me.new
    · simp only [Bool.false_eq_true, if_false, List.map_cons, List.map_nil, Rings.Comb_add, (h₂ hA).2, add_zero]
    · simp only [if_true, Rings.Comb_row _ _ (h₂ hA).1]
  · cases r; cases hs; rfl
theorem commit_shift {c row} (h : ∀ r ∈ (st.place p).runs n, r.step = 6 →
      (∀ h < r.row.length, (D.at p).Comb r.coin (σ.row p n h) = 0) ∧ (D.at p).Comb r.coin (σ.mask p n) = 0) :
    Moved σ t t' A (commit D st p n c row) (commit D (st.shift σ) p n c row) := by
  refine .bind (rowsRun_shift p n 6) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  obtain ⟨h₁, h₂⟩ := h r hr hs
  refine .guard .rfl fun _ => .guard ?_ fun _ => .done (fun hA => rfl) fun _ => ?_
  · rw [Run.shift_high (r := r) (by omega)]
    simp only [Rings.Comb_add, h₂, add_zero, Rings.Comb_row _ _ h₁]
  · rw [State.tag_shift, State.putRun_shift]; cases r; cases hs; rfl
theorem Run.shift_open {r : Run T} (hs : 4 ≤ r.step) (h : σ.point p n = (σ.mask p n).1) :
    (r.shift σ p n).point - (r.shift σ p n).mask.1 = r.point - r.mask.1 := by
  rw [Run.shift_high hs]; simp only [h, Prod.fst_add, add_sub_add_right_eq_sub]
theorem openShare_shift (h : A → σ.point p n = (σ.mask p n).1) : Moved σ t t' A (openShare D st p n) (openShare D (st.shift σ) p n) := by
  refine .bind (rowsRun_shift p n 7) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  refine .guard .rfl fun _ => .done (fun hA => ?_) fun hA => ?_
  · rw [Run.shift_open (r := r) (by omega) (h hA)]
  · rw [Run.shift_open (r := r) (by omega) (h hA), State.tag_shift, State.putRun_shift]; cases r; cases hs; rfl
theorem echoShare_shift {c} (h : ∀ r ∈ (st.place p).runs n, r.step = 8 → σ.point p n = (σ.mask p n).1) :
    Moved σ t t' A (echoShare D st p n c) (echoShare D (st.shift σ) p n c) := by
  refine .bind (rowsRun_shift p n 8) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  refine .guard ?_ fun _ => .done (fun hA => rfl) fun hA => ?_
  · rw [Run.shift_open (r := r) (by omega) (h r hr hs)]; rfl
  · rw [State.tag_shift, State.putRun_shift]; cases r; cases hs; rfl
theorem passOffset_shift {c} : Moved σ t t' A (passOffset D st p n c) (passOffset D (st.shift σ) p n c) := by
  refine .bind (rowsRun_shift p n 9) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, -⟩ := rowsRun_of hr
  refine .guard .rfl fun _ => .done (fun hA => rfl) fun hA => State.putRun_eq ?_
  cases r; cases hs; rfl
theorem confirm_shift : Moved σ t t' A (confirm D st p n) (confirm D (st.shift σ) p n) := by
  refine .bind (rowsRun_shift p n 10) ?_
  rintro ⟨r, old, new⟩ hr
  refine .done (fun hA => rfl) fun hA => ?_
  rw [State.tag_shift, State.putRun_none]; rfl
theorem keepRow_shift {K j row row' s} (h : A → (∀ u, row' u = row u + σ.cells p (D.H (.sheet s)) u) ∧
    σ.stored p (D.H (.sheet s)) = (σ.cells p (D.H (.sheet s)) 0).1) : Moved σ t t' A (st.keepRow D p K j row s) ((st.shift σ).keepRow D p K j row' s) := by
  refine .guard (by rw [State.shift_place, Local.shift_lookup, Option.isNone_map]) fun _ => .done (fun _ => rfl) fun hA => State.past_shift (State.put_eq ?_)
  obtain rfl : row' = _ := funext (h hA).1
  simp only [State.shift_place, Local.shift, List.map_append, List.map_cons, List.map_nil, Stored.shift, (h hA).2, Prod.fst_add, add_assoc, Option.map_some]
theorem store_shift {offset Q} (h : A → ∀ r ∈ (st.place p).runs n, ∀ old new, (∃ S R S' ticket, r.invite = .rows old S R new S' ticket) → ∀ G ∈ (st.place p).gen,
      let name := D.H (.sheet ⟨r.rid, old, new, r.sets.2, r.seals, r.coin, r.rows, offset, G.key⟩)
      (∀ u, σ.cells p name u = poly ((List.range r.row.length).map (σ.row p n)) ((D.at p).pt u)) ∧ σ.stored p name = (σ.cells p name 0).1) :
    Moved σ t t' A (store D st p n offset Q) (store D (st.shift σ) p n offset Q) := by
  refine .bind (rowsRun_shift p n 7) ?_
  rintro ⟨r, old, new⟩ hr
  obtain ⟨hr, hs, hi⟩ := rowsRun_of hr
  refine .same rfl fun G hG => .guard .rfl fun _ => ?_
  rw [← State.putRun_none]
  exact keepRow_shift fun hA => ⟨fun u => by rw [(h hA r hr old new hi G hG).1]; exact poly_mapIdx_add .., (h hA r hr old new hi G hG).2⟩

end KeyMoves
