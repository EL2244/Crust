import KeyMoves.Proof.RowsOfCells

/-! # The long opening gives the true offset -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

/-- An old role hears each other old role outside `C`. -/
theorem Trace.hears_old (hH : Injective D.H) (h : Trace D C k (s :: pre)) (a : (s.place p).runs n = some r) (h2 : 2 ≤ r.step) (e : r.Rows old new)
    {z} {x : ℕ → Entry T} (heard : ∀ l ∈ r.others, r.Hears D s z l (x l.index)) {i} (hi : i ∈ r.sets.1 \ old.bad D)
    (ne : i ≠ r.me.index) : ∃ q m r', Was (s :: pre) q m r' ∧ r'.me = ⟨false, i⟩ ∧ r'.rid = r.rid ∧ r'.Rows old new ∧ r'.Sent D q z r.me (x i) := by
  obtain ⟨q, m, r', w, me', rid, -, sent, -⟩ := h.hears hH a h2 (l := ⟨false, i⟩) (by simpa only [Run.Good, e.side.1] using (mem_sdiff.1 hi).2)
    (heard _ (mem_others.2 ⟨rfl, (mem_sdiff.1 hi).1, fun c => ne (congrArg Role.index c)⟩))
  have := sent.step
  exact ⟨q, m, r', w, me', rid, by simpa only [Run.Rows, (h.same_rid hH w (.head a) (by omega) h2 rid).1] using e, sent⟩
theorem Run.Fine.good_old (f : r.Fine D p n) (h2 : 2 ≤ r.step) (e : r.Rows old new) :
    (D.ring old).Points (r.sets.1 \ old.bad D) ∧ old.f < #(r.sets.1 \ old.bad D) := by
  have ad := (f.admissible e).1
  obtain ⟨-, -, th, -⟩ := f.rows_task h2 e
  refine ⟨(ad.1.lines (sdiff_subset.trans (f.sets_all h2 e).1)).points, ?_⟩
  have := le_card_sdiff (old.bad D) r.sets.1; have := ad.1.le_threshold; have := ad.2; omega
section
variable (hD : D.Ok e₁ e₂ e₃) (h : Trace D C k tr) {rid : T.Name} {d : T.A → T.V} (hd : Deg old.f d)
  (fits : ∀ p n r, Was tr p n r → 7 ≤ r.step → r.rid = rid → r.me.new = false → r.point - r.mask.1 = d ((D.ring old).pt r.me.index))
include hD h hd fits
theorem Trace.opening_true (a : Was tr p n r) (e : r.Rows old new) (ri : r.rid = rid) (h9 : 9 ≤ r.step) :
    r.opening = (D.ring old).spread (old.f + 1) (d 0) r.me.index := by
  obtain ⟨s₀, x, s₁, pre, r₀, r₁, i, live, next, run, lo, hi⟩ := h.crossed a (i := 8) (by omega)
  have w₀ : Was tr p n r₀ := ⟨s₀, i.old, live.run⟩
  cases next <;> dsimp only at hi <;> try omega
  rename_i old' new' c step rows len own heard
  have g := h.grows w₀ a (by omega)
  obtain ⟨rfl, rfl⟩ := e.unique (g.rows.2 rows)
  have f := h.fine w₀
  have me := f.old (.inr step.ge)
  have ring : D.at p = D.ring old := by rw [f.ring, me, rows.side.1]
  have ri₀ : r₀.rid = rid := (g.two (by omega)).2.symm.trans ri
  obtain ⟨L, hL⟩ := (D.ring old).spread_linear (old.f + 1) r₀.me.index
  obtain ⟨pts, many⟩ := f.good_old (by omega) rows
  have := (hD.rings _).deg_unique pts many (Deg.poly len.le) (hd.map L) (fun j hj => ?_) 0
  · rw [(h.grows ⟨s₁, i.new, run⟩ a h9).nine le_rfl, g.me, hL, ← this, poly_at_zero]
  by_cases c₀ : j = r₀.me.index
  · rw [ring, hL, fits _ _ _ w₀ (by omega) ri₀ me, ← c₀] at own; exact own
  obtain ⟨q, m, r', w, me', ri', ro, sent⟩ := i.trace.tail.hears_old hD.names live.run (by omega) rows
    (x := fun l => .vec (poly c ((D.at p).pt l))) heard hj c₀
  replace w : Was tr q m r' := w.within fun _ m => i.suffix.subset (.tail _ m)
  simp only [Run.Sent, Nat.reduceEqDiff, false_and, false_or, or_false, true_and, Entry.vec.injEq] at sent
  obtain ⟨_, _, ro', s8, -, me'', sent⟩ := sent
  obtain ⟨rfl, rfl⟩ := ro.unique ro'
  rw [(h.fine w).ring, me'', ro.side.1, ring, hL, fits _ _ _ w (by omega) (ri'.trans ri₀) me'', me'] at sent
  exact sent
theorem Trace.offset_true (a : Was tr p n r) (e : r.Rows old new) (ri : r.rid = rid) (h10 : 10 ≤ r.step) : r.offset = d 0 := by
  obtain ⟨s₀, x, s₁, pre, r₀, r₁, i, live, next, run, lo, hi⟩ := h.crossed a (i := 9) (by omega)
  have w₀ : Was tr p n r₀ := ⟨s₀, i.old, live.run⟩
  cases next <;> dsimp only at hi <;> try omega
  rename_i old' new' c step rows len own heard
  have g := h.grows w₀ a (by omega)
  obtain ⟨rfl, rfl⟩ := e.unique (g.rows.2 rows)
  have f := h.fine w₀
  have me := f.old (.inr (by omega))
  have ring : D.at p = D.ring old := by rw [f.ring, me, rows.side.1]
  have ri₀ : r₀.rid = rid := (g.two (by omega)).2.symm.trans ri
  obtain ⟨pts, many⟩ := f.good_old (by omega) rows
  have := (hD.rings _).poly_unique pts (c := c) (c' := List.ofFn ((D.ring old).cut (old.f + 1) (d 0))) (by simp [len]) (by omega) fun j hj => ?_
  · rw [(h.grows ⟨s₁, i.new, run⟩ a h10).ten le_rfl, ← (hD.rings old.setting.profile).parts (old.f + 1) (by omega) (d 0), this, ring]
    exact congrArg _ (funext fun y => by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos y.2]; rfl)
  refine Eq.trans ?_ ((D.ring old).spread_eq ..)
  by_cases c₀ : j = r₀.me.index
  · rw [ring, h.opening_true hD hd fits w₀ rows ri₀ step.ge, ← c₀] at own; exact own
  obtain ⟨q, m, r', w, me', ri', ro, sent⟩ := i.trace.tail.hears_old hD.names live.run (by omega) rows
    (x := fun l => .vec (poly c ((D.at p).pt l))) heard hj c₀
  replace w : Was tr q m r' := w.within fun _ m => i.suffix.subset (.tail _ m)
  simp only [Run.Sent, Nat.reduceEqDiff, false_and, false_or, or_false, true_and, Entry.vec.injEq] at sent
  obtain ⟨_, _, -, s9, -, -, sent⟩ := sent
  rw [h.opening_true hD hd fits w ro (ri'.trans ri₀) s9.ge, ring, me'] at sent
  exact sent
end
/-- An old role loaded its point from a sharing that it held before. -/
theorem Trace.point_held (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) {S R S' ticket} (e : r.invite = .rows old S R new S' ticket)
    (ho : r.me.new = false) {Z Z' g P} (ta : r.task = some (.rows Z Z' g P)) :
    ∃ s ∈ tr, (s.place p).seat = some (old, r.me.index) ∧ (s.place p).Holds R g r.point := by
  obtain ⟨G, hG, key⟩ := h.run_key a ta
  clear ta
  refine h.run_ind (P := fun r => r.invite = .rows old S R new S' ticket → r.me.new = false →
    ∃ s ∈ tr, (s.place p).seat = some (old, r.me.index) ∧ (s.place p).Holds R g r.point) (fun s₀ _ _ _ r i b _ _ e ho => ?_)
    (fun _ _ _ _ r r' i _ b _ ih e ho => ?_) a e ho
  · have := b.loads
    simp only [Local.Loads, e, ho] at this
    obtain ⟨c, row, d, f⟩ := this
    obtain ⟨G', c⟩ := Option.isSome_iff_exists.1 c
    cases hG.symm.trans ((h.before i.old).gen _ _ c)
    refine ⟨s₀, ?_, by simpa only [e, ho, Invite.side, Bool.false_eq_true, if_false] using b.sits.seat, .inl ⟨G, c, key, row, d, f⟩⟩
    rcases List.suffix_cons_iff.1 i.suffix with f | f
    · cases f; exact .head _
    · exact f.subset (by simp)
  · have g := b.grows.2.1
    rw [g.point, g.me]; exact ih (g.invite ▸ e) (g.me ▸ ho)

end KeyMoves
