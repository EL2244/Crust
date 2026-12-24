import KeyMoves.Witness.EchoTests

/-! # Disclosure after the echo of round 6: the play on any table -/
namespace KeyMoves.Witness.Echo
open Finset Function Common
variable {σ : Type} {h : Act T₀ → σ → Tab T₀ (Reply T₀ × σ)} {view : σ → State T₀} {y : Cast} {t : Pos T₀ → Val T₀}

theorem Follows.looksAll (H : Follows h view t) (key : Role → Key T₀) (ws : Role → List (Word T₀)) (hw : ∀ j, ∀ w ∈ ws j, ∀ g, w ≠ .weights g) (l : List Role)
    {s} (k : ∀ j ∈ l, (view s).Knows D₂ (key j)) : Ends h t (l.mapM fun j => (j, ·) <$> Echo.looks (key j) (ws j)) s fun a s' =>
      a = l.map (fun j => (j, (ws j).map fun w => t (some (key j), D₂.H w))) ∧ view s' = view s := by
  induction l generalizing s with
  | nil => exact .pure ⟨rfl, rfl⟩
  | cons j l ih =>
    rw [List.mapM_cons]
    exact (Ends.map (Q := fun a s' => a = (j, (ws j).map fun w => t (some (key j), D₂.H w)) ∧ view s' = view s) ((H.looks (k j (.head _)) _ (hw j)).imp fun _ _ e => ⟨by rw [e.1], e.2⟩)).bind
      fun a s' ⟨ea, es⟩ => (ih fun i hi => es ▸ k i (.tail _ hi)).bind fun b s'' ⟨eb, es'⟩ => .pure ⟨by rw [ea, eb]; rfl, es'.trans es⟩

theorem Moved.put (st : State T₀) (j r) : Moved st j r [] [] (st.putRun (pl j) 0 (some r)) := ⟨rfl, by simp, by simp, rfl⟩
variable (t) in
def cell (j : Role) (h : ℕ) : Cell T₀ := join₂ ((clear t 1 j).1.getD h 0) ((clear t 2 j).1.getD h 0)
variable (t) in
def coin (j : Role) : F := (clear t 1 j).2 + (clear t 2 j).2
theorem line_fits (a b : F) : poly (line a b) (rings.pt 1) = a ∧ poly (line a b) (rings.pt 2) = b := by
  constructor <;> simp [line, poly, rings] <;> ring
/-- Rows that come from symmetric polynomials pass the row test under each coin. -/
theorem rows_pass (γ : F) : let row := rowsOf ([cell t (new 1) 0, cell t (new 1) 1].map (rings.Comb γ)) ([cell t (new 2) 0, cell t (new 2) 1].map (rings.Comb γ))
    let c := line (rings.Comb γ (cell t (old 1) 0)) (rings.Comb γ (cell t (old 2) 0))
    c.length = 2 ∧ (∀ j ∈ S₃, (row j).length = 2) ∧ (∀ j ∈ S₃, ∀ u ∈ S₃, poly (row j) (rings.pt u) = poly (row u) (rings.pt j)) ∧
      rings.through (least 2 S₃) (fun j => (row j).headD 0) 0 = c.headD 0 := by
  have w : rings.weight {1, 2} 1 0 = 2 ∧ rings.weight {1, 2} 2 0 = -1 := by decide +kernel
  refine ⟨rfl, by simp [rowsOf, line], ?_, ?_⟩
  · simp [rowsOf, line, poly, cell, clear, dealtV, join₂, Rings.Comb, rings, twoTerms, new, List.range_succ]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring
  · rw [show least 2 S₃ = {1, 2} by decide, Rings.through, sum_pair (by decide), w.1, w.2]
    simp [rowsOf, line, poly, cell, clear, dealtV, join₂, Rings.Comb, rings, twoTerms, new, old, List.range_succ]
    ring
theorem got_fits {j} (hj : j ∈ four) : let key (j : Role) := runKey y.leaf y.rid j (old 4)
    let g := got (fun i => ([old 1, old 2].map (y.dealt t)).getD (i - 1) []) (((four.map fun j => (j,
      [Word.deal y.rid (old 4) j 0, .deal y.rid (old 4) j 1, .coinPad y.rid (old 4) j].map fun w => t (some (key j), D₂.H w))).lookup j).getD []) j
    g 4 = y.pad t 4 j ∧ ∀ i ∈ [1, 2], old i ≠ j →
      g i = (List.zipWith (· + ·) (clear t i j).1 (y.pad t i j).1, if j.new then 0 else (clear t i j).2 + (y.pad t i j).2) := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hj ⊢
  rcases hj with rfl | rfl | rfl | rfl <;> refine ⟨rfl, fun e => ?_, fun e => ?_⟩ <;> first | exact absurd rfl e | rfl

/-- On each table the play ends with the second coordinate of the point of line 1 less the first. -/
theorem play_ends (H : Follows h view t) (kn : y.Known) {s} (held : Held (view s) fun j r => y.Fresh j r ∧ r.step = 2 ∧ r.th = y.rid)
    (shown : (view s).logs.shown = []) : Ends h t (play y.leaf y.rid) s fun a _ => a = (y.point (old 1)).2 - (y.point (old 1)).1 := by
  have nd : four.Nodup := by decide
  refine (H.round (Q := fun j r => y.Fresh j r ∧ r.step = 3 ∧ r.th = y.rid) (ts := []) (bs := []) (T := fun _ => []) (B := fun _ => []) [old 1, old 2]
    (by decide) (by decide) (fun _ => rfl) (fun j hj st r live ⟨f, step, th⟩ _ => ⟨_, _, go_deal hj live f step, .put .., f, rfl, th⟩)
    held (ts' := []) (bs' := []) ⟨by simp, by simp, shown⟩).bind ?_
  rintro _ s ⟨rfl, held, log⟩
  refine (H.looksAll _ _ (by simp) four fun j hj => by rw [State.Knows, log.shown]; exact (kn j hj).2).bind ?_
  rintro _ s' ⟨rfl, es⟩
  rw [← es] at held log
  refine (H.round (ts := []) (bs := []) (o := fun _ => []) (T := y.tags₃) (B := y.salts) four (fun _ a => a) nd (fun _ => rfl) (fun j hj st r live p _ => ?_) held
    (ts' := []) (bs' := []) (Q := fun j r => y.Fresh j r ∧ r.step = 4 ∧ r.th = y.th₂ ∧ Cast.Vals t j r ∧ (j.new → r.seals = [(j.index, y.mine j.index)])) (by simpa using log)).bind ?_
  · have := (by decide : ∀ j ∈ four, j ∈ [old 1, old 2] ↔ j.new = false) j hj
    have p : y.Fresh j r ∧ r.step = (if j.new then 2 else 3) ∧ r.th = y.rid := by cases e : j.new <;> simpa [this, e] using p
    exact go_bind hj live p.1 p.2.1 p.2.2 (got_fits hj).1 (got_fits hj).2
  rintro _ s ⟨-, held, log⟩
  refine (H.round (ts := four.flatMap y.tags₃) (bs := four.flatMap y.salts) (o := fun j => if j.new then [] else [ofCheck (coin t j)])
    (T := fun _ => []) (B := fun _ => []) four (fun _ a => a) nd (fun _ => rfl)
    (fun j hj st r live p log => ?_) held (ts' := []) (bs' := []) (Q := fun j r => y.Fresh j r ∧ r.step = 5 ∧ r.th = y.th₃ ∧ Cast.Vals t j r)
    (by simpa using log)).bind ?_
  · obtain ⟨f, step, th, v, seals⟩ := (if_pos hj).mp p
    refine ⟨_, _, (go_openCoin kn hj live f step th seals log).trans (congrArg (fun o => some (o, _)) ?_), .put .., f, rfl, rfl, v⟩
    cases e : j.new
    exacts [by rw [((if_neg (by simp [e])).mp v).2]; rfl, rfl]
  rintro _ s ⟨rfl, held, log⟩
  generalize hc : line (check (T := T₀) _) (check (T := T₀) _) = c
  replace hc : line (coin t (old 1)) (coin t (old 2)) = c := hc
  refine (H.round (ts := []) (bs := []) (o := fun j => ((if j.new then [cell t j 0, cell t j 1] else [cell t j 0]).map (rings.Comb (c.headD 0))).map ofCheck)
    (T := fun _ => []) (B := fun _ => []) four (fun _ a => a) nd (fun _ => rfl) (fun j hj st r live p _ => ?_) held
    (Q := fun j r => y.Fresh j r ∧ r.step = 6 ∧ r.th = D₂.H (.coins y.th₃ c) ∧ Cast.Vals t j r ∧ r.coin = c.headD 0) (ts' := []) (bs' := [])
    ⟨by simp, by simp, log.shown⟩).bind ?_
  · obtain ⟨f, step, th, v⟩ := (if_pos hj).mp p
    refine ⟨_, _, (go_combine live f step (hc ▸ rfl) fun e => ?_).trans (congrArg (fun o => some (o, _)) ?_), .put .., f, rfl, by rw [th], v, rfl⟩
    · rw [((if_neg (by simp [e])).mp v).2, ← hc]
      rcases (by decide : ∀ j ∈ four, j.new = false → j = old 1 ∨ j = old 2) j hj e with rfl | rfl
      exacts [(line_fits ..).1, (line_fits ..).2]
    · cases e : j.new
      exacts [by rw [((if_neg (by simp [e])).mp v).1]; rfl, by rw [(if_pos e).mp v]; rfl]
  rintro _ s ⟨rfl, held, log⟩
  have all := rows_pass (t := t) (c.headD 0)
  extract_lets row c₅ at all
  let th := D₂.H (.combs (D₂.H (.coins y.th₃ c)) c₅ (listed S₃ row))
  refine (H.round (ts := []) (bs := []) (x := fun j => .commit (pl j) 0 c₅ row) (o := fun _ => []) (B := fun _ => [])
    (T := fun j => y.tags 6 j th ((others j).map (·, .empty))) four (fun _ a => a) nd (fun _ => rfl) (fun j hj st r live p _ => ?_) held
    (Q := fun j r => y.Fresh j r ∧ r.step = 7 ∧ r.th = th ∧ (j.new = false → r.mask = cell t j 0)) (ts' := []) (bs' := []) ⟨by simp, by simp, log.shown⟩).bind ?_
  · obtain ⟨f, step, e₀, v, γ⟩ := (if_pos hj).mp p
    obtain ⟨st', r', e, m, f', step', th', mask⟩ := go_commit (t := t) hj live f step all (by
      rw [γ]
      simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      exacts [v.1 ▸ (line_fits ..).1, v.1 ▸ (line_fits ..).2, (show r.row = _ from v) ▸ rfl, (show r.row = _ from v) ▸ rfl])
    rw [e₀] at m th'
    exact ⟨st', r', e, m, f', step', th', fun e => mask.trans ((if_neg (by simp [e])).mp v).1⟩
  rintro _ s ⟨-, held, log⟩
  obtain ⟨r₁, live₁, f₁, step₁, th₁, mask⟩ := held (old 1) (by decide)
  obtain ⟨r₂, live₂, f₂, step₂, -⟩ := held (old 2) (by decide)
  obtain ⟨st', r', ts', e, m⟩ := go_openShare (t := t) kn live₁ f₁ step₁ th₁ log
  refine (H.say (x := .openShare 1 0) rfl e).bind ?_
  rintro _ s ⟨rfl, rfl⟩
  obtain ⟨st'', e, k⟩ := go_disclose (t := t) (m.live (i := old 2) live₂) f₂ step₂
  refine (H.say (x := .disclose 2 0) rfl e).bind ?_
  rintro _ s ⟨rfl, rfl⟩
  refine (H.looks k _ (by simp)).bind ?_
  rintro _ s ⟨rfl, -⟩
  refine .pure ?_
  simp [mask rfl, vec, ofVec, cell, clear, dealtV, join₂, poly, rings, old]
  ring

end KeyMoves.Witness.Echo
