import Common.Hops.Proof.BoxFill
/-! # The proof of Redraws -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {X S Y α : Type} [Fintype Y] [Nonempty Y] (m : ℕ) (ε : ℝ)

/-- The test of set. -/
def Room (c : ℕ) (p : PMF (List X × S)) : Prop := c < m ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal ε
/-- The layer that counts the uses of set and refuses as the box does. -/
def guarding (X S Y : Type) : Layer Unit (Redraw.Call.Reply (X := X) (S := S) Y) Bool Unit (ReprogramMany.Call.Reply (X := X) (S := S) Y) Bool :=
  ⟨ℕ, Empty, Nothing, fun z => z.elim, fun _ => .ret ((), 0), fun
    | .ask x, c => .ask (.inl (.ask x)) fun y => .ret (y, c)
    | .set p, c => if Room m ε c p then .ask (.inl (.set p)) fun z => .ret (some z, c + 1) else .ret (none, c),
    fun b _ => .ret b⟩
def guard : Prog (Redraw.Call X S) (Redraw.Call.Reply Y) α → ℕ → ReprogramMany.Player X S Y α
  | .ret a, _ => .ret a
  | .draw p k, c => .draw p fun b => guard (k b) c
  | .ask (.ask x) k, c => .ask (.ask x) fun y => guard (k y) c
  | .ask (.set p) k, c => if Room m ε c p then .ask (.set p) fun z => guard (k (some z)) (c + 1) else guard (k none) c
omit [Fintype Y] [Nonempty Y] in
theorem run_guarding (B : Caller (Redraw.Call.Reply (X := X) (S := S) Y)) : (guarding m ε X S Y).run B () = guard m ε (B ()) 0 := by
  have all : ∀ (p : Prog _ (Redraw.Call.Reply (X := X) (S := S) Y) Bool) (c : ℕ) T, Prod.fst <$> down (guarding m ε X S Y).ν
      ((p.serve (guarding m ε X S Y).host c).bind fun r => (guarding m ε X S Y).last r.1 r.2) T = guard m ε p c := by
    intro p
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun c T => congrArg _ (funext fun b => ih b c T)
    | ask x k ih =>
      intro c T
      rcases x with x | p
      · exact congrArg _ (funext fun r => ih r c T)
      · by_cases h : Room m ε c p
        · have e : (guarding m ε X S Y).host (.set p) c = .ask (.inl (.set p)) fun z => .ret (some z, c + 1) := if_pos h
          rw [guard, if_pos h]
          refine (congrArg (fun t => Prod.fst <$> down _ ((Prog.bind t _).bind _) T) e).trans ?_
          exact congrArg _ (funext fun z => ih _ _ T)
        · have e : (guarding m ε X S Y).host (.set p) c = .ret (none, c) := if_neg h
          rw [guard, if_neg h]
          exact (congrArg (fun t => Prod.fst <$> down _ ((Prog.bind t _).bind _) T) e).trans (ih _ _ T)
  unfold Layer.run aside
  rw [serve_keeps]; exact all _ _ _
omit [Fintype Y] [Nonempty Y] in
theorem fits_guarding (B : Caller (Redraw.Call.Reply (X := X) (S := S) Y)) : (relayOf (guarding m ε X S Y) (0 : ℕ)).Fits
    (Frame.mark (· matches .ask _)) (· matches .ask _) (· matches .ask _) (framed B) 1 0 := by
  refine fits_relayOf _ _ ?_ fun _ => ?_
  · rintro (x | p) s h
    · exact ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
    · cases h
  · show (guarding m ε X S Y).Mine _ _ (B ()) (0 : ℕ) 0
    generalize hc : (0 : ℕ) = c
    rw [← hc]; clear hc
    suffices ∀ c : ℕ, (guarding m ε X S Y).Mine (· matches .ask _) (onBelow (· matches .ask _)) (B ()) c 0 from this 0
    induction B () with
    | ret a => exact fun _ => trivial
    | draw q k ih => exact fun c b _ => ih b c
    | ask x k ih =>
      intro c
      rcases x with x | p
      · exact (if_pos rfl).mpr fun r => ih r c
      · refine (if_neg Bool.false_ne_true).mpr ?_
        by_cases h : Room m ε c p
        · have e : (guarding m ε X S Y).host (.set p) c = .ask (.inl (.set p)) fun z => .ret (some z, c + 1) := if_pos h
          rw [e]; exact ⟨le_rfl, fun z => ih _ _⟩
        · have e : (guarding m ε X S Y).host (.set p) c = .ret (none, c) := if_neg h
          rw [e]; exact ih _ _
omit [Fintype Y] [Nonempty Y] in
theorem sets_guard (p : Prog (Redraw.Call X S) (Redraw.Call.Reply Y) α) (c : ℕ) :
    ReprogramMany.Sets (.ofReal ε) (guard m ε p c) (m - c) := by
  induction p generalizing c with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b c
  | ask x k ih =>
    rcases x with x | p
    · exact fun y => ih y c
    · rw [guard]; split_ifs with h
      · exact ⟨Nat.sub_pos_of_lt h.1, h.2, fun z _ => ih _ (c + 1)⟩
      · exact ih _ c
/-- The written values over the drawn ones. -/
def merge (O T : X → Option Y) : X → Option Y := fun x => (O x).elim (T x) some
omit [Fintype Y] [Nonempty Y] in
theorem merge_write (T : X → Option Y) (l : List X) (O : X → Option Y) (y : Fin l.length → Y) :
    merge (Redraw.write O l y) T = Redraw.write (merge O T) l y := by
  induction l generalizing O with
  | nil => rfl
  | cons x l ih =>
    rw [Redraw.write, Redraw.write, ih]; congr 1; funext w
    by_cases e : w = x
    · subst e; simp [merge]
    · simp [merge, update_of_ne e]
def redrawHost (new : Bool) : (x : Redraw.Call X S) → ℕ × (X → Option Y) →
    Prog X (fun _ => Y) (Redraw.Call.Reply Y x × ℕ × (X → Option Y))
  | .ask x, s => (·, s) <$> (s.2 x).elim (call x) pure
  | .set p, s => if Room m ε s.1 p then
      .draw p fun z => .draw (unif (Fin z.1.length → Y)) fun y => .ret (some z, s.1 + 1, if new then Redraw.write s.2 z.1 y else s.2)
    else .ret (none, s)
theorem law_guard (new : Bool) (p : Prog (Redraw.Call X S) (Redraw.Call.Reply Y) Bool) (c : ℕ) (O T : X → Option Y) :
    lazy (fun _ => unif Y) ((p.serve (redrawHost m ε new) (c, O)).bind fun r => .ret r.1) T =
      ReprogramMany.law new (guard m ε p c) (merge O T) := by
  induction p generalizing c O T with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b c O T)
  | ask x k ih =>
    rcases x with x | p
    · rw [Prog.serve, redrawHost, guard]
      dsimp only
      cases hO : O x with
      | some y => rw [law_some new _ (y := y) (by simp [merge, hO])]; exact ih y c O T
      | none =>
        cases hT : T x with
        | some y => rw [law_some new _ (y := y) (by simp [merge, hO, hT])]; exact (lazy_ask_some _ hT).trans (ih y c O T)
        | none =>
          rw [law_none new _ (by simp [merge, hO, hT])]
          refine (lazy_ask_none _ hT).trans (congrArg _ (funext fun y => (ih y c O _).trans (congrArg _ ?_)))
          funext w; by_cases e : w = x
          · subst e; simp [merge, hO]
          · simp [merge, update_of_ne e]
    · rw [Prog.serve, redrawHost, guard]; split_ifs with h hn
      · subst hn; rw [law_set]
        refine congrArg p.bind (funext fun z => ?_)
        rw [if_pos rfl, ← law_write]
        exact congrArg (PMF.bind _) (funext fun y => (ih _ _ _ T).trans (by rw [merge_write]))
      · rw [law_set]
        refine congrArg p.bind (funext fun z => ?_)
        rw [if_neg hn]
        exact (congrArg (PMF.bind _) (funext fun y => ih (some z) (c + 1) O T)).trans (PMF.bind_const _ _)
      · exact ih _ c O T
theorem redraws (fixes : Fixes) : Redraws := by
  intro X S Y _ _ B v m ε new pos bounds
  have rule := ((bounds 1 0).1 ε pos).2.2.2 m X S Y (relayOf (guarding m ε X S Y) (0 : ℕ)) (fits_guarding m ε B)
  have e := (run_relayOf (guarding m ε X S Y) (0 : ℕ) B).trans (run_guarding m ε B)
  simp only [e] at rule
  have same (b : Bool) : (Redraw.game Y b m ε).chance B = ReprogramMany.chance b (guard m ε (B ()) 0) := by
    refine ((fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
    refine Eq.trans (congrArg (fun p => lazy _ p _) ?_) (law_guard m ε b (B ()) 0 (fun _ => none) fun _ => none)
    refine (congrArg (fun h => play _ h _ B) (?_ : _ = redrawHost m ε b)).trans ?_
    · funext x s; rcases x with x | p
      · rfl
      · exact if_congr Iff.rfl rfl rfl
    · show ((B ()).serve (redrawHost m ε b) _).bind _ = _
      simp only [decide_true, Bool.and_true]; rfl
  have := rule (sets_guard m ε (B ()) 0)
  cases new
  · rw [same, same]; exact this.1
  · rw [same, same]; exact this.2
end Common.Hop.Rule
