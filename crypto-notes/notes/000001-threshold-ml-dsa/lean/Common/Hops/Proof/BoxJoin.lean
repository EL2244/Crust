import Common.Hops.Proof.BoxSpy
/-! # The games Collide and Search under the layer have the distribution of the logged run -/
noncomputable section
namespace Common.Hop.Rule
open Classical Function
variable {Z β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (watch : Z → Bool)

/-- The watched values of T and the other values of T'. -/
def joined (T T' : Tab V) : Tab V := fun z => if watch z then T z else T' z
theorem joined_left (T T' : Tab V) {z : Z} (w : watch z) (y : V z) :
    joined watch (update T z (some y)) T' = update (joined watch T T') z (some y) := by
  funext x; by_cases e : x = z
  · subst e; simp [joined, w]
  · simp [joined, update_of_ne e]
theorem joined_right (T T' : Tab V) {z : Z} (w : ¬ watch z) (y : V z) :
    joined watch T (update T' z (some y)) = update (joined watch T T') z (some y) := by
  funext x; by_cases e : x = z
  · subst e; simp [joined, w]
  · simp [joined, update_of_ne e]
abbrev Probed (V : Z → Type) : Probe Z → Type := fun c => V c.point
def probeLook (z : Z) : Prog (Probe Z ⊕ Z) (Two (Probed V) V) (V z) := .ask (.inl (.look z)) .ret
def probeAsk (z : Z) : Prog (Probe Z ⊕ Z) (Two (Probed V) V) (V z) := .ask (.inl (.ask z)) .ret
theorem law_collide (K : Seen V → Bool) (M : Prog (Z × Bool) (fun c => V c.1) β) (l : Seen V) (Ts Tg : Tab V) :
    lazy ν ((((fun _ => ()) <$> Prod.fst <$> down ν (M.via (route watch probeLook probeAsk)) Ts).serve Collide.answer l).bind
      fun r => .ret (K r.2)) Tg = lazy ν ((M.serve (note watch) l).bind fun r => .ret (K r.2)) (joined watch Tg Ts) := by
  induction M generalizing l Ts Tg with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b l Ts Tg)
  | ask c k ih =>
    obtain ⟨z, m⟩ := c
    have right : ∀ T, lazy ν (((Prog.ask (z, m) k).serve (note watch) l).bind fun r => .ret (K r.2)) T = lazy ν (.ask z fun y =>
      ((k y).serve (note watch) (if m && watch z then ⟨z, y⟩ :: l else l)).bind fun r => .ret (K r.2)) T := fun _ => rfl
    rw [right, Prog.via, route]
    by_cases w : watch z
    · have left : ∀ T, lazy ν ((((fun _ => ()) <$> Prod.fst <$> down ν
          ((if m then probeLook z else probeAsk z).bind fun r => (k r).via (route watch probeLook probeAsk)) Ts).serve
          Collide.answer l).bind fun r => .ret (K r.2)) T = lazy ν (.ask z fun y => ((((fun _ => ()) <$> Prod.fst <$>
            down ν ((k y).via (route watch probeLook probeAsk)) Ts).serve Collide.answer
            (if m && watch z then ⟨z, y⟩ :: l else l)).bind fun r => .ret (K r.2))) T := by
        intro T; rw [w]; cases m <;> rfl
      rw [if_pos w, left]
      cases hT : Tg z with
      | some y =>
        rw [lazy_ask_some _ hT, lazy_ask_some (z := z) (v := y) _ (by simp [joined, w, hT])]; exact ih y _ Ts Tg
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none (z := z) _ (by simp [joined, w, hT])]
        refine congrArg (ν z).bind (funext fun y => (ih y _ Ts _).trans (congrArg _ ?_))
        rw [← joined_left watch _ Ts w]
    · rw [if_neg w]
      have b : (m && watch z) = false := by simp [w]
      simp only [b, Bool.false_eq_true, if_false]
      cases hT : Ts z with
      | some y =>
        rw [lazy_ask_some (v := y) _ (by simp [joined, w, hT])]
        rw [show down (RG := Probed V) ν ((Prog.ask (.inr z) .ret).bind fun r => (k r).via (route watch probeLook probeAsk)) Ts = _ from
          down_some ν (fun r => (k r).via (route watch probeLook probeAsk)) hT]
        exact ih y l Ts Tg
      | none =>
        rw [lazy_ask_none _ (by simp [joined, w, hT])]
        rw [show down (RG := Probed V) ν ((Prog.ask (.inr z) .ret).bind fun r => (k r).via (route watch probeLook probeAsk)) Ts = _ from
          down_none ν (fun r => (k r).via (route watch probeLook probeAsk)) hT]
        exact congrArg (ν z).bind (funext fun y => (ih y l _ Tg).trans (by rw [joined_right watch _ Ts w]))
abbrev Sought (V : Z → Type) : Search.Call Empty Z → Type := Search.Call.Reply Nothing V
def seekLook (z : Z) : Prog (Search.Call Empty Z ⊕ Z) (Two (Sought V) V) (V z) := .ask (.inl (.look z)) .ret
def seekAsk (z : Z) : Prog (Search.Call Empty Z ⊕ Z) (Two (Sought V) V) (V z) := .ask (.inl (.ask z)) .ret
def both : (c : Empty ⊕ Z) → PMF (Search.Both Nothing V c) | .inl e => e.elim | .inr z => ν z
theorem law_search (K : Seen V → Bool) (M : Prog (Z × Bool) (fun c => V c.1) β) (l : Seen V) (Ts : Tab V)
    (Tg : Tab (Search.Both Nothing V)) :
    lazy (both ν) ((((fun _ => ()) <$> Prod.fst <$> down ν (M.via (route watch seekLook seekAsk)) Ts).serve Search.answer l).bind
      fun r => .ret (K r.2)) Tg =
    lazy ν ((M.serve (note watch) l).bind fun r => .ret (K r.2)) (joined watch (fun z => Tg (.inr z)) Ts) := by
  induction M generalizing l Ts Tg with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b l Ts Tg)
  | ask c k ih =>
    obtain ⟨z, m⟩ := c
    have right : ∀ T, lazy ν (((Prog.ask (z, m) k).serve (note watch) l).bind fun r => .ret (K r.2)) T = lazy ν (.ask z fun y =>
      ((k y).serve (note watch) (if m && watch z then ⟨z, y⟩ :: l else l)).bind fun r => .ret (K r.2)) T := fun _ => rfl
    rw [right, Prog.via, route]
    by_cases w : watch z
    · have left : ∀ T, lazy (both ν) ((((fun _ => ()) <$> Prod.fst <$> down ν
          ((if m then seekLook z else seekAsk z).bind fun r => (k r).via (route watch seekLook seekAsk)) Ts).serve
          Search.answer l).bind fun r => .ret (K r.2)) T = lazy (both ν) (.ask (.inr z) fun y => ((((fun _ => ()) <$> Prod.fst <$>
            down ν ((k y).via (route watch seekLook seekAsk)) Ts).serve Search.answer
            (if m && watch z then ⟨z, y⟩ :: l else l)).bind fun r => .ret (K r.2))) T := by
        intro T; rw [w]; cases m <;> rfl
      rw [if_pos w, left]
      cases hT : Tg (.inr z) with
      | some y =>
        rw [lazy_ask_some _ hT, lazy_ask_some (z := z) (v := y) _ (by simp [joined, w, hT])]; exact ih y _ Ts Tg
      | none =>
        rw [lazy_ask_none _ hT, lazy_ask_none (z := z) _ (by simp [joined, w, hT])]
        refine congrArg (ν z).bind (funext fun y => (ih y _ Ts _).trans (congrArg _ ?_))
        rw [← joined_left watch _ Ts w]; congr 1; funext x
        by_cases e : x = z
        · subst e; exact (@update_self _ _ (_) _ _ _).trans (update_self (β := fun z => Option (V z)) x (some y) _).symm
        · exact (@update_of_ne _ _ (_) _ _ (by simpa using e) _ _).trans (update_of_ne (β := fun z => Option (V z)) e (some y) fun z => Tg (.inr z)).symm
    · rw [if_neg w]
      have b : (m && watch z) = false := by simp [w]
      simp only [b, Bool.false_eq_true, if_false]
      cases hT : Ts z with
      | some y =>
        rw [lazy_ask_some (v := y) _ (by simp [joined, w, hT])]
        rw [show down (RG := Sought V) ν ((Prog.ask (.inr z) .ret).bind fun r => (k r).via (route watch seekLook seekAsk)) Ts = _ from
          down_some ν (fun r => (k r).via (route watch seekLook seekAsk)) hT]
        exact ih y l Ts Tg
      | none =>
        rw [lazy_ask_none _ (by simp [joined, w, hT])]
        rw [show down (RG := Sought V) ν ((Prog.ask (.inr z) .ret).bind fun r => (k r).via (route watch seekLook seekAsk)) Ts = _ from
          down_none ν (fun r => (k r).via (route watch seekLook seekAsk)) hT]
        exact congrArg (ν z).bind (funext fun y => (ih y l _ Tg).trans (by rw [joined_right watch _ Ts w]))
end Common.Hop.Rule
