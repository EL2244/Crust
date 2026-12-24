import Adaptive.Records.Proof.Top
/-! # A small machine: a record arrives, a guessed tag passes, and a tag that repeats shows a difference -/
noncomputable section
namespace Adaptive.Records.Witness
open Classical Common Function Net
open scoped ENNReal
abbrev None : Empty → Type := fun _ => Unit

/-- Party false has made the messages 0 and ±1 for party true, where the sign is a secret bit. One process of true keeps
what it takes. No one falls. -/
abbrev toy (win : ZMod 3 → Bool × Option (ZMod 3) → Prop) : Net Empty None Unit (ZMod 3) where
  P := Bool
  Pid := Unit
  Hd := Unit
  St := Bool × Option (ZMod 3)
  Act := Empty
  View := Unit
  O := Empty
  Body _ := ZMod 3
  RO _ := Unit
  start := (fun b => ((), b, none)) <$> sample (unif Bool)
  out s := [(false, true, ⟨(), 0⟩), (false, true, ⟨(), if s.1 then 1 else -1⟩)]
  owner _ _ := some true
  fell _ _ := False
  oracle y := y.elim
  act a := a.elim
  take _ _ m s := pure ((), s.1, some m.2)
  win a s := pure (win a s)
variable {win : ZMod 3 → Bool × Option (ZMod 3) → Prop}
abbrev slot (a b : Bool) : (toy win).Slot Unit := ⟨a, b, (), ()⟩
abbrev Foe (win) (T : Type) := Unit → Prog ((toy win).Real Unit T) Real.Reply (ZMod 3)
/-- It sends the second message and hands over its record. -/
def carrier {T : Type} : Foe win T := fun _ => .ask (.seal 1 (slot false true)) fun
  | some w => .ask (.open () (slot false true) w.1 w.2) fun _ => .ret 0
  | none => .ret 0
/-- It hands over a record in the name of true itself, which made no message. -/
def forger : Foe win (Fin 2) := fun _ => .ask (.open () (slot true true) 0 0) fun _ => .ret 0
/-- It sends both messages in one slot and subtracts. -/
def twice {T : Type} : Foe win T := fun _ => .ask (.seal 0 (slot false true)) fun w => .ask (.seal 1 (slot false true)) fun w' =>
  .ret ((w'.map (·.2)).getD 0 - (w.map (·.2)).getD 0)
abbrev took (_ : ZMod 3) (s : Bool × Option (ZMod 3)) : Prop := s.2 = some (if s.1 then 1 else -1)
abbrev any (_ : ZMod 3) (s : Bool × Option (ZMod 3)) : Prop := s.2 ≠ none
abbrev sign (a : ZMod 3) (s : Bool × Option (ZMod 3)) : Prop := a = if s.1 then 1 else -1
/-- The machine meets the premise, and a record that is carried unchanged gives its message. -/
def Arrives : Prop := (toy took).Grows ∧ Env.closed.Pr ((real 0).run (carrier (win := took) (T := Fin 2)) ()) = 1
/-- A guess of a tag of one bit passes half the time, and under the simulator never. So the term for records handed over
is needed. -/
def Guessed : Prop := Env.closed.Pr ((real 0).run (forger (win := any)) ()) = 1 / 2 ∧
  Env.closed.Pr ((toy any).ideal ((simulator 0).run forger)) = 0
/-- With one tag alone and one clash, the records show the secret sign. Over ideal frames no program finds it more than
half the time. So the term for clashes is needed. -/
def Repeated : Prop := Env.closed.Pr ((real 1).run (twice (win := sign) (T := Unit)) ()) = 1 ∧
  ∀ B, Env.closed.Pr ((toy sign).ideal B) ≤ 1 / 2
def Claim : Prop := Arrives ∧ Guessed ∧ Repeated

theorem pick_at {σ : (toy win).St} {k : (toy win).Slot Unit} {i b} (a : At σ k i b) :
    (pick fun b => ((toy win).out σ)[i]? = some (k.src, k.dst, ⟨k.hd, b⟩)) = some b := pick_eq a fun _ a' => a.unique a'
theorem pr_real {T : Type} [Fintype T] [Nonempty T] (r) (A : Foe win T) (c : ℝ≥0∞) (h : ∀ b e, evR .closed
    ((A ()).serve records ((b, none), fun _ => [], 0)) (fun _ => none) e (fun y _ _ => ind (win y.1 y.2.1 ∧ y.2.2.2 ≤ r)) = c) :
    Env.closed.Pr ((real r).run A ()) = c.toReal := by
  rw [Env.Pr, real_run, pr_aside]
  refine congrArg _ ((mean_congr _ fun e _ => ?_).trans (mean_const ..))
  simp only [ev_bind, ev_map, ev_left, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure]
  exact (mean_congr _ fun b _ => h b e).trans (mean_const ..)
theorem arrives : Arrives := by
  refine ⟨⟨fun a => a.elim, fun _ _ _ _ => ⟨List.prefix_rfl, fun _ => id⟩⟩, (pr_real 0 _ 1 fun b e => ?_).trans ENNReal.toReal_one⟩
  have a : At (N := toy took) (b, none) (slot false true) 1 (if b then 1 else -1) := rfl
  simp only [carrier, Prog.serve, ← Prog.bind_eq, evR, ev_bind, records, pick_at a, ev_map, sealBy, ev_pure]
  rw [ev_none rfl]
  refine (mean_congr _ fun t _ => ?_).trans (mean_const ..)
  rw [ev_none (update_of_ne (by simp) ..)]
  refine (mean_congr _ fun p _ => ?_).trans (mean_const ..)
  simp only [ev_bind, if_true, openBy, ev_pure]
  rw [ev_some (update_self ..), add_sub_cancel_right, ev_some ((update_of_ne (by simp) ..).trans (update_self ..)), if_pos rfl]
  simp only [ev_map, ev_left, mean_lawWith_pure, ev_ret]
  exact ind_pos (by simp [Slot.Bare, book])
theorem guessed : Guessed := by
  refine ⟨(pr_real 0 _ (1 / 2) fun b e => ?_).trans (by simp), ?_⟩
  · simp only [forger, Prog.serve, ← Prog.bind_eq, evR, ev_bind, records, if_true, openBy, ev_pure]
    rw [ev_none rfl]
    refine (mean_congr _ fun p _ => ?_).trans (mean_const ..)
    rw [ev_none (update_of_ne (by simp) ..)]
    refine (mean_congr (unif (Fin 2)) (g' := fun t => ind (t = 0)) fun t _ => ?_).trans (by rw [mean_ind_eq, unif_apply]; simp)
    by_cases e : t = 0
    · simp only [if_pos e, ev_map, ev_left, mean_lawWith_pure, ev_ret]; exact ind_congr (by simp [e])
    · simp only [if_neg e, ev_pure, ev_ret]; exact ind_congr (by simp [e])
  · rw [Env.Pr, Env.law_true, ENNReal.toReal_eq_zero_iff]
    refine .inl ((mean_congr _ fun e _ => ?_).trans (mean_const ..))
    simp only [ideal, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure]
    refine (mean_congr _ fun b _ => ?_).trans (mean_const ..)
    rw [mean_lawWith_serve]
    simp only [sim_run, aside, mean_lawWith_map, mean_lawWith_serve]
    refine (ev_bind (g := under Env.closed.answer (toy any).frames) (ν := Cell.law) (T := fun _ => none) (e := ((b, none), e)) _ _
      fun a _ u => ind (any a u.1)).trans ((ev_below _ _).trans ((mean_lawWith_pure ..).trans ?_))
    simp only [forger, Prog.serve, ← Prog.bind_eq, ev_bind, Sim.host, Net.shown, if_true, Slot.Bare, or_self, if_false,
      List.find?_nil, ev_pure, ev_ret]
    exact ind_neg (by simp)
theorem repeated : Repeated := by
  refine ⟨(pr_real 1 _ 1 fun b e => ?_).trans ENNReal.toReal_one, fun B => ?_⟩
  · have a : At (N := toy sign) (b, none) (slot false true) 0 0 := rfl
    have a' : At (N := toy sign) (b, none) (slot false true) 1 (if b then 1 else -1) := rfl
    have ne : (if b then 1 else -1 : ZMod 3) ≠ 0 := by cases b <;> decide
    simp only [twice, Prog.serve, ← Prog.bind_eq, evR, ev_bind, records, pick_at a, ev_map, sealBy, ev_pure]
    rw [ev_none rfl]
    refine (mean_congr _ fun t _ => ?_).trans (mean_const ..)
    rw [ev_none (update_of_ne (by simp) ..)]
    refine (mean_congr _ fun p _ => ?_).trans (mean_const ..)
    rw [pick_at a']
    simp only [ev_map, ev_bind, ev_pure]
    rw [ev_none ((update_of_ne (by simp) ..).trans (update_of_ne (by simpa using ne) ..))]
    refine (mean_congr _ fun t' _ => ?_).trans (mean_const ..)
    rw [ev_some ((update_of_ne (by simp) ..).trans (update_self ..)), ev_ret]
    exact ind_pos (by simp [Slot.Bare, book])
  · have blind (p : Prog (toy sign).Ideal (Ideal.Reply _) (ZMod 3)) (F : ZMod 3 → ℝ≥0∞) (u u') (b b' e) :
        mean (lawWith (under Env.closed.answer (toy sign).frames) p ((b, u), e)) (fun r => F r.1) =
        mean (lawWith (under Env.closed.answer (toy sign).frames) p ((b', u'), e)) fun r => F r.1 := by
      induction p generalizing u u' with
      | ret a => simp only [lawWith, mean_pure]
      | draw l k ih => exact (mean_bind ..).trans ((mean_congr _ fun x _ => ih x u u').trans (mean_bind ..).symm)
      | ask x k ih =>
        simp only [lawWith, mean_bind, under, mean_map]
        rcases x with (y | a | ⟨p, q, m⟩ | _) | ⟨p, i⟩ | ⟨i, j⟩
        · exact y.elim
        · exact a.elim
        · simp only [frames, pub, or_self, and_false, exists_false, if_false, mean_lawWith_pure]; exact ih _ _ _
        · have : (toy sign).shown (b, u) = (toy sign).shown (b', u') := by simp [Net.shown]
          simp only [frames, pub, mean_lawWith_pure, this]; exact ih _ _ _
        · rcases i with _ | _ | i <;> simp only [frames, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, if_true,
            mean_lawWith_map, mean_lawWith_pure, Prod.map, id] <;> exact ih _ _ _
        · have : (((toy sign).out (b, u))[j]? = ((toy sign).out (b, u))[i]?) =
              (((toy sign).out (b', u'))[j]? = ((toy sign).out (b', u'))[i]?) := by
            rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> cases b <;> cases b' <;> simp
          simp only [frames, mean_lawWith_pure, this]; exact ih _ _ _
    have keep (p : Prog (toy sign).Ideal (Ideal.Reply _) (ZMod 3)) (s e) :
        ∀ r ∈ (lawWith (under Env.closed.answer (toy sign).frames) p (s, e)).support, r.2.1.1 = s.1 := by
      refine lawWith_inv (Inv := fun z : (toy sign).St × Env.closed.σ => z.1.1 = s.1) (fun x z h r m₀ => ?_) p rfl
      obtain ⟨y, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₀
      have l : (toy sign).Later z.1 y.1.2 := by
        have g : (toy sign).Grows := ⟨fun a => a.elim, fun _ _ _ _ => ⟨List.prefix_rfl, fun _ => id⟩⟩
        rcases x with x | ⟨p, i⟩ | i
        · exact later_pub g x y m
        · simp only [frames] at m; split at m
          · split at m
            · obtain ⟨w, m', rfl⟩ := mem_lawWith_map.1 m; exact later_take g () true _ w m'
            · rw [mem_lawWith_pure.1 m]; exact later_refl _
          · rw [mem_lawWith_pure.1 m]; exact later_refl _
        · rw [mem_lawWith_pure.1 m]; exact later_refl _
      have := l.1.eq_of_length rfl
      rw [← h]
      have two (a b : Bool) (e : (if a then 1 else -1 : ZMod 3) = if b then 1 else -1) : b = a := by revert a b; decide
      exact two _ _ (by simpa using this)
    refine Env.pr_le_ofReal _ (by norm_num) ?_
    rw [Env.law_true]
    refine mean_le _ fun e _ => ?_
    simp only [ideal, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure, mean_lawWith_serve]
    have each (b : Bool) : mean (lawWith (under Env.closed.answer (toy sign).frames) (B ()) ((b, none), e))
        (fun r => ind (sign r.1 r.2.1)) = mean (lawWith (under Env.closed.answer (toy sign).frames) (B ()) ((true, none), e))
        fun r => ind (r.1 = if b then 1 else -1) :=
      (mean_congr _ fun r m => by rw [sign, keep _ _ _ r m]).trans (blind _ (fun a => ind (a = if b then 1 else -1)) ..)
    simp only [each]
    rw [mean_comm]
    refine mean_le _ fun r _ => ?_
    rw [mean_unif, Fintype.sum_bool]
    have : ind (r.1 = if true then 1 else -1) + ind (r.1 = if false = true then 1 else -1) ≤ 1 := by
      by_cases h : r.1 = 1
      · rw [ind_neg (p := r.1 = if false = true then 1 else -1) (by rw [h]; decide), add_zero]; exact ind_le_one _
      · rw [ind_neg (p := r.1 = if true then 1 else -1) h, zero_add]; exact ind_le_one _
    refine (ENNReal.div_le_div_right this _).trans ?_
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
theorem witnesses : Claim := ⟨arrives, guessed, repeated⟩
end Adaptive.Records.Witness
