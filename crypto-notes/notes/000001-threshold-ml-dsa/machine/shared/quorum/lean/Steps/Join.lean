import Steps.Stmt
import Steps.KeptFacts
import MoulinBinary.JoinClockQ
import MoulinBinary.JoinQ
import AdaptiveBinary.JoinSide
import AdaptiveBinary.ManyJoin
/-! A game whose calls follow the relation is covered by the game on the program. -/
namespace Threshold.Moulin.Free
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor Processor.Free On
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr} {X : Callee ι Entry}
  {W : Num → Com} {O : Oracle} {c : CmdOn ι} {w : World Store} {g g' : Ans × World Store → Rat}
def faulty : Ans → Bool | .seen l => l.any (·.isFault) | .y _ => false
/-- 1 after a fault. -/
def cap (g : Ans × World Store → Rat) (r : Ans × World Store) : Rat := if faulty r.1 then 1 else g r
theorem see_by (x : ι × Caller Entry) : see (machineBy code X x) = see (machine B code x) := funext fun e => by cases e <;> rfl
theorem exec_cap (hX : Plays B code X) (hg : ∀ r, g r ≤ 1) (x : ι × Caller Entry) (e : Entry) (s : Store) (y : In) (fin : Events → World Store) :
    (under O (((machineBy code X x).exec e s y).map fun l => (Ans.seen (l.map (see (machineBy code X x))), fin l))).E g ≤
      (under O (((machine B code x).exec e s y).map fun l => (Ans.seen (l.map (see (machine B code x))), fin l))).E (cap g) := by
  have a := call_events_gives (B x.1) code x.2 O e [s.1, s.2, y.inp, y.msg, y.priv, y.coins]
  have b : Ev.fault ∉ (x.2.call (B x.1) code e [s.1, s.2, y.inp, y.msg, y.priv, y.coins]).events O _ → Call.Runs _ O _ (Call.events _ O
    (x.2.start e [s.1, s.2, y.inp, y.msg, y.priv, y.coins])) := Call.ends_result
  generalize Processor.Call.events _ O _ = l at a b
  have a' : Gives O ((machine B code x).exec e s y) (settle s l) := a.map _
  rw [gives_under (a'.map _), cap]
  split
  · exact E_le_const _ zero_le_one' fun r _ => hg r
  · next n =>
    have k : Gives O ((machineBy code X x).exec e s y) (settle s l) := (hX x e _ O l (b fun m => n (by
      show List.any _ _ = true
      rw [any_see]; exact List.any_eq_true.2 ⟨_, fault_settle s l m, rfl⟩))).map _
    rw [gives_under (k.map _), see_by (B := B)]
theorem step_cap (hX : Plays B code X) (hg : ∀ r, g r ≤ 1) (x : ι × Caller Entry) (q : Cmd XQ) :
    (under O (step (machineBy code X x) W w q)).E g ≤ (under O (step (machine B code x) W w q)).E (cap g) := by
  have pass : ∀ w', (under O (.ret (Ans.seen [], w'))).E g ≤ (under O (.ret (Ans.seen [], w'))).E (cap g) := fun w' => by
    rw [under_ret, under_ret]; exact Rat.le_refl
  cases q with
  | xof p => simp only [step, under_ask, under_ret]; exact Rat.le_refl
  | claim p ek => exact pass _
  | copy j kg => exact pass _
  | make p =>
    simp only [step]
    split
    · rw [under_coin, under_coin]; exact E_mono _ fun ys => exec_cap hX hg x _ _ _ _
    · exact pass _
  | start p e other a b inp coins =>
    simp only [step]
    split
    · split
      · exact exec_cap hX hg x _ _ _ _
      · exact pass _
    · exact pass _
  | call j e inp msg =>
    simp only [step]
    split
    · split
      · exact exec_cap hX hg x _ _ _ _
      · exact pass _
    · exact pass _
  | hear p inp =>
    simp only [step]
    split
    · exact exec_cap hX hg x _ _ _ _
    · exact pass _
theorem feed_calm (T : Tr) : ∀ t : List (Ev Bytes), t.any (·.isFault) = false → (T.feed t).1.any (·.isFault) = false := by
  induction T with
  | done => intro t _; rw [feed_done]; rfl
  | put l k ih => intro t h; rw [feed_put]; exact ih t h
  | get k ih =>
    intro t h
    cases t with
    | nil => rfl
    | cons x t =>
      rw [List.any_cons, Bool.or_eq_false_iff] at h
      rcases leak_or x with ⟨l, rfl⟩ | z
      · rw [feed_leak]; exact ih _ t h.2
      · rw [feed_mark _ z, List.any_cons, h.1]; exact ih _ t h.2
theorem owes_cap {e} (he : On.called c.1 = some e) (h : Owes tr c g g') : Owes tr c (cap g) g' := by
  refine ⟨fun r => ?_, fun a a' w s k z => ?_, h.stop⟩
  · unfold cap; split
    · exact Rat.le_refl
    · exact h.le r
  · have : faulty a' = false := by
      cases a with
      | y v => cases a' <;> first | rfl | exact k.elim
      | seen l =>
        rw [answer_seen he] at z
        split at z
        · cases z
        · next n => cases z; exact feed_calm _ _ (Bool.eq_false_iff.2 n)
    unfold cap
    rw [this]; exact h.go a a' w s k z

variable (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hX hB hT
/-- As step_le. -/
theorem step_le' (hW : ∀ d, (W d).Fit) (hc : off B code c = 0) (hw : Short w) (h : Owes tr c g g') :
    (under O (step (machineBy code X c.2) W w c.1)).E g ≤ (under O (step (prog code) W w c.1)).E g' := by
  cases he : On.called c.1 with
  | none =>
    have e : step (machineBy code X c.2) W w c.1 = step (machine B code c.2) W w c.1 := by
      obtain ⟨q, x⟩ := c
      cases q <;> first | rfl | cases he
    rw [e]; exact step_le hB hT hW hc hw h
  | some e => exact Rat.le_trans (step_cap hX h.le c.2 c.1) (step_le hB hT hW hc hw (owes_cap he h))

theorem steps0' (O : Oracle) : Steps O (off B code) (answer tr) (fun W s c => step0 (machineBy code X c.2) W s c.1) (step0 (prog code)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [step0, under_map]
    exact step_le' hX hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem stepsM' (O : Oracle) : Steps O (off B code) (answer tr) (fun W s c => stepM (machineBy code X c.2) W s c.1) (stepM (prog code)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [stepM, under_map]
    exact step_le' hX hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem stepsT' (O : Oracle) (K : Clock) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepT (machineBy code X c.2) W K s c.1) (stepT (prog code) · K) where
  nil := (stepsT hB hT O K).nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    have on := inner_on (B := B) (code := code) (tr := tr) (C := K) (w := s.1) (t := s.2) (c := c)
    simp only [stepT_eq, ticking]
    cases e : inner K s.1 s.2 c.1 with
    | none => simp only [under_ret]; exact h2 _ _ _ _ hw (on.1 e)
    | some q =>
      dsimp only
      rw [under_map, under_map]
      exact step_le' (c := (q, c.2)) hX hB hT hW ((on.2 q e).1.trans hc) hw
        ⟨fun _ => h1 _, fun a a' w z _ v => h2 a a' w _ z ((on.2 q e).2 ▸ v), fun a w v f => h3 a w _ ((on.2 q e).2 ▸ v) f⟩
theorem stepsL' (O : Oracle) :
    StepsR O (off B code) (answer tr) Twins (fun W s c => stepL (machineBy code X c.2) W s c.1) (stepL (prog code)) where
  nil _ := answer_nil
  le W w t t' c g g' hW hc hw r h1 h2 h3 := by
    simp only [stepL, under_map]
    refine step_le' hX hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w' s z e => h2 a a' w' _ _ s ?_ e, fun a w e f => h3 a w _ e f⟩
    cases c.1 <;> first | exact r | skip
    cases a <;> cases a' <;> first | exact r | exact z.elim | exact r.add _ fun _ => ⟨rfl, rfl, z⟩

/-! The static games. -/
theorem wins_le' (hW : ∀ d, (W d).Fit) (v) (A : Prog (CmdOn ι) Ans Forgery) (hA : A.Budget (off B code) 0) :
    Processor.wins (fun w c => step (machineBy code X c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w v o) A ≤
      succ (prog code) W v (wrap tr A) := by
  rw [wins_eq]
  unfold succ
  letI : DecidableEq XQ := fun a b => propDecidable (a = b)
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  have hw := short_start
  generalize start Store = w at hw
  induction A generalizing w with
  | ret o =>
    simp only [wrap, Prog.via, Prog.bind]
    exact le_of_eq' (by rw [won_view (m := codeMachine code) (m' := prog code) rfl])
  | coin d k ih =>
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b (hA b hb) w hw
  | ask c k ih =>
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' ((hA.2 a').mono (Nat.sub_le ..)) w' s
    · simp only [e, Option.elim, Prog.via, Prog.bind, won, f, if_true, under_ret, ind_true]
      exact Rat.le_refl
theorem wins_leT' {C : Clock} (hW : ∀ d, (W d).Fit) (A : Prog (TimedOn ι) Ans Forgery) (hA : A.Budget (offT B code) 0) :
    Processor.wins (fun s c => stepT (machineBy code X c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A ≤
      ((((wrapT tr A).via (stepT (prog code) W C) (start _, {})).bind fun s => wonT (prog code) W C Fips.verify s.1 s.2).run
        (lazy (MM.univ Y)) []).Pr (·.1) := by
  unfold Processor.wins
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  have hw : Short (start Store, ({} : Time)).1 := short_start
  generalize (start Store, ({} : Time)) = s at hw
  induction A generalizing s with
  | ret o => exact Rat.le_refl
  | coin d k ih =>
    simp only [wrapT, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b (hA b hb) s hw
  | ask c k ih =>
    rw [wrapT, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
    refine (stepsT' hX hB hT O C).le W s c _ _ hW (Nat.le_zero.1 hA.1) hw (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
      (fun a a' w t z e => ?_) fun a w t e f => ?_
    · simp only [e, Option.elim]
      exact ih a' ((hA.2 a').mono (Nat.sub_le ..)) _ z
    · simp only [e, Option.elim, Prog.via, Prog.bind, wonT, f, if_true, under_ret, ind_true]
      exact Rat.le_refl
theorem wins_leL' {F : Type} [Inhabited F] (hW : ∀ d, (W d).Fit) (fin fin' : F → World Store × List (Past Store) → Orc Bool)
    (h1 : ∀ O o w p p', Twins p p' → (under O (fin o (w, p'))).E ind ≤ (under O (fin' o (w, p))).E ind)
    (h2 : ∀ O o s, s.1.flag = true → 1 ≤ (under O (fin' o s)).E ind) (A : Prog (CmdOn ι) Ans F) (hA : A.Budget (off B code) 0) :
    Processor.wins (fun s c => stepL (machineBy code X c.2) W s c.1) (start _, []) fin A ≤
      ((((wrap tr A).via (stepL (prog code) W) (start _, [])).bind fun s => fin' s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  unfold Processor.wins
  refine lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => ?_
  suffices ∀ w p p', Short w → Twins p p' →
      (under O ((A.via (fun s c => stepL (machineBy code X c.2) W s c.1) (w, p')).bind fun r => fin r.1 r.2)).E ind ≤
        (under O (((wrap tr A).via (stepL (prog code) W) (w, p)).bind fun r => fin' r.1 r.2)).E ind from this _ _ _ short_start ⟨nofun, nofun⟩
  induction A with
  | ret o => exact fun w p p' _ t => h1 O o w p p' t
  | coin d k ih =>
    intro w p p' hw t
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b (hA b hb) w p p' hw t
  | ask c k ih =>
    intro w p p' hw t
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
    refine (stepsL' hX hB hT O).le W w p p' c _ _ hW (Nat.le_zero.1 hA.1) hw t (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
      (fun a a' w t t' z r e => ?_) fun a w t e f => ?_
    · simp only [e, Option.elim]
      exact ih a' ((hA.2 a').mono (Nat.sub_le ..)) _ _ _ z r
    · simp only [e, Option.elim, Prog.via, Prog.bind]
      exact h2 O _ (w, t) f

end Threshold.Moulin.Free
