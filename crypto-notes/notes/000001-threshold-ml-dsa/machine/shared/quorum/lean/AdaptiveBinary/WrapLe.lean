import AdaptiveBinary.Wrap
import Moulin.QStmt
/-! A game with adaptive corruption on the machine is covered by the game on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Skel.Q Classical Lang Orc Processor
open E2E (Y)

variable {C X τ F : Type} {an : C × X → Ans → Option Ans}
/-- A step st on the machine against st' on the program, for commands with bad = 0. -/
structure Steps (O : Oracle) (bad : C × X → Nat) (an : C × X → Ans → Option Ans)
    (st : (Num → Com) → World Store × τ → C × X → Orc (Ans × World Store × τ))
    (st' : (Num → Com) → World Store × τ → C → Orc (Ans × World Store × τ)) : Prop where
  nil : ∀ c, an c (.seen []) = some (.seen [])
  le : ∀ W s c (g g' : Ans × World Store × τ → Rat), (∀ d, (W d).Fit) → bad c = 0 → Short s.1 → (∀ r, g r ≤ 1) →
    (∀ a a' w t, Short w → an c a = some a' → g (a', w, t) ≤ g' (a, w, t)) → (∀ a w t, an c a = none → w.flag = true → 1 ≤ g' (a, w, t)) →
    (under O (st W s c)).E g ≤ (under O (st' W s c.1)).E g'
theorem fit_corruptible {W : Num → Com} {p : Id} (h : ∀ d, (W d).Fit) (c : Corruptible W p) (d) : (corruption W p d).Fit := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h d
  refine ⟨a1, a2, a3, a4, ?_, a6, a7⟩
  show (if d = p.1 then p.2 :: (W d).bad else (W d).bad).length ≤ (W d).f
  split
  · next e => subst e; exact c.2
  · exact a5
theorem short_shed {w : World Store} (h : Short w) (p : Id) : Short (w.shed p) := by
  unfold World.shed; split
  · refine ⟨fun q b e => ?_, fun q => ?_, h.files, h.procs⟩ <;> dsimp only [E2E.upd] at *
    · split at e; cases e; exact h.ek q b e
    · split; exact .nil; exact h.secret q
  · exact h
theorem late_le [Inhabited F] {O : Oracle} {bad st st'} (h : Steps (τ := τ) O bad an st st') (cmd : C → Option (Cmd XQ))
    (fin : F → State Store τ → Orc Bool) (hf : ∀ s, s.2.1.flag = true → fin default s = .ret true) (A : Prog (Adaptive (C × X)) (Ans ⊕ Loot Store) F) :
    ∀ s : State Store τ, A.Budget (·.cost bad 0) 0 → (∀ d, (s.1 d).Fit) → Short s.2.1 →
    (under O ((A.via (adaptive (fun c => cmd c.1) st) s).bind fun r => fin r.1 r.2)).E ind ≤
      (under O (((wrapL an A).via (adaptive cmd st') s).bind fun r => fin r.1 r.2)).E ind := by
  induction A with
  | ret o => exact fun _ _ _ _ => Rat.le_refl
  | coin d k ih =>
    intro s hA hW hw
    simp only [wrapL, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b s (hA b hb) hW hw
  | ask c k ih =>
    intro s hA hW hw
    have go := fun a s => ih a s ((hA.2 a).mono (Nat.sub_le ..))
    rw [wrapL, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
    cases c with
    | corrupt p =>
      simp only [bare, adaptive, under_ret, answerL, Option.elim]
      split
      · next e => exact go _ _ (fit_corruptible hW e) (short_shed hw p)
      · exact go _ _ hW hw
    | base c =>
      simp only [bare, adaptive]
      split
      · rw [under_map, under_map]
        refine h.le _ _ _ _ _ hW (Nat.le_zero.1 hA.1) hw (fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b)
          (fun a a' w t z e => ?_) fun a w t e f => ?_
        · simp only [answerL, e, Option.map_some, Option.elim]
          exact go _ _ hW z
        · simp only [answerL, e, Option.map_none, Option.elim, Prog.via, Prog.bind]
          rw [hf (s.1, w, t) f, under_ret, ind_true]
      · simp only [under_ret, answerL, h.nil, Option.map_some, Option.elim]
        exact go _ _ hW hw
theorem short_start : Short (start Store) := ⟨nofun, fun _ => .nil, nofun, nofun⟩

section
variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code) (O : Oracle)
include hB hT
theorem steps0 : Steps O (off B code) (answer tr) (fun W s c => step0 (machine B code c.2) W s c.1) (step0 (prog code)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [step0, under_map]
    exact step_le hB hT hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem stepsT (K : Clock) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepT (machine B code c.2) W K s c.1) (stepT (prog code) · K) where
  nil c := by
    obtain ⟨c, x⟩ := c
    cases c with
    | tick d => rfl
    | base c => exact answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    have on := inner_on (B := B) (code := code) (tr := tr) (C := K) (w := s.1) (t := s.2) (c := c)
    simp only [stepT_eq, ticking]
    cases e : inner K s.1 s.2 c.1 with
    | none => simp only [under_ret]; exact h2 _ _ _ _ hw (on.1 e)
    | some q =>
      dsimp only
      rw [under_map, under_map]
      exact step_le (c := (q, c.2)) hB hT hW ((on.2 q e).1.trans hc) hw
        ⟨fun _ => h1 _, fun a a' w z _ v => h2 a a' w _ z ((on.2 q e).2 ▸ v), fun a w v f => h3 a w _ ((on.2 q e).2 ▸ v) f⟩
end

variable {σ : Type} [Inhabited F] {G : Reg XQ Y}
theorem cost_bare (f : C → Nat) (a : Nat) (c : Adaptive (C × X)) : (bare c).cost f a = c.cost (fun x => f x.1) a := by cases c <;> rfl
theorem budget_wrapL {f : C → Nat} {a n : Nat} {A : Prog (Adaptive (C × X)) (Ans ⊕ Loot σ) F} (h : A.Budget (Adaptive.cost (fun x => f x.1) a) n) :
    (wrapL an A).Budget (Adaptive.cost f a) n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapL]
    refine ⟨cost_bare f a q ▸ h.1, fun b => ?_⟩
    beta_goal
    cases answerL an q b with
    | none => trivial
    | some b => exact cost_bare f a q ▸ ih b (h.2 b)
  | coin d k ih => rw [wrapL]; exact fun b hb => ih b (h b hb)
theorem budget_wrapLQ {f : C → Nat} {a cq n : Nat} {A : QP G (Adaptive (C × X)) (Ans ⊕ Loot σ) F} (h : A.Budget (Adaptive.cost (fun x => f x.1) a) cq n) :
    (wrapLQ an A).Budget (Adaptive.cost f a) cq n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapLQ]
    refine ⟨cost_bare f a q ▸ h.1, fun b => ?_⟩
    beta_goal
    cases answerL an q b with
    | none => trivial
    | some b => exact cost_bare f a q ▸ ih b (h.2 b)
  | coin d k ih => rw [wrapLQ]; exact fun b hb => ih b (h b hb)
  | meas I k ih => rw [wrapLQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapLQ]; exact ⟨h.1, ih h.2⟩
theorem plain_wrapL {A : QP G (Adaptive (C × X)) (Ans ⊕ Loot σ) F} (h : Plain A) : Plain (wrapLQ an A) := by
  induction A with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapLQ]
    intro a
    beta_goal
    cases answerL an q a with
    | none => trivial
    | some a => exact ih a (h a)
  | coin d k ih => rw [wrapLQ]; exact fun b => ih b (h b)
  | meas I k ih => rw [wrapLQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapLQ]; exact ⟨h.1, ih h.2⟩
theorem wrapL_born (h : XQ → Y) (A : QP G (Adaptive (C × X)) (Ans ⊕ Loot σ) F) : ∀ v, wrapL an (A.born h v) = (wrapLQ an A).born h v := by
  induction A with
  | ret o => exact fun _ => rfl
  | ask c k ih =>
    intro v
    simp only [QP.born, wrapL, wrapLQ]
    congr 1; funext a
    cases answerL an c a with
    | none => rfl
    | some a => exact ih a v
  | coin d k ih => intro v; simp only [QP.born, wrapL, wrapLQ, ih]
  | meas I k ih => intro v; simp only [QP.born, wrapL, wrapLQ, ih]
  | qry u k ih => intro v; simp only [QP.born, wrapLQ, ih]
end Threshold.Moulin.On
