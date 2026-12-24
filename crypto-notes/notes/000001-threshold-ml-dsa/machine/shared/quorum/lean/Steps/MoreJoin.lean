import Steps.MoreStmt
import Steps.Join
import AdaptiveBinary.SeedJoin
import Adaptive.ManyT
/-! Steps of the further games. -/
namespace Threshold.Moulin.Free
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor On

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr} {X : Callee ι Entry}
  {W : Num → Com} (hX : Plays B code X) (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hX hB hT
theorem heard_via' (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machineBy code X c.2) W w c.1) w).bind fun r =>
      (step (machineBy code X r.1.2) W r.2 (.hear r.1.1.1 r.1.1.2.1)).map
        fun t => decide (off B code (.hear r.1.1.1 r.1.1.2.1, r.1.2) = 0 ∧ exposed W t.2 r.1.1 t.1))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret o.1)).via (step (prog code) W) w).bind (lastN (fun e => opened (code e)) W))).E ind := by
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, lastN, under_map]
    by_cases z : off B code (.hear o.1.1 o.1.2.1, o.2) = 0
    case neg =>
      exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun _ _ => ind_le_of (E_nonneg _ fun _ => ind_nonneg _) fun c => absurd c.1 z
    refine step_le' (c := (.hear o.1.1 o.1.2.1, o.2)) hX hB hT hW z hw ⟨fun _ => ind_le_one _, fun a a' w' _ k e => ind_le_of (ind_nonneg _) fun c => ?_,
      fun a w' _ f => by rw [decide_eq_true (p := exposed ..) (.inl f), ind_true]⟩
    rw [decide_eq_true (p := exposed ..) (c.2.imp_right (And.imp_right (Or.imp_left fun ⟨c1, c2, l', e', c3⟩ => ⟨c1, c2, ?_⟩))), ind_true]
    obtain rfl : a' = .seen l' := e'
    cases a with
    | y _ => exact k.elim
    | seen l =>
      rw [answer_seen rfl] at e
      split at e
      · cases e
      · exact ⟨l, rfl, c3.imp (fun q => k.1.symm ▸ q) fun ⟨x, m, n⟩ => ⟨x, mem_feed _ l (Ans.seen.inj (Option.some.inj e) ▸ m), n⟩⟩
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [e, Option.elim, Prog.via, Prog.bind]
      exact last_flag O f _
theorem fix_le' {O : Oracle} {c : CmdOn ι} {w : World Store} {g g' x} (cu : Upto (2 ^ 20) x) (hW : ∀ d, (W d).Fit) (hc : off B code c = 0)
    (hw : Short w) (h : Owes tr c g g') :
    (under O (step ((machineBy code X c.2).fix x) W w c.1)).E g ≤ (under O (step ((prog code).fix x) W w c.1)).E g' := by
  by_cases n : ∀ p, c.1 ≠ .make p
  · rw [fix_off _ _ _ _ n, fix_off _ _ _ _ n]; exact step_le' hX hB hT hW hc hw h
  obtain ⟨q, y⟩ := c
  obtain ⟨p, n⟩ := Classical.not_forall.1 n
  cases (Classical.not_not.1 n : q = .make p)
  refine Rat.le_trans ?_ (fix_le hB hT cu hW hc hw (owes_cap rfl h))
  simp only [step, see_fix]
  split
  · rw [under_coin, under_coin]; exact E_mono _ fun _ => exec_cap hX h.le y .make _ ⟨[], [], [], x⟩ _
  · rw [under_ret, under_ret]; exact Rat.le_refl
theorem fixes0' (O : Oracle) (x) (cu : Upto (2 ^ 20) x) :
    Steps O (off B code) (answer tr) (fun W s c => step0 ((machineBy code X c.2).fix x) W s c.1) (step0 ((prog code).fix x)) where
  nil _ := answer_nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [step0, under_map]
    exact fix_le' hX hB hT cu hW hc hw ⟨fun _ => h1 _, fun a a' w z _ e => h2 a a' w _ z e, fun a w e f => h3 a w _ e f⟩
theorem fixesT' (O : Oracle) (K : Clock) (x) (cu : Upto (2 ^ 20) x) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepT ((machineBy code X c.2).fix x) W K s c.1) (stepT ((prog code).fix x) · K) where
  nil := (stepsT hB hT O K).nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    have on := inner_on (B := B) (code := code) (tr := tr) (C := K) (w := s.1) (t := s.2) (c := c)
    simp only [stepT_eq, ticking]
    cases e : inner K s.1 s.2 c.1 with
    | none => simp only [under_ret]; exact h2 _ _ _ _ hw (on.1 e)
    | some q =>
      dsimp only
      rw [under_map, under_map]
      exact fix_le' (c := (q, c.2)) hX hB hT cu hW ((on.2 q e).1.trans hc) hw
        ⟨fun _ => h1 _, fun a a' w z _ v => h2 a a' w _ z ((on.2 q e).2 ▸ v), fun a w v f => h3 a w _ ((on.2 q e).2 ▸ v) f⟩
theorem stepsMT' (O : Oracle) (K : Clock) :
    Steps O (offT B code) (answerT tr) (fun W s c => stepMT (machineBy code X c.2) K W s c.1) (stepMT (prog code) K) where
  nil := (stepsT hB hT O K).nil
  le W s c g g' hW hc hw h1 h2 h3 := by
    simp only [stepMT, under_map]
    exact (stepsT' hX hB hT O K).le W (s.1, s.2.1) c _ _ hW hc hw (fun _ => h1 _) (fun a a' w _ z e => h2 a a' w _ z e) fun a w _ e f => h3 a w _ e f
end Threshold.Moulin.Free
