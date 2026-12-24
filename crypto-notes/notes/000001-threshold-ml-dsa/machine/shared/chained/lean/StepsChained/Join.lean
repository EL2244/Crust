import StepsChained.Stmt
import Steps.KeptFacts
import MoulinBinary.JoinClockQ
import MoulinBinary.JoinQ
import MoulinBinary.JoinSure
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
  cases q
  case xof => simp only [step, under_ask, under_ret]; exact Rat.le_refl
  case claim => exact pass _
  case copy => exact pass _
  case make =>
    simp only [step]
    split
    · rw [under_coin, under_coin]; exact E_mono _ fun ys => exec_cap hX hg x _ _ _ _
    · exact pass _
  all_goals
    simp only [step]
    split
    · first
      | (split; exact exec_cap hX hg x _ _ _ _; exact pass _)
      | exact exec_cap hX hg x _ _ _ _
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
  | some e =>
    refine Rat.le_trans (step_cap hX h.le c.2 c.1) (step_le hB hT hW hc hw ⟨fun r => ?_, fun a a' w s k z => ?_, h.stop⟩)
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

theorem via_le (hW : ∀ d, (W d).Fit) (O : Oracle) (v) (A : Prog (CmdOn ι) Ans Forgery) : ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machineBy code X c.2) W w c.1) w).bind fun r => won (codeMachine code) W r.2 v r.1)).E ind ≤
      (under O (((wrap tr A).via (step (prog code) W) w).bind fun r => won (prog code) W r.2 v r.1)).E ind := by
  induction A with
  | ret o =>
    intro w _ _
    simp only [wrap, Prog.via, Prog.bind]
    exact le_of_eq' (by rw [won_view (m := codeMachine code) (m' := prog code) rfl])
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [e, Option.elim, Prog.via, Prog.bind, won, f, if_true, under_ret, ind_true]
      exact Rat.le_refl
/-- The game on the machine is covered by the game on the program. -/
theorem wins_le (hW : ∀ d, (W d).Fit) (v) (A : Prog (CmdOn ι) Ans Forgery) (hA : A.Budget (off B code) 0) :
    Processor.wins (fun w c => step (machineBy code X c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w v o) A ≤
      succ (prog code) W v (wrap tr A) := by
  rw [wins_eq]
  unfold succ
  letI : DecidableEq XQ := fun a b => propDecidable (a = b)
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => via_le hX hB hT hW O v A _ hA ⟨nofun, fun _ => .nil, nofun, nofun⟩
omit hT
variable {C : Clock} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
theorem secure_on (hR : Refines code room Rep) (hT : Tidy code) : Secure B code (machineBy code X) (On.reduce tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := secure_of (refines_opened hR) W (wrap tr A) q n k r g γ hW hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  exact ⟨Rat.le_trans (wins_le hX hB hT hW _ A h0) s.1, s.2⟩
theorem time_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (v) (A : Prog (TimedOn ι) Ans Forgery) : ∀ w t,
    A.Budget (offT B code) 0 → Short w →
    (under O ((A.via (fun s c => ticking C (step (machineBy code X c.2) W) s c.1) (w, t)).bind fun r => wonT (codeMachine code) W C v r.1 r.2)).E ind ≤
      (under O (((wrapT tr A).via (ticking C (step (prog code) W)) (w, t)).bind fun r => wonT (prog code) W C v r.1 r.2)).E ind := by
  induction A with
  | ret o => exact fun _ _ _ _ => Rat.le_refl
  | coin d k ih =>
    intro w t hA hw
    simp only [wrapT, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w t (hA b hb) hw
  | ask c k ih =>
    intro w t hA hw
    have on := inner_on (B := B) (code := code) (tr := tr) (C := C) (w := w) (t := t) (c := c)
    rw [wrapT, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind, ticking, ticking]
    dsimp only
    cases e : inner C w t c.1 with
    | none =>
      simp only [under_ret, on.1 e, Option.elim]
      exact ih _ w _ ((hA.2 _).mono (Nat.sub_le ..)) hw
    | some q =>
      dsimp only
      rw [under_map, under_map]
      refine step_le' (c := (q, c.2)) hX hB hT hW ((on.2 q e).1.trans (Nat.le_zero.1 hA.1)) hw
        ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ z => ?_, fun a w' z f => ?_⟩
      · simp only [← (on.2 q e).2, z, Option.elim]
        exact ih a' w' _ ((hA.2 a').mono (Nat.sub_le ..)) s
      · simp only [← (on.2 q e).2, z, Option.elim, Prog.via, Prog.bind, wonT, f, if_true, under_ret, ind_true]
        exact Rat.le_refl
theorem wins_leT (hT : Tidy code) (hW : ∀ d, (W d).Fit) (A : Prog (TimedOn ι) Ans Forgery) (h0 : A.Budget (offT B code) 0) :
    Processor.wins (fun s c => stepT (machineBy code X c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A ≤
      ((((wrapT tr A).via (stepT (prog code) W C) (start _, {})).bind fun s => wonT (prog code) W C Fips.verify s.1 s.2).run
        (lazy (MM.univ Y)) []).Pr (·.1) := by
  simp only [Processor.wins, stepT_eq]
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => time_via hX hB hT hW O _ A _ _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩
theorem secure_onT (hR : Refines code room Rep) (hT : Tidy code) : SecureT B code (machineBy code X) (On.reduceT tr code room) := by
  intro W C A q n k r g γ hW hC hγ hq hn h0 h1 h2 h3 h4 h5
  have s := secureT_of (refines_opened hR) W C (wrapT tr A) q n k r g γ hW hC hγ hq hn (budget_wrapT h1) (budget_wrapT h2) (budget_wrapT h3)
    (budget_wrapT h4) (budget_wrapT h5)
  exact ⟨Rat.le_trans (wins_leT hX hB hT hW A h0) s.1, s.2⟩
theorem lost_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans Unit) : ∀ w p p', A.Budget (off B code) 0 →
    Short w → Twins p p' →
    (under O ((A.via (fun s c => stepL (machineBy code X c.2) W s c.1) (w, p')).bind fun r => lost W (codeMachine code) r.2)).E ind ≤
      (under O (((wrap tr A).via (stepL (prog code) W) (w, p)).bind fun r => lost W (prog code) r.2)).E ind := by
  induction A with
  | ret o => exact fun w p p' _ _ t => On.lost_le O w t
  | coin d k ih =>
    intro w p p' hA hw t
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w p p' (hA b hb) hw t
  | ask c k ih =>
    intro w p p' hA hw t
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind, stepL, stepL, under_map, under_map]
    refine step_le' hX hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s z e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      refine ih a' w' _ _ ((hA.2 a').mono (Nat.sub_le ..)) s ?_
      cases c.1 <;> first | exact t | skip
      cases a <;> cases a' <;> first | exact t | exact z.elim | exact t.add _ fun _ => ⟨rfl, rfl, z⟩
    · simp only [e, Option.elim, Prog.via, Prog.bind, lost, f, if_true, under_ret, ind_true]
      exact Rat.le_refl
theorem sure_on (hR : Refines code room Rep) (hT : Tidy code) : Sure B code (machineBy code X) (On.reduceS tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := sure_of (refines_opened hR) W (wrap tr A) q n k r g γ hW hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ =>
    lost_via hX hB hT hW O A _ _ _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩ ⟨nofun, nofun⟩
open Skel.Q
theorem secure_onQ (hR : Refines code room Rep) (hT : Tidy code) :
    SecureQ B code (machineBy code X) (On.reduceQ tr code room) := by
  intro G W A x q n k r g γ hW hγ hq hn hp h0 h1 h2 h3 h4 h5
  have s := secureQ_of (refines_opened hR) G W (wrapQ tr A) q n k r g γ hW hγ hq hn (plain_wrap hp) (budgetQ_wrap h1) (budgetQ_wrap h2)
    (budgetQ_wrap h3) (budgetQ_wrap h4) (budgetQ_wrap h5)
  have w := wins_le hX hB hT hW Fips.verify (A.den fun U => (asXof U).mapQ (·, x))
    ((budget_bind (lift_free x _) fun t => born_free t h0 _).mono (Nat.le_refl _))
  have e : wrap tr (A.den fun U => (asXof U).mapQ (·, x)) = (wrapQ tr A).den asXof := by
    unfold QP.den
    rw [wrap_lift]
    simp only [wrap_born]
  rw [e] at w
  obtain ⟨⟨z₀, s1⟩, s2⟩ := s
  refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
  obtain ⟨z₁, s3⟩ := s1 z a b
  exact ⟨z₁, fun z' a' b' => Rat.le_trans w (s3 z' a' b')⟩
theorem secure_onTQ (hR : Refines code room Rep) (hT : Tidy code) :
    SecureTQ B code (machineBy code X) (On.reduceTQ tr code room) := by
  intro G W C A x q n k r g γ hW hC hγ hq hn hp h0 h1 h2 h3 h4 h5
  have s := secureTQ_of (refines_opened hR) G W C (wrapTQ tr A) q n k r g γ hW hC hγ hq hn (plain_wrapT hp) (budgetQ_wrapT h1)
    (budgetQ_wrapT h2) (budgetQ_wrapT h3) (budgetQ_wrapT h4) (budgetQ_wrapT h5)
  have w := wins_leT (C := C) hX hB hT hW (A.den fun U => (asXof U).mapQ (.base ·, x))
    ((budget_bind (lift_freeT x _) fun t => born_freeT t h0 _).mono (Nat.le_refl _))
  have e : wrapT tr (A.den fun U => (asXof U).mapQ (.base ·, x)) = (wrapTQ tr A).den fun U => (asXof U).mapQ .base := by
    unfold QP.den
    rw [wrapT_lift]
    simp only [wrapT_born]
  rw [e] at w
  obtain ⟨⟨z₀, s1⟩, s2⟩ := s
  refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
  obtain ⟨z₁, s3⟩ := s1 z a b
  exact ⟨z₁, fun z' a' b' => Rat.le_trans w (s3 z' a' b')⟩

end Threshold.Moulin.Free
