import MoulinBinary.Join
import MoulinBinary.ClockStmt
import Moulin.TTop
/-! Security of machine code with a clock, from that of the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
def answerT : TimedOn ι → Ans → Option Ans
  | (.tick _, _), a => some a
  | (.base c, x), a => answer tr (c, x) a
/-- As wrap. -/
def wrapT : Prog (TimedOn ι) Ans Forgery → Prog (Timed XQ) Ans Forgery
  | .ret o => .ret o
  | .ask c k => .ask c.1 fun a => (answerT tr c a).elim (.ret default) fun a => wrapT (k a)
  | .coin d k => .coin d fun b => wrapT (k b)
noncomputable def reduceT (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock)
    (A : Prog (TimedOn ι) Ans Forgery) : (n k r g : Nat) → Red := Moulin.reduceT (fun e => opened (code e)) room W C (wrapT tr A)

variable {tr} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {W : Num → Com} {C : Clock}
  {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
theorem budget_wrapT {c : Timed XQ → Nat} {A : Prog (TimedOn ι) Ans Forgery} {n : Nat} (h : A.Budget (fun x => c x.1) n) :
    (wrapT tr A).Budget c n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapT]
    refine ⟨h.1, fun a => ?_⟩
    beta_goal
    cases answerT tr q a with
    | none => trivial
    | some a => exact ih a (h.2 a)
  | coin d k ih => rw [wrapT]; exact fun b hb => ih b (h b hb)
theorem inner_on {w : World Store} {t : Time} {c : TimedOn ι} :
    (inner C w t c.1 = none → answerT tr c (.seen []) = some (.seen [])) ∧
      ∀ q, inner C w t c.1 = some q → off B code (q, c.2) = offT B code c ∧ answer tr (q, c.2) = answerT tr c := by
  obtain ⟨c, i, H⟩ := c
  cases c with
  | tick d => exact ⟨fun _ => rfl, nofun⟩
  | base c =>
    refine ⟨fun _ => answer_nil, fun q e => ?_⟩
    cases c with
    | call h en inp msg =>
      simp only [inner] at e
      split at e
      · split at e <;> cases e
        exact ⟨rfl, rfl⟩
      · cases e
    | start p en d a b inp seed =>
      cases e
      exact ⟨by simp only [off, offT, unfit, stamp, List.all_cons, List.length_append, List.length_map, List.length_range, List.length_replicate], rfl⟩
    | _ => cases e; exact ⟨rfl, rfl⟩

variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hB
theorem time_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (v) (A : Prog (TimedOn ι) Ans Forgery) : ∀ w t,
    A.Budget (offT B code) 0 → Short w →
    (under O ((A.via (fun s c => ticking C (step (machine B code c.2) W) s c.1) (w, t)).bind fun r => wonT (codeMachine code) W C v r.1 r.2)).E ind ≤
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
      refine step_le (c := (q, c.2)) hB hT hW ((on.2 q e).1.trans (Nat.le_zero.1 hA.1)) hw
        ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ z => ?_, fun a w' z f => ?_⟩
      · simp only [← (on.2 q e).2, z, Option.elim]
        exact ih a' w' _ ((hA.2 a').mono (Nat.sub_le ..)) s
      · simp only [← (on.2 q e).2, z, Option.elim, Prog.via, Prog.bind, wonT, f, if_true, under_ret, ind_true]
        exact Rat.le_refl

theorem wins_leT (hT : Tidy code) (hW : ∀ d, (W d).Fit) (A : Prog (TimedOn ι) Ans Forgery) (h0 : A.Budget (offT B code) 0) :
    Processor.wins (fun s c => stepT (machine B code c.2) W C s c.1) (start _, {}) (wonT (codeMachine code) W C Fips.verify) A ≤
      ((((wrapT tr A).via (stepT (prog code) W C) (start _, {})).bind fun s => wonT (prog code) W C Fips.verify s.1 s.2).run
        (lazy (MM.univ Y)) []).Pr (·.1) := by
  simp only [Processor.wins, stepT_eq]
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => time_via hB hT hW O _ A _ _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩

/-- **Security of machine code with a clock.** -/
theorem secure_onT (hR : Refines code room Rep) (hT : Tidy code) : SecureOnT B code (reduceT tr code room) := by
  intro W C A q n k r g γ hW hC hγ hq hn h0 h1 h2 h3 h4 h5
  have s := secureT_of (refines_opened hR) W C (wrapT tr A) q n k r g γ hW hC hγ hq hn (budget_wrapT h1) (budget_wrapT h2) (budget_wrapT h3)
    (budget_wrapT h4) (budget_wrapT h5)
  exact ⟨Rat.le_trans (wins_leT hB hT hW A h0) s.1, s.2⟩

end Threshold.Moulin.On
