import MoulinBinary.JoinStep
import Moulin.JTop
/-! Security of machine code, from that of the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
theorem won_view {m m' : Machine XQ Store} (h : m.view = m'.view) (w v o) : won m W w v o = won m' W w v o := by
  have : w.Born m o.1.nat = w.Born m' o.1.nat := by unfold World.Born; rw [h]
  unfold won; rw [this]
theorem wins_eq {C R S F : Type} (st : S → C → Orc (R × S)) (w : S) (wn : F → S → Orc Bool) (A : Prog C R F) : Processor.wins st w wn A =
    (((A.via st w).bind fun r => wn r.1 r.2).run (@lazy _ _ (fun a b => propDecidable (a = b)) (MM.univ Y)) []).Pr (·.1) := by
  have e : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := funext fun _ => funext fun _ => Subsingleton.elim ..
  rw [← e]; rfl
theorem budget_wrap {F : Type} [Inhabited F] {c : Cmd XQ → Nat} {A : Prog (CmdOn ι) Ans F} {n : Nat} (h : A.Budget (fun x => c x.1) n) :
    (wrap tr A).Budget c n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrap]
    refine ⟨h.1, fun a => ?_⟩
    beta_goal
    cases answer tr q a with
    | none => trivial
    | some a => exact ih a (h.2 a)
  | coin d k ih => rw [wrap]; exact fun b hb => ih b (h b hb)

variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hT : Tidy code)
include hB hT
theorem via_le (hW : ∀ d, (W d).Fit) (O : Oracle) (v) (A : Prog (CmdOn ι) Ans Forgery) : ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machine B code c.2) W w c.1) w).bind fun r => won (codeMachine code) W r.2 v r.1)).E ind ≤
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
    refine step_le hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [e, Option.elim, Prog.via, Prog.bind, won, f, if_true, under_ret, ind_true]
      exact Rat.le_refl
/-- The game on the machine is covered by the game on the program. -/
theorem wins_le (hW : ∀ d, (W d).Fit) (v) (A : Prog (CmdOn ι) Ans Forgery) (hA : A.Budget (off B code) 0) :
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w v o) A ≤
      succ (prog code) W v (wrap tr A) := by
  rw [wins_eq]
  unfold succ
  letI : DecidableEq XQ := fun a b => propDecidable (a = b)
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => via_le hB hT hW O v A _ hA ⟨nofun, fun _ => .nil, nofun, nofun⟩

omit hT in
/-- **Security of machine code.** -/
theorem secure_on (hR : Refines code room Rep) (hT : Tidy code) : SecureOn B code (reduce tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := secure_of (refines_opened hR) W (wrap tr A) q n k r g γ hW hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  exact ⟨Rat.le_trans (wins_le hB hT hW _ A h0) s.1, s.2⟩

end Threshold.Moulin.On
