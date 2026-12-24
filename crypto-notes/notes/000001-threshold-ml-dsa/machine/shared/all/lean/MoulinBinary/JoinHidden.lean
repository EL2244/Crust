import MoulinBinary.JoinSure
import MoulinBinary.HiddenStmt
import Moulin.HTop
/-! Secrecy of shares on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- The reductions for machine code: those for the program, on the wrapped adversary. -/
noncomputable def reduceH (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans Guess) : (n k r g : Nat) → Red :=
  Moulin.reduceH (fun e => opened (code e)) room W (wrap tr A)

theorem found_of {w : World Store} {p p' : List (Past Store)} (h : Twins p p') {o} (f : found (codeMachine code) W (w, p') o) :
    found (prog code) W (w, p) o := f.imp_right fun ⟨a, z, b, ⟨x', hx, c, pk, r⟩, e⟩ => by
  obtain ⟨x, hx', t⟩ := h.2 x' hx
  refine ⟨a, z, b, ⟨x, hx', t.1 ▸ c, pk, ?_⟩, e⟩
  unfold Past.Reports at r ⊢; rw [t.1, t.2.2.1, t.2.2.2]; exact r
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hB
theorem found_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans Guess) : ∀ w p p', A.Budget (off B code) 0 →
    Short w → Twins p p' →
    (under O ((A.via (fun s c => stepL (machine B code c.2) W s c.1) (w, p')).bind fun r =>
      .ret (decide (found (codeMachine code) W r.2 r.1)))).E ind ≤
      (under O (((wrap tr A).via (stepL (prog code) W) (w, p)).bind fun r => .ret (decide (found (prog code) W r.2 r.1)))).E ind := by
  induction A with
  | ret o =>
    intro w p p' _ _ t
    simp only [wrap, Prog.via, Prog.bind, under_ret]
    by_cases c : found (codeMachine code) W (w, p') o
    · rw [decide_eq_true c, decide_eq_true (found_of t c)]
    · rw [decide_eq_false c]; exact ind_nonneg _
  | coin d k ih =>
    intro w p p' hA hw t
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w p p' (hA b hb) hw t
  | ask c k ih =>
    intro w p p' hA hw t
    rw [wrap, Prog.via, Prog.via, bind_assoc', bind_assoc', under_bind, under_bind, stepL, stepL, under_map, under_map]
    refine step_le hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s z e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      refine ih a' w' _ _ ((hA.2 a').mono (Nat.sub_le ..)) s ?_
      cases c.1 <;> first | exact t | skip
      cases a <;> cases a' <;> first | exact t | exact z.elim | exact t.add _ fun _ => ⟨rfl, rfl, z⟩
    · simp only [e, Option.elim, Prog.via, Prog.bind, under_ret]
      rw [decide_eq_true (p := found (prog code) W _ default) (.inl f), ind_true]

/-- **No whole share is found, on machine code.** -/
theorem hidden_on (hR : Refines code room Rep) (hT : Tidy code) : HiddenOn B code (reduceH tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := hidden_of (refines_opened hR) W (wrap tr A) q n k r g γ hW hγ hq hn (budget_wrap h1) (budget_wrap h2) (budget_wrap h3)
    (budget_wrap h4) (budget_wrap h5)
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => found_via hB hT hW O A _ _ _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩ ⟨nofun, nofun⟩

end Threshold.Moulin.On
