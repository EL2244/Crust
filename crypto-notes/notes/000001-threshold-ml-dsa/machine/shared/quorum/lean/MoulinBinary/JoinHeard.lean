import MoulinBinary.Join
import MoulinBinary.HeardStmt
import Moulin.NTop
/-! The statement on disputes on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- The reduction for machine code: that for the program, on the wrapped adversary. -/
noncomputable def reduceN (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) :
    (n k r g : Nat) → KemAdv := Moulin.reduceN (fun e => opened (code e)) room W (wrap tr (A.map (·.1)))

theorem mem_feed {x : List Nat} (T : Tr) : ∀ t : List (Ev Bytes), .reveal x ∈ (T.feed t).1 → .reveal x ∈ t := by
  induction T with
  | done => intro t h; rw [feed_done] at h; cases h
  | put l k ih => intro t h; rw [feed_put] at h; exact ih t ((List.mem_cons.1 h).resolve_left nofun)
  | get k ih =>
    rintro (_ | ⟨v, t⟩) h
    · cases h
    · rcases leak_or v with ⟨l, rfl⟩ | n
      · exact List.mem_cons_of_mem _ (ih _ t h)
      · rw [feed_mark k n] at h
        exact List.mem_cons.2 ((List.mem_cons.1 h).imp_right (ih _ t))
theorem last_flag (O : Oracle) {w : World Store} (f : w.flag = true) (o : Plea) : 1 ≤ (under O (lastN code W (o, w))).E ind := by
  unfold lastN
  rw [under_map]
  simp only [step]
  split
  · next x _ =>
    have g : Gives O ((codeMachine code).exec .hear ((codeMachine code).blank 0 0) ⟨o.2.1.nat, x.1, x.2, []⟩) _ := events_gives ..
    rw [gives_under (g.map _), decide_eq_true (p := exposed ..) (.inl (by simp only [f, Bool.true_or])), ind_true]
  · rw [under_ret, decide_eq_true (p := exposed ..) (.inl f), ind_true]
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hB
theorem heard_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans (Plea × ι × Caller Entry)) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machine B code c.2) W w c.1) w).bind fun r =>
      (step (machine B code r.1.2) W r.2 (.hear r.1.1.1 r.1.1.2.1)).map
        fun t => decide (off B code (.hear r.1.1.1 r.1.1.2.1, r.1.2) = 0 ∧ exposed W t.2 r.1.1 t.1))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret o.1)).via (step (prog code) W) w).bind (lastN (fun e => opened (code e)) W))).E ind := by
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, lastN, under_map]
    by_cases z : off B code (.hear o.1.1 o.1.2.1, o.2) = 0
    case neg =>
      exact E_le_const _ (E_nonneg _ fun _ => ind_nonneg _) fun _ _ => ind_le_of (E_nonneg _ fun _ => ind_nonneg _) fun c => absurd c.1 z
    refine step_le (c := (.hear o.1.1 o.1.2.1, o.2)) hB hT hW z hw ⟨fun _ => ind_le_one _, fun a a' w' _ k e => ind_le_of (ind_nonneg _) fun c => ?_,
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
    refine step_le hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ e => ?_, fun a w' e f => ?_⟩
    · simp only [e, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [e, Option.elim, Prog.via, Prog.bind]
      exact last_flag O f _

/-- **The statement on disputes, on machine code.** -/
theorem heard_on (hR : Refines code room Rep) (hT : Tidy code) : HeardOn B code (reduceN tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := heard_of (refines_opened hR) W (wrap tr (A.map (·.1))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => heard_via hB hT hW O A _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩

end Threshold.Moulin.On
