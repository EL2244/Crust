import MoulinBinary.Join
import MoulinBinary.AlignedStmt
import Moulin.ATop
/-! The statement on shares in phases on machine code, from that on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {room : E2E.Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Store → Prop}
/-- The reduction for machine code: that for the program, on the wrapped adversary. -/
noncomputable def reduceA (tr : ι → Entry → Processor.Place → List Nat → Tr) (code : Entry → Lang.Proc)
    (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (A : Prog (CmdOn ι) Ans (List (LastOn ι))) :
    (n k r g : Nat) → KemAdv := Moulin.reduceA (fun e => opened (code e)) room W (wrap tr (A.map (List.map (·.1))))

variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i))
include hB
/-- The machine gives the list of the program, unless a call of the program faults. -/
theorem on_gives (O : Oracle) {w : World Store} (hw : Short w) : ∀ o : List (LastOn ι),
    (∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) → ∀ l, Gives O (answers (prog code) w (o.map (·.1))) l →
    (∃ y ∈ l, y.2.2 = []) ∨ Gives O (answersOn B code w o) l
  | [], _, _, g => .inr g
  | x :: o, z, l, g => by
    have ih := on_gives O hw o fun y m => z y (List.mem_cons_of_mem _ m)
    obtain ⟨hH, hl⟩ := fit_of (i := x.2.1) (H := x.2.2) (z x List.mem_cons_self)
    rw [List.map_cons, answers] at g
    rw [answersOn, answers]
    cases e : w.procs[x.1.1]? with
    | none => rw [e] at g; exact (ih l g).imp_right fun k => Gives.bind (x := []) rfl (k.map _)
    | some P =>
      rw [e] at g
      obtain ⟨t, g1, g⟩ := Gives.bind_iff.1 g
      obtain ⟨l', g2, g⟩ := Gives.bind_iff.1 g
      cases g
      have hP := hw.procs P (List.mem_of_getElem? e)
      have hc := holds_call (hB x.2.1) hH O .phase (s := P.store) (c := x.1.2.1.nat) (d := x.1.2.2.nat) (x := []) (y := []) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP.1.mono (by omega)
        · exact hP.2.mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact Upto.nil
        · exact Upto.nil) nofun
      rw [← g1.unique (events_gives ..)] at hc
      by_cases bad : t.any (·.isFault) = true
      · exact .inl ⟨_, List.mem_cons_self, if_pos bad⟩
      have hn : Ev.fault ∉ t := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
      obtain ⟨u, g3, -, k⟩ := hc hn
      have g4 : Gives O ((machine B code x.2).exec .phase P.store ⟨x.1.2.1.nat, x.1.2.2.nat, [], []⟩) (settle P.store u) := g3.map _
      refine (ih l' g2).imp (fun ⟨y, m, c⟩ => ⟨y, List.mem_cons_of_mem _ m, c⟩) fun c => ?_
      rw [← (same_marks k hn).2.1, ← (same_marks k hn).2.2.1]
      exact Gives.bind (x := [_]) (g4.bind rfl) (c.map _)
theorem aligned_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (A : Prog (CmdOn ι) Ans (List (LastOn ι))) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machine B code c.2) W w c.1) w).bind fun r => (answersOn B code r.2 (r.1.take 128)).map fun l =>
      decide ((∀ x ∈ r.1.take 128, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0) ∧ astray W r.2 ((r.1.take 128).map (·.1)) l))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret (o.map (·.1)))).via (step (prog code) W) w).bind (lastA (fun e => opened (code e)) W))).E ind := by
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, lastA, under_map, ← List.map_take]
    generalize o.take 128 = o
    have g := answers_gives (w := w) O (fun e => opened (code e)) (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 .phase x.1.2.1 x.1.2.2, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => ind_le_of (ind_nonneg _) fun c => absurd c.1 z
    rcases on_gives hB O hw o z _ g with k | k
    · rw [decide_eq_true (p := astray ..) (.inr (.inl k)), ind_true]
      exact E_le_const _ zero_le_one' fun _ _ => ind_le_one _
    · rw [gives_under k]
      exact ind_le_of (ind_nonneg _) fun c => by rw [decide_eq_true c.2, ind_true]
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
    · simp only [e, Option.elim, Prog.via, Prog.bind, lastA, under_map]
      rw [gives_under (answers_gives ..), decide_eq_true (p := astray ..) (.inl f), ind_true]

/-- **The statement on shares in phases, on machine code.** -/
theorem aligned_on (hR : Refines code room Rep) (hT : Tidy code) : AlignedOn B code (reduceA tr code room) := by
  intro W A q n k r g γ hW hγ hq hn h0 h1 h2 h3 h4 h5
  have s := aligned_of (refines_opened hR) W (wrap tr (A.map (List.map (·.1)))) q n k r g γ hW hγ hq hn (budget_wrap (budget_map h1 _))
    (budget_wrap (budget_map h2 _)) (budget_wrap (budget_map h3 _)) (budget_wrap (budget_map h4 _)) (budget_wrap (budget_map h5 _))
  refine ⟨Rat.le_trans ?_ s.1, s.2⟩
  exact lazy_le_of_under E2E.PF.univ_ne _ _ [] ind ind fun O _ => aligned_via hB hT hW O A _ h0 ⟨nofun, fun _ => .nil, nofun, nofun⟩

end Threshold.Moulin.On
