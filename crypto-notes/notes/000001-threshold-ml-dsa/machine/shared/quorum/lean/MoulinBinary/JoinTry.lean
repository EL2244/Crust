import MoulinBinary.Join
import MoulinBinary.LockedStmt
import Moulin.LkTry
/-! Last calls with streams, on machine code and on the program. -/
namespace Threshold.Moulin.On
open Skel hiding upd
open Skel.Dist Classical Lang Orc Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {W : Num → Com} {e : Entry} {pts : Nat → List Fields.FP → List Bytes}
variable (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (he : e ≠ .make)
include hB he
/-- The machine gives the list of the program, unless a call of the program faults. -/
theorem try_gives (O : Oracle) {w : World Store} (hw : Short w) : ∀ o : List (TryOn ι),
    (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) → ∀ l, Gives O (tries (prog code) w e pts (o.map (·.1))) l →
    (∃ y ∈ l, y.2.2.1 = []) ∨ Gives O (triesOn B code w e pts o) l
  | [], _, _, g => .inr g
  | x :: o, z, l, g => by
    have ih := try_gives O hw o fun y m => z y (List.mem_cons_of_mem _ m)
    obtain ⟨hH, hl⟩ := fit_of (i := x.2.1) (H := x.2.2) (z x List.mem_cons_self)
    rw [List.map_cons, tries] at g
    rw [triesOn, tries]
    cases f : w.procs[x.1.1]? with
    | none => rw [f] at g; exact (ih l g).imp_right fun k => Gives.bind (x := []) rfl (k.map _)
    | some P =>
      rw [f] at g
      obtain ⟨t, g1, g⟩ := Gives.bind_iff.1 g
      obtain ⟨ys, g5, g⟩ := Gives.bind_iff.1 g
      obtain ⟨l', g2, g⟩ := Gives.bind_iff.1 g
      cases g
      have hP := hw.procs P (List.mem_of_getElem? f)
      have hc := holds_call (hB x.2.1) hH O e (s := P.store) (c := x.1.2.1.nat) (d := x.1.2.2.1.nat) (x := []) (y := []) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hP.1.mono (by omega)
        · exact hP.2.mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact (hl _ (by simp)).mono (by omega)
        · exact Upto.nil
        · exact Upto.nil) fun c => absurd c he
      rw [← g1.unique (events_gives ..)] at hc
      by_cases bad : t.any (·.isFault) = true
      · exact .inl ⟨_, List.mem_cons_self, if_pos bad⟩
      have hn : Ev.fault ∉ t := fun m => bad (List.any_eq_true.2 ⟨_, m, rfl⟩)
      obtain ⟨u, g3, -, k⟩ := hc hn
      have g4 : Gives O ((machine B code x.2).exec e P.store ⟨x.1.2.1.nat, x.1.2.2.1.nat, [], []⟩) (settle P.store u) := g3.map _
      refine (ih l' g2).imp (fun ⟨y, m, c⟩ => ⟨y, List.mem_cons_of_mem _ m, c⟩) fun c => ?_
      rw [← (same_marks k hn).2.1, ← (same_marks k hn).2.2.1]
      exact Gives.bind (x := [_]) (g4.bind (g5.bind rfl)) (c.map _)
/-- v and v' are the verdicts on the machine and on the program. -/
theorem try_via (hT : Tidy code) (hW : ∀ d, (W d).Fit) (O : Oracle) (v : List (TryOn ι) → World Store → _ → Bool)
    (v' : List Try → World Store → _ → Bool)
    (h1 : ∀ o w l, v o w l = true → (∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0) ∧ v' (o.map (·.1)) w l = true)
    (h2 : ∀ o w l, w.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) → v' o w l = true) (A : Prog (CmdOn ι) Ans (List (TryOn ι))) :
    ∀ w, A.Budget (off B code) 0 → Short w →
    (under O ((A.via (fun w c => step (machine B code c.2) W w c.1) w).bind fun r =>
      (triesOn B code r.2 e pts (r.1.take 128)).map (v (r.1.take 128) r.2))).E ind ≤
      (under O (((wrap tr (A.bind fun o => .ret (o.map (·.1)))).via (step (prog code) W) w).bind fun r =>
        (tries (prog code) r.2 e pts (r.1.take 128)).map (v' (r.1.take 128) r.2))).E ind := by
  have le : ∀ {a : Bool} {x : Rat}, 0 ≤ x → (a = true → 1 ≤ x) → ind a ≤ x := fun {a _} h0 h => by
    cases a
    · exact h0
    · exact h rfl
  induction A with
  | ret o =>
    intro w _ hw
    simp only [wrap, Prog.via, Prog.bind, under_map, ← List.map_take]
    generalize o.take 128 = o
    have g := tries_gives (w := w) O (fun e => opened (code e)) e pts (o.map (·.1))
    rw [gives_under g]
    by_cases z : ∀ x ∈ o, off B code (.call x.1.1 e x.1.2.1 x.1.2.2.1, x.2) = 0
    case neg => exact E_le_const _ (ind_nonneg _) fun _ _ => le (ind_nonneg _) fun c => absurd (h1 _ _ _ c).1 z
    rcases try_gives hB he O hw o z _ g with k | k
    · rw [h2 _ _ _ (.inr k), ind_true]
      exact E_le_const _ zero_le_one' fun _ _ => ind_le_one _
    · rw [gives_under k]
      exact le (ind_nonneg _) fun c => by rw [(h1 _ _ _ c).2, ind_true]
  | coin d k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind, under_coin]
    exact E_mono_supp fun b hb => ih b w (hA b hb) hw
  | ask c k ih =>
    intro w hA hw
    simp only [wrap, Prog.via, Prog.bind]
    rw [bind_assoc', bind_assoc', under_bind, under_bind]
    refine step_le hB hT hW (Nat.le_zero.1 hA.1) hw
      ⟨fun r => E_le_const _ zero_le_one' fun b _ => ind_le_one b, fun a a' w' s _ f => ?_, fun a w' f g => ?_⟩
    · simp only [f, Option.elim]
      exact ih a' w' ((hA.2 a').mono (Nat.sub_le ..)) s
    · simp only [f, Option.elim, Prog.via, Prog.bind, under_map]
      rw [gives_under (tries_gives ..), h2 _ _ _ (.inl g), ind_true]

end Threshold.Moulin.On
