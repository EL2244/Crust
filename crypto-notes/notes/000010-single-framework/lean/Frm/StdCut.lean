import Frm.StdMain
import Frm.PreMain
import Frm.RunRel
namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb In Sl X O Out HX HY A C : Type} {ε : Rat}

/-- The program that stops at once on d or more values. -/
def Prg.cut (Γ : Prg Pt Pb In Sl X O HX HY) (d : Nat) : Prg Pt Pb In Sl X O HX HY :=
  { Γ with next := fun a p m vs => if d ≤ vs.length then .ret none else Γ.next a p m vs }
/-- The program stops on d or more values, possibly after calls of H. -/
def Prg.Stops (Γ : Prg Pt Pb In Sl X O HX HY) (d : Nat) : Prop := ∀ a p m vs, d ≤ vs.length → All (· = none) (Γ.next a p m vs)

theorem E_all {α : Type} {q : α → Prop} {uY : List HY} {h : HP HX HY α} (a : All q h) (τ) {G G' : α × Table HX HY → Rat}
    (e : ∀ o τ', q o → G (o, τ') = G' (o, τ')) : (h.prog.run (lazy uY) τ).E G = (h.prog.run (lazy uY) τ).E G' := by
  induction h generalizing τ with
  | ret x => simp only [HP.prog, E_ret]; exact e _ _ a
  | ask x k ih => simp only [HP.prog, E_ask]; exact E_congr _ fun r => ih r.1 (a _) r.2

/-- Calls of H before the program stops do not raise the ideal execution: the ideal value of Γ is at most that of the cut program. -/
theorem ideal_cut {Γ : Prg Pt Pb In Sl X O HX HY} {d : Nat} (h : Γ.Stops d) (P : Pol Pt) (x0 : X) {uY : List HY} (hY : uY ≠ [])
    (S : Src Pt Pb X A C) : Le 0 (ideal Γ P x0 uY S) (ideal (Γ.cut d) P x0 uY S) := by
  refine Pre.le_ghost (M := ESt Pt Pb In Sl X O × S.σ × Table HX HY) (fun l => .pure l) (fun l r c => l = r ∧ c = 0) 0
    (fun f : ESt Pt Pb In Sl X O × S.σ × Table HX HY → Rat => ∀ e s, Std.Stable uY fun τ => f (e, (s, τ)))
    (fun _ _ _ z => z.2 ▸ Rat.le_refl) (fun α T g e s => Std.stable_on S (exec Γ P x0) hY T g e s) (fun f f' _ k => ?_)
    fun m s c q z f f' good _ k => ?_
  · rw [Rat.add_zero]
    exact E_mono _ fun s => by have := k s s 0 ⟨rfl, rfl⟩; rwa [E_pure, Rat.add_zero] at this
  obtain ⟨rfl, rfl⟩ := z
  have k : ∀ r, f r ≤ f' r := fun r => by have := k r.1 r.2 r.2 0 ⟨rfl, rfl⟩; rwa [E_pure, Rat.add_zero] at this
  rw [Rat.add_zero]
  refine Rat.le_trans (le_of_eq' ((E_pure _ _).trans ?_)) (E_mono _ k)
  obtain ⟨e, σ, τ⟩ := m
  rcases q with (_ | _ | _) | (_ | _ | _ | ⟨a, x⟩) | _ <;> try rfl
  refine (E_map _ _ _).trans ((on_l (exec Γ P x0) _ _ _ _ _).trans
    (Eq.trans ?_ ((E_map _ _ _).trans (on_l (exec (Γ.cut d) P x0) _ _ _ _ _)).symm))
  have n : (Γ.cut d).name a x = Γ.name a x := rfl
  have g : (Γ.cut d).G a = Γ.G a := rfl
  simp only [exec, n, g]
  split
  · next m' vs p _ _ =>
    by_cases l : d ≤ vs.length
    · have i := fun (u : Prog HX HY (Option ((Nat → X) → O))) G =>
        E_inR (st := (S.par (oracle uY)).hon) (s1 := lazy uY) (fun τ => (σ, τ)) (fun s q G => E_map _ _ _) u τ G
      refine ((E_run_map _ _ _ _ _).trans (i _ _)).trans (Eq.trans ?_ ((E_run_map _ _ _ _ _).trans (i _ _)).symm)
      rw [show (Γ.cut d).next a p m' vs = .ret none from if_pos l]
      refine (E_all (h a p m' vs l) τ (G' := fun r => f (.inr (.inl (.val none)), (e, (σ, r.2)))) fun o τ' z => by subst z; rfl).trans ?_
      exact (Std.ghost (good _ e σ) _ τ).trans (by simp only [HP.prog, Prog.run]; exact (E_pure _ _).symm)
    · rw [show (Γ.cut d).next a p m' vs = Γ.next a p m' vs from if_neg l]; rfl
  · rfl

theorem trace_cut (Γ : Prg Pt Pb In Sl X O HX HY) (d : Nat) (a p m v) : ∀ j vs, j + vs.length ≤ d →
    trace (Γ.cut d) a p m v j vs = trace Γ a p m v j vs
  | 0, _, _ => rfl
  | j + 1, vs, h => by
    simp only [trace]
    rw [show (Γ.cut d).next a p m vs = Γ.next a p m vs from if_neg (by omega)]
    congr 1; funext o
    cases o with
    | none => rfl
    | some φ => exact trace_cut Γ d a p m v j _ (by simp; omega)

/-- **Simulation from the output for a program that may call H before it stops.** -/
theorem Std.sim_realizes_stop {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim}
    (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hd : Γ.Stops d) (hs : Shape (Γ.cut d) idx d)
    (h : OutSim Γ F D mk idx d uY sim ε) :
    Realizes (n * ε) (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n)) (simStd Γ P mk idx n sim) (F.res P Γ.once uY) :=
  Le.zero_trans (ideal_cut hd P x0 hY _) (sim_realizes (Γ := Γ.cut d) P x0 n hY hε hs
    ⟨fun k a m τ u v => trace_cut Γ d _ _ _ _ d [] (Nat.le_refl _) ▸ h.key k a m τ u v,
      fun k a g W m τ u v => by simpa only [trace_cut Γ d _ _ _ _ d [] (Nat.le_refl _)] using h.slot k a g W m τ u v⟩)

end Frm
