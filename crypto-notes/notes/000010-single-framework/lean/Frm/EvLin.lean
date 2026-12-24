import Frm.StdMain
import Frm.CmaAbs
namespace Frm.Ev
open Skel Skel.Prog Skel.Dist Comp Frm.Std
variable {Pt Pb In Nm X O Out HX HY α β : Type}

/-- pre tests the input and gives the map, out forms the output from the opened value, and back recovers this value. -/
structure Lev (X Pb In O Out HX HY : Type) where
  gen : Dist X
  pub : X → Pb
  pre : Pb → In → HP HX HY (Option (X → O))
  out : Pb → In → O → Out
  back : Pb → In → Out → O
  back_out : ∀ p m v, back p m (out p m v) = v

variable (L : Lev X Pb In O Out HX HY)
/-- The single-party algorithm. It answers none on an input that fails the test. -/
def Lev.alg : Alg X Pb In (Option Out) HX HY :=
  ⟨L.gen, L.pub, fun k m => (L.pre (L.pub k) m).prog.map fun o => o.map fun φ => L.out (L.pub k) m (φ k)⟩
/-- The program: a slot is a name with a set. With once = true a name serves one input, after an echo. -/
def Lev.prg (once : Bool) (o0 : O) : Prg Pt Pb In (Nm × List Pt) X O HX HY where
  once := once
  G _ := [0]
  W a _ := some a.2
  next _ p m vs := match vs, p with
    | [], [q] => hbind (L.pre q m) fun o => .ret (o.map fun φ v => φ (v 0))
    | _, _ => .ret none
  o0 := o0
def Lev.sim (_ : Nm × List Pt) (p : List Pb) (m : In) (o : Option Out) : Prog HX HY (List O) :=
  .ret (match p, o with | q :: _, some y => [L.back q m y] | _, _ => [])

theorem all_bind {q : α → Prop} {r : β → Prop} {p : HP HX HY α} {f : α → HP HX HY β} (h : All q p) (hf : ∀ a, q a → All r (f a)) :
    All r (hbind p f) := by
  induction p with
  | ret a => exact hf a h
  | ask x k ih => exact fun y => ih y (h y)
theorem all_true (p : HP HX HY α) : All (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | ask x k ih => exact ih

theorem Lev.shape (once : Bool) (o0 : O) : Shape (L.prg (Pt := Pt) (Nm := Nm) once o0) (fun _ => none) 1 where
  groups _ := rfl
  fresh _ _ h := nomatch h
  depth _ p _ vs h := by cases vs with | nil => cases h | cons v l => rfl
  reads a p m vs := by
    rcases vs with _ | ⟨v, l⟩
    · rcases p with _ | ⟨q, _ | ⟨q', p⟩⟩
      · exact fun _ h => nomatch h
      · refine all_bind (all_true _) fun o _ φ h v v' e => ?_
        cases o with
        | none => cases h
        | some ψ => cases h; exact congrArg ψ (e 0 (List.mem_singleton.2 rfl))
      · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h

theorem Lev.outSim (once : Bool) (o0 : O) (D : X → Dist X) (mk : List Pt → Pb) (uY : List HY) :
    OutSim (L.prg (Nm := Nm) once o0) L.alg D mk (fun _ => none) 1 uY L.sim 0 where
  key k a m τ _ _ := Close.of_eqv fun G => by
    simp only [trace, Lev.prg, Lev.alg, prog_hbind, E_run_bind, E_run_map, HP.prog, E_ret]
    refine E_congr _ fun r => ?_
    rcases r with ⟨_ | φ, τ'⟩
    · simp only [Option.map, HP.prog, Lev.sim, E_ret]
    · simp only [Option.map, HP.prog, Lev.sim, E_ret, L.back_out, two, List.nil_append]
  slot _ _ _ _ _ _ _ h := nomatch h

/-- **The ideal execution of the evaluation class realizes the single-party algorithm**, with or without an echo, error 0. -/
theorem Lev.realizes (once : Bool) (o0 : O) (P : Pol Pt) (x0 : X) (D : X → Dist X) (mk : List Pt → Pb) {uY : List HY}
    (hY : uY ≠ []) : Realizes 0 (ideal (L.prg (Nm := Nm) once o0) P x0 uY (stdSrc L.gen L.pub D mk 0))
      (simStd (L.prg once o0) P mk (fun _ => none) 0 L.sim) (L.alg.res P once uY) :=
  (sim_realizes P x0 0 hY Rat.le_refl (L.shape once o0) (L.outSim once o0 D mk uY)).mono (by simp)

/-- All maps of the key are linear. -/
def Lev.Linear (K : Type) [Lean.Grind.CommRing K] [Mod K X] [Mod K O] : Prop :=
  ∀ p m, All (fun o => ∀ φ, o = some φ → ∀ a b (r : K), φ (a + Mod.smul r b) = φ a + Mod.smul r (φ b)) (L.pre p m)
/-- Then each request of the program is linear and reads the key only, so the MPC layers for linear maps accept it. -/
theorem Lev.lin {K : Type} [Lean.Grind.CommRing K] [Mod K X] [Mod K O] (h : L.Linear K) (once : Bool) (o0 : O)
    (a : Nm × List Pt) (p m vs) : All (fun o => ∀ φ, o = some φ → Lin K [0] φ) ((L.prg once o0).next a p m vs) := by
  rcases vs with _ | ⟨v, l⟩
  · rcases p with _ | ⟨q, _ | ⟨q', p⟩⟩
    · exact fun _ h => nomatch h
    · refine all_bind (h q m) fun o ho φ e => ?_
      cases o with
      | none => cases e
      | some ψ => cases e; exact ⟨fun a b r => ho ψ rfl _ _ r, fun v v' e => congrArg ψ (e 0 (List.mem_singleton.2 rfl))⟩
    · exact fun _ h => nomatch h
  · exact fun _ h => nomatch h

end Frm.Ev
