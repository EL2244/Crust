import Rime.Estimates.Repair.Proof.ToolManyEarly
import Rime.Estimates.Repair.Proof.ToolManyTrue
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Key (lv cell lv_ret lv_draw lv_now lv_cell)
open scoped ENNReal
variable {N P H X α : Type} {Y : X → Type} (places : X → List P) (pos : H → P)

def trueCall : (c : Many.Call N places pos) → (H → N) × List (H × N) →
    Code N H Y (c.Reply Y places pos × (H → N) × List (H × N))
  | .ask x ns, s => .ask (.point x (mark places pos true s.1 s.2 x ns)) fun y => .ret (y, s)
  | c, s => send places pos c s
variable [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x)) {f : H → N}
omit [Fintype H] in
theorem eval_eq {T : Tab (Many.Cell.Ans (N := N) (H := H) Y)} (hT : ∀ h, T (.name h) = some (f h))
    (fin : α → Unit → ℝ≥0∞) (x : X) (ns : List (N ⊕ H)) (ok : Many.Fits places pos x ns)
    (k : Y x → Prog (Many.Call N places pos) (Many.Call.Reply Y places pos) α) :
    lv (Many.Cell.law ν) (earlyCall places pos) fin (.ask (.eval x ns ok) k) () T =
      lv (Many.Cell.law ν) (earlyCall places pos) fin (.ask (.ask x (ns.map (Sum.elim id f))) k) () T := by
  unfold lv; rw [Prog.serve, Prog.serve]
  show avg (lazy _ (((ns.mapM (Sum.elim pure fun h => call (Many.Cell.name h)) : Code N H Y (List N)) >>=
      fun l => (Prog.ask (Many.Cell.point x (l.map .inl)) fun y => Prog.ret (y, ()))) >>=
      fun r => (k r.1).serve (earlyCall places pos) r.2) T) _ = _
  rw [LawfulMonad.bind_assoc, read_names ν hT]; rfl
omit [Fintype H] in
theorem early_eq (inj : Injective f) (fin : α → ℝ≥0∞) (p : Prog _ (Many.Call.Reply (N := N) Y places pos) α) :
    ∀ (l : List (H × N)) T T', (∀ q ∈ l, q.2 = f q.1) → Rel places pos f T T' →
    lv (Many.Cell.law ν) (earlyCall places pos) (fun a _ => fin a) p () T =
      lv (Many.Cell.law ν) (trueCall places pos) (fun a _ => fin a) p (f, l) T' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => by rw [lv_ret, lv_ret]
  | draw q k ih =>
    exact fun l T T' fit r => by rw [lv_draw, lv_draw]; exact congrArg _ (funext fun b => ih b l T T' fit r)
  | ask c k ih =>
    intro l T T' fit r
    have one (x : X) (ns : List N) (g : Y x → c.Reply Y places pos)
        (e : trueCall (Y := Y) places pos c (f, l) =
          .ask (.point x (markTrue places pos f x ns)) fun y => .ret (g y, f, l)) :
        cell (Many.Cell.law ν) (.point x (ns.map .inl)) T
          (fun y T => lv (Many.Cell.law ν) (earlyCall places pos) (fun a _ => fin a) (k (g y)) () T) =
        lv (Many.Cell.law ν) (trueCall places pos) (fun a _ => fin a) (.ask c k) (f, l) T' := by
      rw [lv_cell (c := Many.Cell.point x (markTrue places pos f x ns)) (g := fun y => (g y, f, l)) k e]
      unfold cell; rw [r.cells x ns]
      cases T' (.point x (markTrue places pos f x ns)) with
      | some y => exact ih _ l T T' fit r
      | none => exact congrArg (avg (ν x)) (funext fun y => ih (g y) l _ _ fit (r.put places pos x ns y))
    rcases c with ⟨x, ns⟩ | ⟨x, ns, ok⟩ | h
    · exact (lv_cell k rfl).trans (one x ns id (by rw [trueCall, mark_true places pos inj fit]; rfl))
    · rw [eval_eq places pos ν r.names _ x ns ok k]
      have e2 := lv_cell (μ := Many.Cell.law ν) (h := earlyCall places pos) (fin := fun a _ => fin a) (s := ()) (T := T)
        (x := Many.Call.ask x (ns.map (Sum.elim id f))) (c := Many.Cell.point x ((ns.map (Sum.elim id f)).map .inl))
        (g := fun y => (y, ())) k rfl
      rw [e2]
      have e3 : trueCall (Y := Y) places pos (.eval x ns ok) (f, l) =
          .ask (.point x (markTrue places pos f x (ns.map (Sum.elim id f)))) fun y => .ret (id y, f, l) := by
        rw [markTrue_fits places pos inj ok]; rfl
      exact one x (ns.map (Sum.elim id f)) id e3
    · have e : lv (Many.Cell.law ν) (earlyCall places pos) (fun a _ => fin a) (.ask (.reveal h) k) () T =
          lv (Many.Cell.law ν) (earlyCall places pos) (fun a _ => fin a) (k (f h)) () T :=
        congrArg (avg · _) (lazy_ask_some (z := Many.Cell.name h) _ (r.names h))
      rw [e]
      cases o : l.find? (·.1 = h) with
      | some q =>
        have m := List.find?_some o
        simp only [decide_eq_true_eq] at m
        rw [lv_now (r := (f h, f, l)) k (by simp only [trueCall, send, o, fit q (List.mem_of_find?_eq_some o), m])]
        exact ih _ l T T' fit r
      | none =>
        rw [lv_now (r := (f h, f, l ++ [(h, f h)])) k (by simp only [trueCall, send, o])]
        refine ih _ _ T T' (fun q m => ?_) r
        rcases List.mem_append.1 m with m | m
        exacts [fit q m, by rw [List.mem_singleton.1 m]]
end Rime.Estimates.Repair.ManyPf
