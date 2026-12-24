import Rime.Estimates.Repair.Proof.ToolManyBase
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Common
open Common.Hop.Key (lv cell lv_ret lv_draw lv_now lv_coin lv_cell avg_cell avg_comm avg_const avg_mono avg_redraw)
open scoped ENNReal
variable {N P H X α : Type} {Y : X → Type} (places : X → List P) (pos : H → P) [Fintype N] [Nonempty N] [Fintype H]
  (ν : (x : X) → PMF (Y x))

def lateCall : (c : Many.Call N places pos) → List (H × N) → Code N H Y (c.Reply Y places pos × List (H × N))
  | .ask x ns, l => .ask (.point x (Many.marked places pos l x ns)) fun y => .ret (y, l)
  | .eval x ns _, l => .ask (.point x ns) fun y => .ret (y, l)
  | .reveal h, l => match l.find? (·.1 = h) with
    | some p => .ret (p.2, l)
    | none => .draw (unif N) fun n => .ret (n, l ++ [(h, n)])
def lateHide : (c : Hide.Call (Many.Call N places pos) (X × List N)) → List (H × N) →
    Code N H Y (c.Reply (Many.Call.Reply Y places pos) (At N Y) × List (H × N))
  | .send c, l => lateCall places pos c l
  | .ask p, l | .look p, l => .ask (.point p.1 (Many.marked places pos l p.1 p.2)) fun y => .ret (y, l)
theorem late_eq (fin : α → (H → N) × List (H × N) → ℝ≥0∞)
    (hfin : ∀ a f f' l, (∀ h ∉ l.map (·.1), f h = f' h) → fin a (f, l) = fin a (f', l))
    (p : Hide.Player (Many.Call.Reply (N := N) Y places pos) (At N Y) α) : ∀ (l : List (H × N)) T
    (φ : (H → N) → H → N), (∀ f, ∀ h ∉ l.map (·.1), φ f h = f h) →
    avg (unif (H → N)) (fun f => lv (Many.Cell.law ν) (world places pos false) fin p (φ f, l) T) =
      lv (Many.Cell.law ν) (lateHide places pos) (fun a l => avg (unif (H → N)) fun f => fin a (f, l)) p l T := by
  induction p with
  | ret a => exact fun l T φ u => by simp only [lv_ret]; exact congrArg _ (funext fun f => hfin _ _ _ _ (u f))
  | draw q k ih =>
    exact fun l T φ u => by simp only [lv_draw]; rw [avg_comm]; exact congrArg _ (funext fun b => ih b l T φ u)
  | ask c k ih =>
    intro l T φ u
    have one (z : Many.Cell N H X) (g : z.Ans Y → c.Reply (Many.Call.Reply Y places pos) (At N Y))
        (e : ∀ f, world (Y := Y) places pos false c (f, l) = .ask z fun y => .ret (g y, f, l))
        (e' : lateHide places pos c l = .ask z fun y => .ret (g y, l)) :
        avg (unif (H → N)) (fun f => lv (Many.Cell.law ν) (world places pos false) fin (.ask c k) (φ f, l) T) =
          lv (Many.Cell.law ν) (lateHide places pos) (fun a l => avg (unif (H → N)) fun f => fin a (f, l))
            (.ask c k) l T := by
      simp only [fun f => lv_cell (μ := Many.Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_cell k e']
      rw [avg_cell]
      exact congrArg _ (funext fun y => funext fun T => ih _ l T φ u)
    rcases c with (⟨x, ns⟩ | ⟨x, ns, ok⟩ | h) | p | p
    · exact one (.point x (Many.marked places pos l x ns)) id (fun f => by simp only [world, send]; rfl) rfl
    · exact one (.point x ns) id (fun _ => rfl) rfl
    · cases o : l.find? (·.1 = h) with
      | some q =>
        have e (f : H → N) : world (Y := Y) places pos false (.send (.reveal h)) (f, l) = .ret (q.2, f, l) := by
          simp only [world, send, o]
        have e' : lateHide (Y := Y) places pos (.send (.reveal h)) l = .ret (q.2, l) := by
          simp only [lateHide, lateCall, o]
        simp only [fun f => lv_now (μ := Many.Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_now k e']
        exact ih _ l T φ u
      | none =>
        have new : h ∉ l.map (·.1) := by
          simp only [List.find?_eq_none, decide_eq_true_eq] at o
          simpa using fun n m => o _ m rfl
        have e (f : H → N) : world (Y := Y) places pos false (.send (.reveal h)) (f, l) =
            .ret (f h, f, l ++ [(h, f h)]) := by simp only [world, send, o]
        have e' : lateHide (Y := Y) places pos (.send (.reveal h)) l = .draw (unif N) fun n => .ret (n, l ++ [(h, n)]) := by
          simp only [lateHide, lateCall, o]
        simp only [fun f => lv_now (μ := Many.Cell.law ν) (fin := fin) (T := T) k (e (φ f)), lv_coin k e', u _ h new]
        rw [avg_redraw h]
        refine congrArg _ (funext fun n => ?_)
        simp only [update_self]
        refine ih n (l ++ [(h, n)]) T (fun f => φ (update f h n)) fun f h' m => ?_
        simp only [List.map_append, List.mem_append, not_or, List.map_cons, List.map_nil, List.mem_singleton] at m
        rw [u _ h' m.1, update_of_ne m.2]
    · exact one (.point p.1 (Many.marked places pos l p.1 p.2)) id (fun f => by simp only [world]; rfl) rfl
    · exact one (.point p.1 (Many.marked places pos l p.1 p.2)) id (fun f => by simp only [world]; rfl) rfl
end Rime.Estimates.Repair.ManyPf
