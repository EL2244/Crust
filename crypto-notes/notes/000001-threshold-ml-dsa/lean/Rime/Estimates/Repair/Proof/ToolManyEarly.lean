import Rime.Estimates.Repair.Proof.ToolManyBase
import Shared.Games.Base.MeanRime
noncomputable section
namespace Rime.Estimates.Repair.ManyPf
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop.Key (lv cell lv_ret lv_draw lv_now lv_cell avg_bind' avg_comm avg_const avg_redraw)
open scoped ENNReal
variable {N P H X α β : Type} {Y : X → Type} (places : X → List P) (pos : H → P)
  [Fintype N] [Nonempty N] [Fintype H] (ν : (x : X) → PMF (Y x))

def earlyCall : (c : Many.Call N places pos) → Unit → Code N H Y (c.Reply Y places pos × Unit)
  | .ask x ns, s => .ask (.point x (ns.map .inl)) fun y => .ret (y, s)
  | .eval x ns _, s => (ns.mapM (Sum.elim pure fun h => call (Many.Cell.name h)) : Prog _ (Many.Cell.Ans Y) (List N)) >>=
      fun l => .ask (.point x (l.map .inl)) fun y => .ret (y, s)
  | .reveal h, s => .ask (.name h) fun n => .ret (n, s)
def plant (S : Finset H) (f : H → N) : Tab (Many.Cell.Ans (N := N) (H := H) Y)
  | .name h => if h ∈ S then some (f h) else none
  | .point .. => none
theorem planted (Pr : Code N H Y β) (φ : β → ℝ≥0∞) (S : Finset H) :
    avg (lazy (Many.Cell.law ν) Pr fun _ => none) φ =
      avg (unif (H → N)) fun f => avg (lazy (Many.Cell.law ν) Pr (plant S f)) φ := by
  induction S using Finset.induction_on with
  | empty =>
    have (f : H → N) : plant (Y := Y) ∅ f = fun _ => none := by funext c; cases c <;> simp [plant]
    simp only [this, avg_const]
  | insert a S new ih =>
    rw [ih, avg_redraw a fun f => avg (lazy (Many.Cell.law ν) Pr (plant (insert a S) f)) φ, avg_comm]
    refine congrArg _ (funext fun f => ?_)
    rw [← fill Pr (T := plant S f) (z := .name a) (by simp [plant, new]), avg_bind']
    refine congrArg _ (funext fun n => congrArg (fun T => avg (lazy _ Pr T) φ) (funext fun c => ?_))
    by_cases e : c = .name a
    · subst e; simp [plant]
    · rw [update_of_ne e]
      rcases c with _ | h
      · rfl
      · have : h ≠ a := fun u => e (by rw [u])
        simp [plant, this]
omit [Fintype H] in
theorem read_names {f : H → N} {T : Tab (Many.Cell.Ans (N := N) (H := H) Y)} (hT : ∀ h, T (.name h) = some (f h))
    {γ : Type} : ∀ (ns : List (N ⊕ H)) (K : List N → Code N H Y γ),
    lazy (Many.Cell.law ν) ((ns.mapM (Sum.elim pure fun h => call (Many.Cell.name h)) : Code N H Y (List N)) >>= K) T =
      lazy (Many.Cell.law ν) (K (ns.map (Sum.elim id f))) T := by
  intro ns
  induction ns with
  | nil => intro K; rfl
  | cons a as ih =>
    intro K
    rw [List.mapM_cons]
    simp only [LawfulMonad.bind_assoc, pure_bind]
    rcases a with n | h
    · simp only [Sum.elim_inl, pure_bind]; exact ih fun bs => K (n :: bs)
    · exact (lazy_ask_some (z := Many.Cell.name h) _ (hT h)).trans (ih fun bs => K (f h :: bs))
end Rime.Estimates.Repair.ManyPf
