import Common.Hops.Proof.On
import Rime.Estimates.Proof.ShownPlan
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
theorem fixed_via {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {g : (z : Z) → V z} {r : (z : Z') → Prog Z V (V' z)}
    (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) : fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih =>
    refine (fixed_bind g (r z) _).trans ?_
    rw [fixed_eval g (hr z), PMF.pure_bind]; exact ih _
abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora ρ W) → Ans ρ W z
abbrev Lower (ρ : Row) (W : World ρ.n) := Rest.Dealt.State (Low ρ W)
variable (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (X : Draw ρ)
def bottom (z : Rest.Dealt.Ora (Low ρ W)) : z.Ans := g (.inr z)
theorem fixed_second (p : Prog (Rest.Dealt.Ora (Low ρ W)) Rest.Dealt.Ora.Ans α) : fixed g (second p) = fixed (bottom g) p :=
  fixed_via (r := fun z => call (R := Ans ρ W) (.inr z)) (fun _ => noDraw_call _) p

def run (p : U ρ W α) (t : Lower ρ W) : PMF (α × Lower ρ W) := fixed g (p.serve (Hop.under (fun _ => Dig) (Rest.Dealt.answer C')) t)
variable {C' g X} {t : Lower ρ W}
theorem run_pure (a : α) : run C' g (pure a) t = .pure (a, t) := rfl
theorem run_bind (p : U ρ W α) (f : α → U ρ W β) : run C' g (p >>= f) t = (run C' g p t).bind fun r => run C' g (f r.1) r.2 :=
  (congrArg (fixed g) (Law.serve_bind p f t)).trans (fixed_bind g _ _)
theorem run_map (f : α → β) (p : U ρ W α) : run C' g (f <$> p) t = (run C' g p t).map fun r => (f r.1, r.2) := run_bind p _
theorem run_sample (p : PMF α) : run C' g (sample p) t = p.map (·, t) := rfl
theorem run_side (gid : Dig) : run C' g (side gid) t = .pure (g (.inl gid), t) := rfl
theorem run_below (x : Rest.Dealt.Call (Low ρ W)) : run C' g (below x) t = fixed (bottom g) (Rest.Dealt.answer C' x t) :=
  (congrArg (fixed g) (bind_pure (second (Rest.Dealt.answer C' x t)))).trans (fixed_second g _)
theorem run_hash {p : P α} (h : NoDraw p) :
    run C' g (p.via fun y => below (.f y)) t = .pure (Hop.eval (fun y => g (.inr (.f y))) p, t) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact h.elim
  | ask z k ih => exact (run_bind (below (.f z)) _).trans ((congrArg (PMF.bind · _) (run_below _)).trans ((PMF.pure_bind ..).trans (ih _ (h _))))
theorem noDraw_reply (kap u want) (e : Keep ρ W) : NoDraw (reply kap u want e) := by
  unfold reply
  split
  · split_ifs
    · refine noDraw_map _ (noDraw_each fun m => ?_)
      cases Option.filter _ _ with
      | none => trivial
      | some x => exact noDraw_map _ (noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_call _))
    · trivial
  · trivial

variable (g X) (i : Fin ρ.n) (k : Fin ρ.n → Key)
def asks' : Asks' ρ W := fun x => Hop.eval (bottom g) (Rest.Dealt.serves (T := Low ρ W) i k x)
theorem fixed_serves' (p : Rest.Masked.Z ρ W α) :
    fixed (bottom g) (p.via (Rest.Dealt.serves (T := Low ρ W) i k)) = fixed (asks' g i k) p := by
  refine fixed_via (fun x => ?_) p
  cases x <;> first | exact noDraw_call _ | (simp only [Rest.Dealt.serves]; split_ifs; exacts [noDraw_call _, noDraw_pure _])
end Rime.Estimates.Shown
