import Freshet.Dealing.Proof.Plan
import Common.Tools.Prog
/-! # The lazy game with and without its trace

The trace of moves is bookkeeping: the lazy game's run without it is the traced run with the trace dropped. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function

variable {G : Setting}
theorem serveT_forget (a : Rho × Mat) (sk : Party G → G.Γ.SK) (p : Prog (Move G) Move.Reply (Forgery G)) :
    (fun r => (r.1, r.2.1)) <$> p.serve (lHostT a sk) (LState.empty, []) = p.serve (lHost a sk) LState.empty :=
  Common.serve_abs (fun st : LState G × Trace G => st.1) (fun x st => by
    simp only [lHostT, Functor.map_map]; exact id_map _) p _
theorem lPlayT_toEnding (a : Rho × Mat) (𝒜 : Adversary G) :
    (fun e : LEndingT G => e.toEnding) <$> lPlayT a 𝒜 = lPlay a 𝒜 := by
  unfold lPlayT lPlay
  simp only [_root_.map_bind]
  congr 1; funext k
  rw [← serveT_forget]
  simp only [bind_map_left, _root_.map_bind, map_pure]
theorem lazyChance_eq_traced (𝒜 : Adversary G) (E : Ending G → Prop) :
    lazyChance 𝒜 E = lazyChanceT 𝒜 fun e => E e.toEnding := by
  have h : (E <$> lazyGame 𝒜 : O G Prop) =
      (fun e : LEndingT G => E e.toEnding) <$> (do lPlayT (← sample (unif (Rho × Mat))) 𝒜) := by
    simp only [lazyGame, ← lPlayT_toEnding, Functor.map_map, _root_.map_bind]
  unfold lazyChance lazyChanceT
  rw [h]
end Freshet.Dealing.LazyViews
