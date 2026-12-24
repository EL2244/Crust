import Oracle.LandDef
import Model.Smooth.Cond5
import Oracle.GenBase
import Oracle.Route
import Model.PF.Block
/-! Small lemmas on lazily drawn oracles and uniform draws. -/
namespace Threshold.LazyTools
open Skel hiding upd
open Skel.Prog Skel.Dist Threshold.Spec Classical
open E2E (Y Env Rho Wv bytesOf upd tab unifT)
open Vecs (T48 cut48)
variable (E : Env)

theorem via_map' {C B Q' A γ δ τ : Type} (st : τ → C → Prog Q' A (B × τ)) (T : Prog C B γ) (f : γ → δ) (t : τ) :
    (T.map f).via st t = (T.via st t).map fun r => (f r.1, r.2) := by
  induction T generalizing t with
  | ret x => rfl
  | ask q k ih => simp only [Prog.map, Prog.bind, via, Orc.bind_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
  | coin d k ih => simp only [Prog.map, Prog.bind, via]; exact congrArg _ (funext fun b => ih b t)
theorem unifT_prod {A B : Type} [MM.FinT A] [MM.FinT B] (G : A × B → Rat) :
    (unifT (A × B)).E G = (unifT A).E fun a => (unifT B).E fun b => G (a, b) := by
  show (unif (MM.pairs (MM.univ A) (MM.univ B))).E G = (unif (MM.univ A)).E fun a => (unif (MM.univ B)).E fun b => G (a, b)
  simp only [E_unif, MM.length_pairs, lsum_mul_left]
  simp only [MM.pairs, lsum_flatMap, lsum_map, Rat.natCast_mul, Rat.inv_mul_rev]
  grind
end Threshold.LazyTools
