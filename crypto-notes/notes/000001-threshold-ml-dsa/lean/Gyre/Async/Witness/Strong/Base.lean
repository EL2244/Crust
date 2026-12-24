import Gyre.Async.Proof.Keys.Rel
import Gyre.Async.Proof.Strong.Base
import Gyre.Async.Witness.Keys.SignVal
import Gyre.Async.Witness.Strong.Spec
open Gyre.Async.Circuit Gyre.Async.Coupling Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

def only (H : Bytes → Common.Out) (A : Arith.Mat) (t d : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (m mu : Bytes) : Forgery :=
  let v := (stepsOn H 0 4 (finish A t s1 r mu, 0)).1
  sigH H A t d m mu (v.getD 0 []) (v.getD 1 []) (v.getD 3 [])
theorem eq_only {H : Bytes → Common.Out} {A t d s1 r m mu f} (h : PrH H ((fun l => decide (f ∈ l)) <$>
    gives A t d m mu (finish A t s1 r mu)) = 1) : f = only H A t d s1 r m mu :=
  ((gives_iff 0 0 A t d s1 r m mu f).1 h).2
theorem only_msg (H : Bytes → Common.Out) (A t d s1 r m mu) : (only H A t d s1 r m mu).msg = m := rfl

theorem valid_of {H : Bytes → Common.Out} {k : Key} {f : Forgery}
    (hv : (Arith.verify (fun x => pure (H x)) k.rho k.A k.t f : Coin.P Bool) = pure true) (hh : Circuit.hints f.h ≤ 55) :
    PrH H (Circuit.verify k.rho k.A k.t f) = 1 := by
  have e : distH H (Arith.verify Coin.call k.rho k.A k.t f) = PMF.pure true := by
    have e1 : distH H (Arith.verify Coin.call k.rho k.A k.t f) =
        distH H (Arith.verify (fun x => pure (H x)) k.rho k.A k.t f) := rfl
    rw [e1, hv, distH_pure]
  have := (PrH_map_eq_one e fun b => b && decide (Circuit.hints f.h ≤ 55)).2 (by simp [hh])
  rwa [map_eq_pure_bind] at this

attribute [local irreducible] only PrH finish gives Setup.ready Setup.keyAt used
theorem fewGiven : FewGiven L := fun p u H c σ k => by
  let one (z : Sd L × Step × Pub ℕ (V L)) : Forgery :=
    let φ : Sv → Fq := Sc.ev fun w i => p.sc (c.wires .none z.1 z.2.2 (c.truePt z.1 0) w i)
    let n := z.2.2.msg.getD 0
    (p.ready H k z.1 (c.shapeOn .none z.1 z.2.2) z.2.2.vals (z.2.1.attemptNo.getD 0)).elim ⟨[], [], 0, fun _ => false⟩
      fun rd => only H k.A k.t rd.d (φ ∘ keyS1) (rd.map φ) (p.enc n) (p.mu H k n)
  refine ⟨(used σ).map one, by simp, fun f ⟨s, r, pub, rd, h1, _, h3, h4⟩ => List.mem_map.2 ⟨_, h1, ?_⟩⟩
  simp only [one, Step.attemptNo, Option.getD_some, h3, Option.elim_some]
  exact (eq_only h4).symm

theorem weakIsStrong : WeakIsStrong L := fun p u H c σ f hG hR h => by
  obtain ⟨b, e, hb⟩ := forged_iff H f (p.keysIn u c σ)
  obtain ⟨y, hy, ⟨hv, hh⟩, hout⟩ := hb.1 (Coin.Prog.ret.inj (e.symm.trans h))
  refine ⟨y, hy, valid_of hv hh, fun ⟨s, r, pub, rd, h1, h2, _, h4⟩ => hout ?_⟩
  obtain ⟨run, hu⟩ := mem_used.1 h1
  obtain ⟨x, hx, hu⟩ := hu
  obtain ⟨hne, hall⟩ := (Top.afterHold c hG σ hR x hx _ _ _ _ hu).2.2.2.1 rfl
  have hmsg : pub.msg = some (pub.msgs.getLast hne) := List.getLast?_eq_some_getLast hne
  have hm := hall (pub.msgs.length - 1) _ (List.getLast?_eq_getElem?.symm.trans hmsg)
  rw [eq_only h4, only_msg, hmsg, Option.getD_some]
  obtain ⟨⟨s', st, pub'⟩, -, e⟩ := List.mem_filterMap.1 hy
  cases st <;> try cases e
  refine List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, hm, ?_⟩⟩
  dsimp only at h2 ⊢
  rw [h2, if_pos ⟨rfl, rfl⟩]
end Gyre.Async.Strong
