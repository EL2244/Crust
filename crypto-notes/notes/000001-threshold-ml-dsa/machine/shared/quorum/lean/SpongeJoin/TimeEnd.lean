import Adaptive.TTop
import SpongeJoin.TimeSim
import SpongeJoin.LJTop
/-! The end of the play with a clock, under adaptive corruption. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog Skel.Dist E2E E2E.RO E2E.AK E2E.AX E2E.AC E2E.AG Fields MM Spec Classical Orc
variable [Kit]
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop} {W : Num → Com} {Z : Size}
  {C : Clock}

theorem endA_time {α β : Type} (E : Env) (fin : EndA K (β × CS)) (S : CCA α) (f : α → β) (c z b) :
    endA Z E (fun _ _ => True) fin ((S.map f).via (clkA C.model) c) z b = (playTA Z E C S c z b).bind fun r =>
      (AX.up (fin E (f r.1.1.1, r.1.1.2) r.1.2.U r.1.2.s)).via (boxPA codec Z.k Z.r) r.2 := by
  unfold endA playTA Prog.map
  rw [Moulin.via_bind, playA_bind, bind_bind]
  simp only [via, playA_ret, Prog.bind, if_true]
theorem endT_le {E pad Ω w T x c h0 z b gs fs u v} (hE : envLaw.Supp E) (hp : Tuned Ω E pad) (r : RelA code Rep E pad Ω w x h0 z b gs fs u v)
    (y : SyncA x T c) (o : Forgery) : (under Ω (onto (askE E pad) (judge (·.2.1.flag) (okT code C) Orc.strict o (x.W, w, T)))).E ind ≤
      (under Ω ((AX.up (calmOrA C.model rforgedA E (forgery o x.s, c) z.U z.s)).via (boxPA codec Z.k Z.r) b)).E
        hit := by
  rw [calmOrA, apply_ite AX.up]
  exact forged_le hE hp r o (c := Calm x.W C T ∨ ¬ w.NoGood x.W) fun a n => a.imp (calm_late r y.sync) fun k => borneA (r.borne n k)
end Threshold.Moulin.Ora
