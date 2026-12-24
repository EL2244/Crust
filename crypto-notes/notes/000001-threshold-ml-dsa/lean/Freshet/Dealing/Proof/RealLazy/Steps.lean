import Freshet.Dealing.Proof.RealLazy.Base
/-! # The steps of the coupling, as statements

Each statement is one part of the coupling of the real game with the eager game, or of the passage from the eager game to
the lazy game. `RealLazy.Assembly` proves `RealToLazy` from them. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common ShortLived Classical Finset Function

/-- **The eager deal has the lazy deal's law** at every fixed oracle: what the real dealer sends is, given its hidden
values, distributed as the lazy game draws it. -/
def SentLaw (G : Setting) : Prop := ∀ (g : (z : Point G) → z.Ans) (A : Mat) (κ : Fin G.U) (l : Party G) (st : LState G),
  fixed g ((drawSent κ l).run st) = (fixed g (eagerSent A κ l)).map (·, st)

/-- **An honest deal.** The real dealer's reads and the eager dealer's draws can be coupled so that, after the deal, the
eager state is bad, or both send the same and the tables are related with the deal's record. -/
def DealStep (G : Setting) : Prop := ∀ (A : Mat) W (T : Tb G) (t : ET G) κ l, RelE A W T t → l ∉ G.C →
  t.1.sent κ l = none →
  Cp (fun r r' => Bad (afterDeal t.1 κ l r'.1, r'.2) ∨
      ∃ ρ : Rec G, ρ.snt = r'.1 ∧ RelE A (update W κ (update (W κ) l ρ)) r.2 (afterDeal t.1 κ l r'.1, r'.2))
    (lawWith orc (prefetch A κ l) T) (lawWith orc (eagerSent A κ l) t.2)

/-- **The draws before a step** keep the relation of the tables or go bad, and leave drawn what the step reads. -/
def PrepStep (G : Setting) : Prop := ∀ (a : Rho × Mat) W (T : Tb G) (t : ET G) κ l x, RelE a.2 W T t → l ∉ G.C →
  ∀ r ∈ (run (prep κ a l x) t).support,
    Bad r.2 ∨ (RelE a.2 W T r.2 ∧ r.2.1.s = t.1.s ∧ r.2.1.sent = t.1.sent ∧ Ready r.2.1 κ l x)
/-- The draws before a step, and the spares step, keep what `Ext` names on any run. -/
def StepsPrep (G : Setting) : Prop := ∀ (a : Rho × Mat) (κ : Fin G.U) (l : Party G),
  (∀ x, Steps (prep κ a l x)) ∧ Steps (lazyAct κ a l .spares)

/-- **Spares.** The real reply reads the dealers' known points, and the lazy reply shows the same, or goes bad. -/
def SparesStep (G : Setting) : Prop := ∀ (a : Rho × Mat) W (u : State G × Tb G) (t : ET G) κ l, RelW a.2 W u t → l ∉ G.C →
  Cp (fun r r' => Bad r'.2 ∨ (r.1.1 = r'.1 ∧ RelW a.2 W (r.1.2, r.2) r'.2))
    (lawWith orc (act u.1 κ l a .spares) u.2) (run (lazyAct κ a l .spares) t)

/-- **A step run by the preparation's own code**, once what it reads is drawn. -/
def ActStep (G : Setting) : Prop := ∀ (a : Rho × Mat) W (u : State G × Tb G) (t : ET G) κ l x, RelW a.2 W u t → l ∉ G.C →
  ByAct x → Ready t.1 κ l x →
  Cp (fun r r' => Bad r'.2 ∨ (r.1.1 = r'.1 ∧ RelW a.2 W (r.1.2, r.2) r'.2))
    (lawWith orc (act u.1 κ l a x) u.2) (run (lAct κ a l x) t)
/-- Such a step keeps what `Ext` names on any run. -/
def StepsAct (G : Setting) : Prop := ∀ (a : Rho × Mat) (κ : Fin G.U) (l : Party G) x, ByAct x → Steps (lAct κ a l x)
end Freshet.Dealing.RealLazy
