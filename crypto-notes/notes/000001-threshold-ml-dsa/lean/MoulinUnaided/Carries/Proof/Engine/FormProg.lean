import Moulin.Proof.Engine.FormProg
import MoulinUnaided.Carries.Statement.Party
open Common.Coin
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)

def midBC (pad : O) (x : FirstDraws G) (getYm : Steps G (Fin 3 → Fin 256 → ℤ)) : Steps G (Mid G) := do
  let g ← .lift (drawList 2 1 (.wide 13 28143753123))
  let σ := shares D x
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (koOwn D x g r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ x.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let ym ← getYm
  let u : Fin 192 → Cell → Fq ← .lift (unif _)
  let pm ← .lift (drawList 192 1 (.wide 45 0))
  let X := D.term j fun p => D.J (x.w .sk) (fun r => keyed x g (.lk r)) p - ow D x p + pm p
  let ps (p : Fin 192) := if p ∈ D.pairs then cell (X p - pm p + ow D x p) else u p
  let (r3, D) ← D.productsC j (X, ps) (ym + D.proj (view D x))
  let (kept, D') ← D.middle j (Sum.elim (σ ∘ .inl) (D.keeps j ps r3)) r2.given x.loose r3
  pure ⟨g, ym, r3.body.pr, kept, D'⟩
def midCC (pad : O) (a : Draws G) (R : Slot G → O) : Steps G (Mid G) := do
  let x := a.sec j; let σ := shares D x
  let lf ← hintOn a.b 0 (.wide 13 28143753123) 2 (fun _ => 1) (cross R)
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko D R lf r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ a.loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ :=
    ![(← ints (hintOn a.n) 0 (.wide 21 182778553957199204) 256 fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j (res D x) 0 0) 0, ← ints (hintOn a.b) 2 (.wide 5 5778) 256 fun b => D.proj (slot j 0 b 0) 1,
    ← ints (hintOn a.c) 0 (.wide 6 0) 256 fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← hintOn a.n 1 (.wide 45 0) 192 (fun _ => 1) (cr D R)) - cr D R (res D x)
  let val := D.values σ R
  let held : Fin 192 → Cell → Fq ← .lift (unif _)
  let X := D.term j fun p => big D R lf p + wp D R p + hp p
  let pv (p : Fin 192) := if p ∈ D.pairs then cell (wp D R p + hp p - X p) else held p
  let ps (p : Fin 192) (c : Cell) := val (.inr (p, c)) - pv p c
  let (r3, D) ← D.productsC j (X, ps) pr
  let (kept, D) ← D.middle j (Sum.elim (σ ∘ .inl) (D.keeps j ps r3)) r2.given a.loose r3
  pure ⟨lf, pr, r3.body.pr, kept, D⟩

def formAC : Steps G (Kept G) := do
  let a ← draws
  let ym ← .lift drawYm; let cu ← .lift drawCu; let ga ← .lift drawGa; let u ← .lift drawGm
  let m := D.first (full (a.sec j) a.k.known ym cu (masks cu ga u)) (padded a.u 0)
  let r ← D.exchange j 1 { body.ring := m }
  let t ← midBC r.2 j (padOf r.1.held) (a.sec j) (pure ym)
  last j (a.sec j) m t a.k cu (masks cu ga u) (← toss)
def tailBC (pad : O) (a : Draws G) (m : Field G → O) : Steps G (Kept G) := do
  let t ← midBC D j pad (a.sec j) (.lift drawYm)
  lastB j a m t (← toss)
def tailCC (pad : O) (a : Draws G) (m : Field G → O) (R : Slot G → O) : Steps G (Kept G) := do
  let t ← midCC D j pad a R
  lastC j a m R t (← toss)
def formBC : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  tailBC r.2 j (padOf r.1.held) a (a.msg D j)
def formGC : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  ifGood (a.msg D j) r fun _ => tailBC r.2 j (padOf r.1.held) a (a.msg D j)
def formCC : Steps G (Kept G) := do
  let a ← draws
  let r ← D.exchange j 1 { body.ring := a.msg D j }
  ifGood (a.msg D j) r (tailCC r.2 j (padOf r.1.held) a (a.msg D j))
end Moulin.Engine.Hiding
