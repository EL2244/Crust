import Moulin.Proof.Engine.FormDef
import MoulinUnaided.Carries.Statement.Party
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
variable {G : Setup} {α β ι : Type} {M : Type → Type}

def coverRunC [Monad M] (up : ∀ {β : Type}, Steps G β → M β) (hint : Hint M (Fin 86)) (D : Scene G)
    (j : Party G) (X : Fin 86 → O) : M (Kept G) := do
  let x ← up (.lift (drawn j))
  let x := { x with w := coverW X x.w, e := coverE X x.e }
  let F ← up (D.frontC j x (D.first x))
  let c ← up toss; let γ := challenge c.2.2
  let mask := (← hint 0 (.wide 3 0) 86 strides (γ • ·)) - γ • X
  let r ← up (.lift (secrets j (.wide 3 0)))
  up (F.back j x (D.first x) (coverW mask r.1) (coverE mask r.2) (pure c))
def coverGameC (D : Scene G) (j : Party G) (two : Bool) : Steps G (Kept G) := do
  let k ← source two strides 1 .small [0.0035]
  coverRunC id k.2 D j k.1

variable (D : Scene G) (R : Slot G → O)

def Ops.runC [Monad M] (o : Ops G M) (j : Party G) (a : Start G) : M (Kept G) := do
  let (r1, D) ← o.up (D.exchange j 1 { body.ring := a.m })
  let some keys := r1.rest | o.up failure
  let R := D.rest D.V a.m keys
  o.up (guard (D.Good R))
  let c3 ← o.up toss; let γ := challenge c3.2.2
  let lf ← o.b 0 (.wide 13 28143753123) 2 (fun _ => 1) (cross R)
  let ko := ko D R lf
  let (r2, D) ← o.up (D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko r + padOf r1.held) | _ => 0
                                       echo := some .one, dealing := D.dealing j a.σ a.loose, coin := some (← o.up toss) })
  o.up (guard D.E1)
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ := ![(← ints o.n 0 (.wide 21 182778553957199204) 256 fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j a.res 0 0) 0, ← ints o.b 2 (.wide 5 5778) 256 fun b => D.proj (slot j 0 b 0) 1,
    ← ints o.c 0 (.wide 6 0) 256 fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← o.n 1 (.wide 45 0) 192 (fun _ => 1) (cr D R)) - cr D R a.res
  let val := D.values a.σ R
  let held : Fin 192 → Cell → Fq ← o.up (.lift (Common.Coin.unif _))
  let X := D.term j fun p => big D R lf p + wp D R p + hp p
  let pv (p : Fin 192) := if p ∈ D.pairs then cell (wp D R p + hp p - X p) else held p
  let ps (p : Fin 192) (c : Cell) := val (.inr (p, c)) - pv p c
  let (r3, D) ← o.up (D.productsC j (X, ps) pr)
  let (kept, D) ← o.up (D.middle j (Sum.elim (a.σ ∘ .inl) (D.keeps j ps r3))
    r2.given a.loose r3)
  let hl := (← ints o.n 2 (.wide 51 0) 24 (crL D R)) - crL D R a.res
  let zb ← o.b 3 (.wide 3 0) 2 (fun _ => 1) fun b i => γ * nth b i
  let zc ← o.c 1 (.wide 3 0) 44 (fun _ => 16) (γ • ·)
  let zk ← o.up (a.k.times 0 γ)
  let zl := γ • lf + (← o.b 1 (.wide 15 881438214802) 2 (fun _ => 1) fun b => -γ • cross R b) + a.cu
  o.up (closing D j c3 a.m ko (claim a.u (const D R a.m lf pr (lanes D R a.σ hl a.cuL))) (answers j zb zc zk zl)
    (noises j zc zk zl) r3.body.pr kept)
def Ops.wholeC [Monad M] (o : Ops G M) (j : Party G) (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) :
    M (Kept G) := do
  let loose ← o.up (.lift drawLoose)
  let k ← o.up covers
  let cuL : Fin 3 → Fin 8 → ℤ ← o.up (.lift (family fun _ => family fun _ => interval (9 * 2 ^ 152)))
  let cu : Fin 2 → O ← o.up (.lift (family fun _ => elt 1 (interval (3 * 2 ^ 47))))
  o.up (guard (Accepts cuL cu))
  let u : Field G → O ← o.up (.lift flat)
  let x := sec j n b c loose
  o.runC D j ⟨D.first x (padded u 0), res D x, shares D x, loose, k, cuL, cu, u⟩
def gameC (j : Party G) (tn tb tc : Bool) : Steps G (Kept G) := do
  let n ← sourceN tn; let b ← sourceB tb; let c ← sourceC tc
  Ops.wholeC D ⟨id, n.2, b.2, c.2⟩ j n.1 b.1 c.1
end Moulin.Engine.Hiding
