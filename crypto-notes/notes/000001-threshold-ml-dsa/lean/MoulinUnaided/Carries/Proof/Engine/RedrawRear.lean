import Moulin.Proof.Engine.RedrawRear
import MoulinUnaided.Carries.Statement.Solvers
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
variable {G : Setup}

variable (D : Scene G) (j : Party G) (a : Lists G) (m : Field G → O) (res : Fin 176 → O) (R : Slot G → O)
def secondC (pad : O) (σ : Var → Fq) (loose : Inputs) : Steps G (Kept G) := do
  let c3 ← toss
  let lf ← a.b.hint 0 (.wide 13 28143753123) (fun _ => 1) (cross R)
  let yr (r : Fin 1) := R .sk * (R .sk) + nth lf r
  let ko (r : Fin 1) := Γ • yr r + nth lf (1 + r) + R (.e1 r) * R .sk + R (.e0 r) * R .uk - D.V (.kb r) * R .sk - D.V (.ka r) * R .uk
  let (r2, D) ← D.exchange j 2 { body.ring := fun | .line (.ko r) => cut 41 (ko r + pad) | _ => 0
                                 echo := some .one, dealing := D.dealing j σ loose, coin := some (← toss) }
  guard D.E1
  let D := { D with c1 := r2.coin.1 }
  let pr : Fin 3 → Fin 256 → ℤ := ![(← a.n.hintℤ 0 (.wide 21 182778553957199204) fun n => D.proj (slot j n 0 0) 0) -
      D.proj (slot j res 0 0) 0, ← a.b.hintℤ 2 (.wide 5 5778) fun b => D.proj (slot j 0 b 0) 1,
    ← a.c.hintℤ 0 (.wide 6 0) fun c => D.proj (slot j 0 0 c) 2]
  let hp := (← a.n.hint 1 (.wide 45 0) (fun _ => 1) (cr D R)) - cr D R res
  let val := D.values σ R
  let held ← (Common.Coin.unif (Fin 192 → Cell → Fq) : PartyProg G _)
  let N (p : Fin 192) := D.J (-R .sk) yr p - D.dot p D.ct D.ct
  let X := D.term j fun p => N p + wp D R p + hp p
  let pv (p : Fin 192) := if p ∈ D.pairs then cell (wp D R p + hp p - X p) else held p
  let ps (p : Fin 192) (c : Cell) := val (.inr (p, c)) - pv p c
  let (r3, D4) ← D.productsC j (X, ps) pr
  let (kept, D5) ← D4.middle j (Sum.elim (σ ∘ .inl) (D4.keeps j ps r3)) r2.given loose r3
  closing D5 j a m res R D c3 lf ko pr r3.body.pr N (fun l => (D5.lane l).1.on (Sum.elim (σ ∘ .inl) (val ∘ .inr))) kept
def rearC (sh : (Slot G → O) → Spot → Fq) (loose : Inputs) : Steps G (Kept G) := do
  let (r1, D) ← D.exchange j 1 { body.ring := m }
  let some keys := r1.rest | failure
  let R := D.rest D.V m keys
  guard (D.Good R)
  secondC D j a m res R (padOf r1.held) (Sum.elim (sh R) 0) loose
def veilC (u : Secrets) : Code G := fun D j _ => do
  let y := samples3 j (← (flat : PartyProg G (Field G → O)))
  let a ← lists
  rearC D j a (a.msg D j y) (a.rem D y) (fun R v => u.1 v - cell (R (.ph v.1)) v.2) u.2
theorem formed_eqC (y : Field G → O) (x : FirstDraws G) : D.formedC y j x = lists >>= fun a =>
    rearC D j a (a.msg D j y) (a.rem D y) (fun _ v => cell (a.n.known v.1 - a.rem D y v.1) v.2) x.loose := by
  unfold Scene.formedC lists
  simp only [bind_assoc, pure_bind]
  rfl
end Moulin.Engine.Redraw
