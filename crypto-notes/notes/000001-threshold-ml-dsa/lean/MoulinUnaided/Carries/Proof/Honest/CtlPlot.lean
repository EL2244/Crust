import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Proof.EngineWitness.CtlPlot
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
variable {G : Moulin.Engine.Setup} {β : Type}

variable (X : Plot G) (j : Moulin.Engine.Party G)
def Plot.turnC (m : Moulin.Engine.Sent G) (u : Mind G) : Moulin.Engine.Got G × Mind G :=
  let _ := j; let ring := m.body.ring + X.ring u.D u.γ m.body.ring
  let c := m.coin.getD (0, 0, 1, 0)
  match u.n, u.p with
  | 0, _ => (reply { ring := ring } 0, { u with n := 1, D := took u.D 1 ring })
  | 1, _ => (reply { ring := ring } 0, { u with n := 2, D := { took u.D 2 ring with c1 := c.1 } })
  | 2, _ => let D := took u.D 3 ring; let r := reply { ring := ring, pr := m.body.pr + X.pr u.D } 0
    (r, { u with n := 3, D := D, σ := Sum.elim (fun _ => 0) (fun y => m.body.cells y.1 y.2) + X.move, p := prog D })
  | 3, .step toss say v k =>
    let vals := bump u.ε (List.zipWith (· + ·) m.body.vals (v.map (·.on u.σ)))
    let h : Moulin.Engine.Heard G := ⟨if toss then 0 else u.h.g, if say then fun _ => Moulin.Engine.vec vals else u.h.y, vals⟩
    (reply { vals := vals, y := fun _ => Moulin.Engine.vec vals } 0, { u with p := k h, h := h, seen := u.seen ++ v.zip vals, ε := 0 })
  | 3, .done _ => (reply {} 0, { u with n := 4, D := { u.D with c2 := c.2.1, lane := laneOf u.D c.2.1 u.seen } })
  | 4, _ => (reply { ring := ring } 0, { u with n := 5, D := took u.D 6 ring })
  | 5, _ => (reply {} 0, { u with n := 6, γ := Moulin.Engine.challenge c.2.2 })
  | _, _ => (reply { ring := ring } 0, { u with n := 7, D := took u.D 8 ring })
def Plot.hubC : Moulin.Engine.Network G (Mind G) := fun m u => .pure (X.turnC j m u)

variable (τ : Tape G) (k : Moulin.Engine.Coins G) (D : Moulin.Engine.Scene G)
def mineC (γ : Moulin.Engine.O) (n : ℕ) (f : Moulin.Engine.Field G) : Moulin.Engine.O := if f.step = n then τ.sentC D j γ f else 0
def Plot.backC (γ : Moulin.Engine.O) (n : ℕ) : Moulin.Engine.Field G → Moulin.Engine.O := mineC j τ D γ n + X.ring D γ (mineC j τ D γ n)
def Plot.nextC (γ : Moulin.Engine.O) (n : ℕ) : Moulin.Engine.Scene G := took D n (X.backC j τ D γ n)
def Plot.s1C : Moulin.Engine.Scene G := X.nextC j τ D 0 1
def Plot.s2C : Moulin.Engine.Scene G := { X.nextC j τ (X.s1C j τ D) 0 2 with c1 := k.1 }
def Plot.s3C : Moulin.Engine.Scene G := X.nextC j τ (X.s2C j τ k D) 0 3
def Plot.totalC : Moulin.Engine.Var → Moulin.Engine.Fq :=
  Sum.elim (fun y => Moulin.Engine.cell (D.phase τ.x y.1) y.2) (fun y => τ.slots (X.s2C j τ k D) j y.1 y.2) + X.move
def Plot.ranC : Option Moulin.Engine.Results × Moulin.Engine.Heard G × List (Moulin.Engine.Form × Moulin.Engine.Fq) :=
  forged (fun f => f.on (X.totalC j τ k D) + f.2) X.ε (prog D) ⟨0, 0, []⟩
def Plot.s4C : Moulin.Engine.Scene G := { X.s3C j τ k D with c2 := k.2.1, lane := laneOf D k.2.1 (X.ranC j τ k D).2.2 }
def Plot.s6C : Moulin.Engine.Scene G := X.nextC j τ (X.s4C j τ k D) 0 6
def Plot.s8C : Moulin.Engine.Scene G := X.nextC j τ (X.s6C j τ k D) (Moulin.Engine.challenge k.2.2) 8
def Plot.ShapesC (γ : Moulin.Engine.O) (n : ℕ) : Prop :=
  ∀ f : Moulin.Engine.Field G, f.step = n → Moulin.Engine.In f.stride (X.backC j τ D γ n f) ∧ (f.Of j → X.backC j τ D γ n f = mineC j τ D γ n f)
structure Plot.FineC (skip : Set Test) : Prop where
  k1 : X.ShapesC j τ D 0 1
  k2 : X.ShapesC j τ (X.s1C j τ D) 0 2
  k3 : X.ShapesC j τ (X.s2C j τ k D) 0 3
  k6 : X.ShapesC j τ (X.s4C j τ k D) 0 6
  k8 : X.ShapesC j τ (X.s6C j τ k D) (Moulin.Engine.challenge k.2.2) 8
  goes : τ.GoesC (X.s6C j τ k D) j (Moulin.Engine.challenge k.2.2)
  out : (X.ranC j τ k D).1.isSome
  t14 : .e1 ∈ skip ∨ (X.s8C j τ k D).E1
  t16 : .e2 ∈ skip ∨ Moulin.Engine.E2 D.T (τ.pr (X.s2C j τ k D) + X.pr (X.s2C j τ k D))
  binds : .binds ∈ skip ∨ let D := X.s8C j τ k D; D.Binds D.t.old D.T (Moulin.Engine.challenge k.2.2) D.V (D.answer (Moulin.Engine.challenge k.2.2))
  claims : .claims ∈ skip ∨ let D := X.s8C j τ k D; ∀ c, D.err (Moulin.Engine.challenge k.2.2) D.V (D.answer (Moulin.Engine.challenge k.2.2)) (.cl c) = 0
  ko : .ko ∈ skip ∨ let D := X.s8C j τ k D; ∀ r, Moulin.Engine.size (D.answer (Moulin.Engine.challenge k.2.2) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
    Moulin.Engine.size (D.err (Moulin.Engine.challenge k.2.2) D.V (D.answer (Moulin.Engine.challenge k.2.2)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T
  t19 : .e6 ∈ skip ∨ (X.s8C j τ k D).E6 (τ.pr (X.s2C j τ k D) + X.pr (X.s2C j τ k D))
  t20 : .e7 ∈ skip ∨ (X.s8C j τ k D).E7
end MoulinUnaided.Engine.Witness.Ctl
