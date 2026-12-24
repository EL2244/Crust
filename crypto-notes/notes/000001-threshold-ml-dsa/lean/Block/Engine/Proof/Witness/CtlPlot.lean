import Block.Engine.Proof.Witness.Plan
import MoulinUnaided.Proof.EngineWitness.CtlPlot
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.Ctl.bump)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
variable {G : Setup} {β : Type}

structure Plot (G : Setup) where
  (ring : Scene G → O → (Field G → O) → Field G → O) (pr : Scene G → Fin 3 → Fin 256 → ℤ) (move : Var → Moulin.Engine.Fq) (ε : Moulin.Engine.Fq)
def forged (sh : Form → Moulin.Engine.Fq) : Moulin.Engine.Fq → Rounds G β → Heard G → β × Heard G × List (Form × Moulin.Engine.Fq)
  | _, .done b, h => (b, h, [])
  | ε, .step toss say v k, h =>
    let vals := bump ε (v.map sh)
    let h' : Heard G := ⟨if toss then 0 else h.g, if say then fun _ => vec vals else h.y, vals⟩
    let r := forged sh 0 (k h') h'
    (r.1, r.2.1, v.zip vals ++ r.2.2)
structure Mind (G : Setup) where
  (n : ℕ) (D : Scene G) (σ : Var → Moulin.Engine.Fq) (p : Rounds G (Option Results)) (h : Heard G) (seen : List (Form × Moulin.Engine.Fq))
  (ε : Moulin.Engine.Fq) (γ : O)
def reply (b : Body G) (held : Fin 728 → Cell → Moulin.Engine.Fq) : Got G := ⟨b, held, 0, (0, 0, 1, 0), 0, some (0, 0)⟩
def took (D : Scene G) (n : ℕ) (r : Field G → O) : Scene G := { D with V := fun f => if f.step = n then r f else D.V f }
def laneOf (D : Scene G) (c : Coin2) (seen : List (Form × Moulin.Engine.Fq)) (l : Fin 3) : Form × Moulin.Engine.Fq :=
  ∑ x : Fin 728 × Cell with D.L.Shown D.t x.1 x.2, c.2 l (.inl x) • (one (.inr x), (0 : Fin 728 → Cell → Moulin.Engine.Fq) x.1 x.2) +
    ∑ i : Fin 8388608, c.2 l (.inr i) • seen.getD i 0
def prog (D : Scene G) (sg : Signs) : Rounds G (Option Results) := program D.L 0 0 sg
def cellsOf (D : Scene G) (p : Fin 728) : Cell → Moulin.Engine.Fq := cell (products D.T (D.V (.x p)))
variable (X : Plot G) (j : Party G)
def Plot.turn (m : Sent G) (u : Mind G) : Got G × Mind G :=
  let ring := m.body.ring + X.ring u.D u.γ m.body.ring
  let c := m.coin.getD (0, 0, 1, 0)
  match u.n, u.p with
  | 0, _ => (reply { ring := ring } 0, { u with n := 1, D := took u.D 1 ring })
  | 1, _ => (reply { ring := ring } 0, { u with n := 2, D := { took u.D 2 ring with c1 := c.1 } })
  | 2, _ => let D := took u.D 3 ring; let r := reply { ring := ring, pr := m.body.pr + X.pr u.D } (cellsOf D)
    (r, { u with n := 3, D := D, σ := Sum.elim (fun _ => 0) (fun y => cellsOf D y.1 y.2 - D.back j r y) + X.move, p := prog D D.c1.2 })
  | 3, .step toss say v k =>
    let vals := bump u.ε (List.zipWith (· + ·) m.body.vals (v.map (·.on u.σ)))
    let h : Heard G := ⟨if toss then 0 else u.h.g, if say then fun _ => vec vals else u.h.y, vals⟩
    (reply { vals := vals, y := fun _ => vec vals } 0, { u with p := k h, h := h, seen := u.seen ++ v.zip vals, ε := 0 })
  | 3, .done _ => (reply {} 0, { u with n := 4, D := { u.D with c2 := c.2.1, lane := laneOf u.D c.2.1 u.seen } })
  | 4, _ => (reply { ring := ring } 0, { u with n := 5, D := took u.D 6 ring })
  | 5, _ => (reply {} 0, { u with n := 6, γ := challenge c.2.2 })
  | _, _ => (reply { ring := ring } 0, { u with n := 7, D := took u.D 8 ring })
def Plot.hub : Network G (Mind G) := fun m u => .pure (X.turn j m u)
def Plot.start (D : Scene G) : Mind G := ⟨0, D, 0, .done none, ⟨0, 0, []⟩, [], X.ε, 0⟩

variable (τ : Tape G) (k : Coins G) (D : Scene G)
def mine (γ : O) (n : ℕ) (f : Field G) : O := if f.step = n then τ.sent D j γ f else 0
def Plot.back (γ : O) (n : ℕ) : Field G → O := mine j τ D γ n + X.ring D γ (mine j τ D γ n)
def Plot.next (γ : O) (n : ℕ) : Scene G := took D n (X.back j τ D γ n)
def Plot.s1 : Scene G := X.next j τ D 0 1
def Plot.s2 : Scene G := { X.next j τ (X.s1 j τ D) 0 2 with c1 := k.1 }
def Plot.s3 : Scene G := X.next j τ (X.s2 j τ k D) 0 3
def Plot.total : Var → Moulin.Engine.Fq := let D3 := X.s3 j τ k D
  Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) (fun y => cellsOf D3 y.1 y.2 - cell (τ.hm D y.1) y.2) + X.move
def Plot.ran : Option Results × Heard G × List (Form × Moulin.Engine.Fq) :=
  forged (fun f => f.on (X.total j τ k D) + f.2) X.ε (prog D k.1.2) ⟨0, 0, []⟩
def Plot.s4 : Scene G := { X.s3 j τ k D with c2 := k.2.1, lane := laneOf D k.2.1 (X.ran j τ k D).2.2 }
def Plot.s6 : Scene G := X.next j τ (X.s4 j τ k D) 0 6
def Plot.s8 : Scene G := X.next j τ (X.s6 j τ k D) (challenge k.2.2) 8
def Plot.Shapes (γ : O) (n : ℕ) : Prop :=
  ∀ f : Field G, f.step = n → In f.stride (X.back j τ D γ n f) ∧ (f.Of j → X.back j τ D γ n f = mine j τ D γ n f)
structure Plot.Fine (skip : Set Test) : Prop where
  k1 : X.Shapes j τ D 0 1
  k2 : X.Shapes j τ (X.s1 j τ D) 0 2
  k3 : X.Shapes j τ (X.s2 j τ k D) 0 3
  k6 : X.Shapes j τ (X.s4 j τ k D) 0 6
  k8 : X.Shapes j τ (X.s6 j τ k D) (challenge k.2.2) 8
  goes : τ.Goes (X.s6 j τ k D) j (challenge k.2.2)
  out : (X.ran j τ k D).1.isSome
  t14 : .e1 ∈ skip ∨ (X.s8 j τ k D).E1
  t16 : .e2 ∈ skip ∨ E2 D.L.block D.T (τ.pr (X.s2 j τ k D) + X.pr (X.s2 j τ k D))
  binds : .binds ∈ skip ∨ let D := X.s8 j τ k D; D.Binds D.t.old D.T (challenge k.2.2) D.V (D.answer (challenge k.2.2))
  claims : .claims ∈ skip ∨ let D := X.s8 j τ k D; ∀ c, D.err (challenge k.2.2) D.V (D.answer (challenge k.2.2)) (.cl c) = 0
  ko : .ko ∈ skip ∨ let D := X.s8 j τ k D; ∀ r, size (D.answer (challenge k.2.2) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
    size (D.err (challenge k.2.2) D.V (D.answer (challenge k.2.2)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T
  t19 : .e6 ∈ skip ∨ (X.s8 j τ k D).E6 (τ.pr (X.s2 j τ k D) + X.pr (X.s2 j τ k D))
  t20 : .e7 ∈ skip ∨ (X.s8 j τ k D).E7
def picked (c : Fin 3 → Coins G) : Coins G := ((c 0).1, (c 1).2.1, (c 2).2.2)
end MoulinBlock.Engine.Witness.Ctl
