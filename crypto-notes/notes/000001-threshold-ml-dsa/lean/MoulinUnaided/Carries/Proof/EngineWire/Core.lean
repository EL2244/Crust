import MoulinUnaided.Carries.Statement.EngineCompiled
import MoulinUnaided.Carries.Statement.EngineSharedDrawn
import MoulinUnaided.Proof.EngineWire.Core
/-! # The plan of the proof

Two games stand between the real game and the compiled one. In `midGame` the parties run as in the real game over ideal tags,
ciphertexts and tosses. In `hybGame` they run in a form of the network that gives each party only what it reads, and the matrices
to plant are drawn as they are read. -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G}

/-! ## The order of echoes -/
def ShapesC : Prop := ∀ (G : Setup) (ρ : Rules G) (s : Crs G) (t : Task G) j, ρ.Ok → t.Ok →
  (∀ x, Shape 0 0 ((scene ρ s t).partyC j x).run) ∧ ∀ c, Shape 0 0 (newcomer (G := G) j c).run

def NeversC : Prop := ∀ (G : Setup) (ρ : Rules G) (s : Crs G) (t : Task G) j x, ρ.Ok → t.Ok → t.to = none →
  Never ((scene ρ s t).partyC j x).run

/-! ## The first game -/
variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
def midC : (x : Op F ⊕ Prim Γ) → (Parties G × K.σ) × Gadgets Γ →
    Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × (Parties G × K.σ) × Gadgets Γ)
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (partiesC ρ s x z.1.1)).serve K.around z.1.2
  | .inr x, z => (fun r => (r.1, z.1, r.2)) <$> sample (gadgets x z.2)
def midGameC (A : Attacker F Γ α) : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (wired L A (i, s)).serve (midC ρ s K) ((⟨[], [], 0⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
  (· = true) <$> K.last a z.1.2

/-! ## The second game -/
def plainC : (x : Op F) → World G → Mid F (x.Ans × World G)
  | .base x, w => answerC ρ s (realC ρ s) (.base x) w
  | .look, w => answerC ρ s (realC ρ s) .look w
  | .pass c v, w => answerC ρ s (realC ρ s) (.pass c v) w
  | .start j t W, w => logged w False (answerC ρ { s with W := W } (realC ρ s) (.start j t))
  | .step c r held _ y, w => do
    let some a := w.runs[c]? | pure (none, w)
    let some (e, k) := a.wait | pure (none, w)
    if (a.dg.2 = [] → r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
        ∀ n ∈ e, w.Tests a.party n a.dg then
      let (g, w) ← if e = some .four then w.four (realC ρ s) a.dg else pure (0, w)
      let given := if e = some .one then if a.party ∈ a.dg.1.new then
        y + ∑ i ∈ a.dg.1.old \ G.C, (w.nearTag .one a.dg i).elim 0 (·.dealing a.party) else 0 else a.given
      let coin := if a.party ∈ a.dg.1.old ∧ e ∈ [some .one, some .two, some .three] then w.coin (e.getD .final) a.dg else (0, 0, 1, 0)
      logged w a.Leads fun w => w.settle (realC ρ s) c { a with dg := (a.dg.1, r :: a.dg.2), given := given }
        (k ⟨r.body, held, given, coin, g, none⟩)
    else pure (none, { w with runs := w.runs.set c { a with wait := none } })
set_option maxRecDepth 4000 in
/-- A late opening. -/
def lateC (n : Name G) (e : Echo) (i : Party G) (d : Digest G) (c : Piece × Γ.W) (z : HybSt K Γ) : Prog K.Z K.V (Piece × HybSt K Γ) := do
  let ((y, w), k) ← (ofCoins (Engine.Shared.answerC ρ (fun _ => s) (realC ρ s) (.coin e d) z.1.1)).serve K.around z.1.2
  let v : Coins G × Coin ← sample Γ.plan.μ; let u : Matrices ← sample Γ.plan.ν
  let a := earlier ((w.runs.map fun a => (a.party, a.dg, a.wait.bind (·.1))).take ((n.2 i).elim id id)) + 1
  let (u, T) ← sample (if e = .two then plant (a % (L.tries + 1)) (n.1.new.sort (· ≤ ·)) u z.2.2 else .pure (u, z.2.2))
  (fun r => (r.1, (w, k), { z.2.1 with toss := r.2 }, T)) <$> sample (Tosses.opening (P := Γ.plan) (n, e) i d c
    (mix e y v) u z.2.1.toss)
def hybC : (x : Op F ⊕ Prim Γ) → HybSt K Γ → Prog K.Z K.V (Two (Op.Ans F) (Prim.Ans Γ) x × HybSt K Γ)
  | .inl (.start j t _), z => sample (cited s L t z.2.2) >>= fun y =>
    (fun r => (r.1.1, (r.1.2, r.2), z.2.1, y.2)) <$> (ofCoins (plainC ρ s (.start j t y.1) z.1.1)).serve K.around z.1.2
  | .inl x, z => (fun r => (r.1.1, (r.1.2, r.2), z.2)) <$> (ofCoins (plainC ρ s x z.1.1)).serve K.around z.1.2
  | .inr (.toss (.reveal (n, e) i d)), z => match z.2.1.toss.vowed ((n, e), i) with
    | some (c, none) => lateC ρ s L K n e i d c z
    | _ => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables (.toss (.reveal (n, e) i d)) z.2.1)
  | .inr x, z => (fun r => (r.1, z.1, r.2, z.2.2)) <$> sample (tables x z.2.1)
def hybGameC (A : Attacker F Γ α) : Prog K.Z K.V Prop := do
  let s₀ : Crs G ← draws crs; let c : Matrices ← sample (each 128 fun _ => matrix)
  let s : Crs G := { s₀ with W := fun j => nth c (G.point j - 1) }
  let (i, k) ← K.init
  let (a, z) ← (wired L A (i, s)).serve (hybC ρ s L K)
    ((⟨[], [], [], []⟩, k), ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩, fun y =>
      if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none)
  (· = true) <$> K.last a z.1.2

/-! ## The steps -/
/-- From the real game to ideal tags, ciphertexts and tosses. -/
def RealsC : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker F Γ α) n q, Bounded A n q → chanceC ρ L K A ≤ (Env.random K.ν).Pr (midGameC ρ L K A) + costC ρ L K A n q
/-- The middle step. -/
def MiddleC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α) n q, G.Ok → ρ.Ok → Blind K → Bounded A n q →
  (Env.random K.ν).Pr (midGameC ρ L (K.after ρ.lay) A) ≤ (Env.random K.ν).Pr (hybGameC ρ L (K.after ρ.lay) A)
/-- From the second game to the network. -/
def IdealsC : Prop := ∀ (G : Setup) (α : Type) (K : Rest G α) (ρ : Rules G) (Γ : Suite G) (L : Limits)
  (A : Attacker K.face Γ α), G.Ok → ρ.Ok →
  (Env.random K.ν).Pr (hybGameC ρ L (K.after ρ.lay) A) ≤ (Engine.Shared.gameC (naming L G) ρ (K.after ρ.lay)).chance (compile L A)
theorem compiles_ofC (h₁ : RealsC) (h₂ : MiddleC) (h₃ : IdealsC) : CompilesC := fun G α K ρ Γ L A n q hG hρ hK hA =>
  (h₁ G α _ _ ρ Γ L A n q hA).trans (add_le_add_left ((h₂ G α K ρ Γ L A n q hG hρ hK hA).trans (h₃ G α K ρ Γ L A hG hρ)) _)
theorem realizes_ofC (h : CompilesC) (hN : Names) (hE : Engine.ClaimSharedDrawnC) : RealizesC := fun G α K D ρ Γ L A n q hG hρ hK hA hD =>
  (h G α K ρ Γ L A n q hG hρ hK hA).trans (add_le_add_left (hE G α K D ρ _ _ hG (hN G L hG) hρ hD) _)
end MoulinUnaided.EngineWire
