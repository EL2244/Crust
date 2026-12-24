import Refine.GlazeLasting.Statement.SetupDesk
import Refine.MoulinUnaided.Statement.Met
/-! # The lattice engine on the layout of a set-up (section 5 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Moulin (Fp P)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Box Seat Stocks Wide calls filled)
open _root_.Moulin.Engine (Scene Var)

namespace Ask
variable (a : Ask)
/-- The opened products, which are the squares of the sources, and those that place i of n is handed, counted from the first product. -/
def opened : List ℕ := List.range' (16384 * 3) 16384
def held (i n : ℕ) : List ℕ := (List.range (16384 * a.pairs.length)).filter fun x => x / 16384 % n = i ∧ x ∉ opened
/-- The code numbers the slots of all ciphertexts, and then those of all pairs. -/
def placeOf : Var → ℕ | .inl x => 16384 * x.1.val + x.2.val | .inr x => 16384 * (a.ciphertexts + x.1.val) + x.2.val
def Inside : Var → Prop | .inl x => x.1.val < a.ciphertexts | .inr x => x.1.val < a.pairs.length
/-- The scene has the layout of the request, and the party j has its place among the signers of the seat. -/
structure Sits {G : Moulin.Engine.Setup} (D : Scene G) (j : Moulin.Engine.Party G) (σ : Seat) : Prop where
  layout : D.L.cts = a.ciphertexts ∧ D.L.pairs = a.pairs.map (fun p => (.ofNat 176 p.1, .ofNat 176 p.2)) ∧ ∀ p c, D.L.shown p c ↔ p.val = 3
  signers : σ.signers = (MoulinUnaided.Engine.signers D).map G.point ∧ D.T ≤ 128
  place : (MoulinUnaided.Engine.signers D)[σ.place]? = some j
end Ask
/-- Each seat among the parties of a request has such a scene. -/
def Scenes : Prop := ∀ (a : Ask) (σ : Seat), a.Fits → σ.signers = a.indices → σ.place < a.N →
  ∃ (G : Moulin.Engine.Setup) (D : Scene G) (j : Moulin.Engine.Party G), a.Sits D j σ

variable [Ext]
/-- The final check reads from p, also after calls that wipe the shares, the weighted sum of the opened forms and of their values. -/
def Weighs (a : Ask) (p : moulin_mpc.program.Program) (seen : List (Moulin.Engine.Form × Fp)) : Prop :=
  ∀ f p', Relation.ReflTransGen (fun x y => moulin_mpc.program.Program.shed x = ok y) p p' →
    moulin_mpc.program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ y =>
      let sum := ∑ i, filled P seen.length f i • seen[i]
      y.1.val.length = 16384 * (a.ciphertexts + a.pairs.length) ∧ (∀ v, a.Inside v → Word y.1.val[a.placeOf v]! (sum.1.1 v)) ∧
        Word y.2 (sum.2 - sum.1.2) ⦄
/-- **The engine meets the box** on the layout of a request at each seat, and an expanded reference string that passes the test is ready. -/
def Boxed : Prop := Wide → ∀ s a L, ShapeIs s a → s.layout = ok L → ∀ (G : Moulin.Engine.Setup) (D : Scene G) j σ, a.Sits D j σ →
  ∃ B : Box moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine L (MoulinUnaided.Engine.lattice calls j D Ask.opened a.held) σ,
    B.nf = 16384 * a.ciphertexts ∧ B.np = 16384 * a.pairs.length ∧ (∀ c, MoulinUnaided.Engine.Expanded calls c → Stocks c L σ.crs σ.signers → B.Ready c) ∧
    ∀ p seen, Weighs a p seen → B.Weighed p (MoulinUnaided.Met.read seen)
/-- **expand** keeps a reference string expanded with all that it held, and makes it pass the test of the set-up. -/
def Expands : Prop := Wide → ∀ q a L c, RequestIs q a → q.shape.layout = ok L → MoulinUnaided.Engine.Expanded calls c → c.keys.val.length < 2 ^ 63 →
  q.expand c ⦃ d => MoulinUnaided.Engine.Expanded calls d ∧ Stocks d L (some a.seed) a.indices ∧ (∀ L s S, Stocks c L s S → Stocks d L s S) ∧
    d.keys.val.length ≤ c.keys.val.length + 128 ⦄
def Engine.Claim : Prop := Scenes ∧ ∀ [Ext], Boxed ∧ Expands
end Refine.GlazeLasting.Setup
