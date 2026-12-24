import Glaze.Game.Quantum.Statement.AllOracles

/-! # `G` in superposition: where the bound is void, and what the seeds serve

Calls of `G` count in `q` and `h`, so they enter the terms of the argument at 192 bits, which never reads `G`. The claims of `Statement/Joined` keep content up to `2¹⁸⁰` classical calls of `G`, and
those of `Statement/AllOracles` do not replace them there. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Classical OnEngine
open MoulinUnaided.EngineWire (Suite wire)

/-- **Where the bound is void**: from `d q = 2¹⁹⁰` on, and from `2¹²⁵` calls of either kind on, also calls of `G` alone. There the bounds of `AllSecure` hold for each program. -/
def AllVoid : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker M Φ) (n : Numbers) Qr k e q d h l m (x : ℝ),
  Γ.Fits n → 0 ≤ x → 2 ^ 190 ≤ d * q ∨ 2 ^ 125 ≤ q + (h + 520 * l) →
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)
/-- **The cost of the tosses where the bound has content**, at `2⁹⁶` queries in `2⁶⁴` layers, `2⁹⁶` classical calls and `2⁷²` messages. The term for seeds leads. -/
def TossContent : Prop := ∀ q ≤ 2 ^ 96, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 96, ∀ m ≤ 2 ^ 72, tossLoss (.quantum q d h) m ≤ 1 / 2 ^ 136
/-- **Two facts on seeds.** The first honest party, who is the late holder of a seeded step, starts no session that deals, and the matrices at the start are the constants. Other parties may start
such a session. That no seed serves a pool follows by reading, since only the first honest party stores the matrices of a seed. -/
def Unseeded : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (Φ : Suite G),
  (∀ W j (t : Moulin.Engine.Task G) w, (Moulin.Engine.honest t.old).head? = some j → t.to.isSome →
    wire (F := F) (Γ := Φ) OnWire.limits W (.start j t) w = (MoulinUnaided.EngineWire.op .look >>= fun _ => pure (false, w))) ∧
  ∀ s : Moulin.Engine.Crs G, (OnWire.desk s).seeded (0, 0) = some fun k : Fin 128 => Moulin.Engine.nth s.W k
/-- **The lattice layers of `AllEach` run the solvers in `allAdvantages`.** -/
def LatticeTied : Prop := ∀ (G : Moulin.Engine.Setup) (F : Moulin.Engine.Face G) (Φ : Suite G) (α ι : Type) (L : Layer _ _ α ι Nothing Bool) A,
  ((byPoints (F := F) Φ).comp L).run A = L.run ((byPoints Φ).run A)

end Glaze.Game.Quantum.Tossing
