import Refine.MoulinCore.Statement.Readings.Codes
import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinCore.Statement.Readings.Signing
import Refine.MoulinCore.Statement.Readings.Streams
import Moulin.Proof.Chain.WitSpec
import MoulinMajority.Model.Online
open Common Moulin.Proof Moulin.Sampler MoulinMajority
/-! # Some functions of the claims are those of the games -/
noncomputable section
namespace Refine.MoulinCore
open Finset Shared.Games moulin_core MoulinMajority Refine.Moulin

/-- The stream t starts with the bytes of the game's stream g. -/
def Starts (t : Xof) (g : MoulinMajority.Stream) : Prop := ∀ i < 2 ^ 25, t i = Moulin.Engine.nth g i
/-- The verifier, the choice of offset, the statistic, the draws and the bytes, with the caps under which both sides agree. -/
structure Joined : Prop where
  verify : ∀ (M : Type → Type 1) [Monad M] [LawfulMonad M] (H : Bytes → Out) pk m s,
    verify (M := M) (fun y => pure (H y)) pk m s = pure (Fips.Accepts H pk (Fips.muOf H pk m) s)
  steer : ∀ (M : Type → Type 1) [Monad M] [LawfulMonad M] r H A mu w,
    pickOffset (M := M) r (fun y => pure (H y)) A mu w = pure (Steer.steerOf r H A mu w)
  shift : ∀ k, modq (Steer.shiftInt k) = Chain.shiftOf k
  phase : ∀ (w : Vec 6 Fq) i, Steer.ph (w i) = enc' 14 w i
  statistic : ∀ {G : Setup} (t : MoulinMajority.Task G) d c τ (o : OutputShares), testShare t d c τ o =
    ∑ n ∈ range 2816, Gate.factor t.row c d n * slot (fun g => (o (.nonce τ) g).1) (n / 256) (n % 256) +
      ∑ n ∈ range 256, Gate.factor t.row c d (2816 + n) * (o (.cross τ) n).1 +
      ∑ k ∈ range 128, Gate.factor t.row c d (3072 + k) * (o .key (2816 + k)).1 + Gate.factor t.row c d 3200 * (o (.noise τ) 0).1
  uniform : ∀ t g m count k, Starts t g → (m.log2 + 8) / 8 ≤ 6 → count ≤ 2 ^ 21 → t.drawn m count k = g.draw m k
  gaussian : ∀ (t : ℕ → Xof) g (d : ℕ × ℕ) i, (∀ j < 4, Starts (t j) (g j)) → d.1 ≤ 20 → i < 2 ^ 16 →
    Draw.gaOf t (weights d.1 d.2) i = drawGa g d i
  table : ∀ k ∈ Icc 1 155, Run.gaTab k = Moulin.Sampler.c 13.2 155 16 k
  encode : encoded = MoulinMajority.encode
  pack : ∀ h n (x : Vals), MoulinMajority.pack [(h, n)] x = Bits.wrote (width h) ((List.range n).map fun i => if h then (x i).2.val else (x i).1.val)
  unpack : ∀ h n y, y.length = Form.size [(h, n)] → ∀ i < n, MoulinMajority.unpack [(h, n)] y i =
    if h then (0, ((Bits.taken (width h) n y).getD i 0 : Fq)) else (((Bits.taken (width h) n y).getD i 0 : Moulin.Fp), 0)
end Refine.MoulinCore
