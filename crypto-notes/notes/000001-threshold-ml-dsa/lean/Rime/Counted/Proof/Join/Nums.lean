import Rime.Counted.Proof.Forgery.Law
import Rime.Counted.Proof.Join.Top
import Rime.Counted.Proof.Join.Toy
import Rime.Counted.Proof.Kem.Pair
import Rime.Counted.Proof.Kem.Top
import Rime.Counted.Proof.KeyBox.Bottom
import Rime.Counted.Proof.Lattice.Stub
import Rime.Counted.Proof.Laws.All
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
import Rime.Counted.Proof.Steering.Patch
import Rime.Counted.Proof.Sums.Top
import Rime.Counted.Proof.Upper.Top
open Rime.Counted.KeyBox Rime.Counted.Sums
noncomputable section
namespace Rime.Counted.Join
variable (x : Caps)
def ways : ℕ := 2 ^ 22 + 2 ^ 8
def boxing (s : ℕ) (p : Rates) (e : Price) : Boxing :=
  ⟨3000, 1700000, s, ways, { a := 6300, β := 10, req := 2 }, { a := 32 }, Upper.movePrice x, Upper.endPrice x, e, wayCell, p, wayRates⟩
def latting (s call : ℕ) (e a : Price) : Latting :=
  ⟨106000, 124000, s, ways, 9140, { a := 8000, β := 13 }, { a := 450010 }, e, a, wayCell, { a := 2744000000 }, sumsRates x.ρ, idealRates x.ρ,
    { op := { a := 18810 }, call := { a := call, call := 1 }, bit₀ := 4, bit₁ := 1 }, wayRates⟩
def nums (ans : Rime.Row → ℕ → ℕ → ℕ) (x : Caps) : Nums where
  mark := mark
  turn := turn
  euf := euf x
  kem := boxing x 1500004 (Kem.kemRates x) Kem.endPrice
  prf := boxing x 1600004 (Kem.prfRates x) Kem.endPrice
  lat := boxing x 250000 (bottomRates x) { a := 3000 }
  pair := ⟨4304, 2 ^ 10 + 2 ^ 8, { a := 40100, μ := 2, cell := 1, req := 1 }, {}, wayCell, wayRates⟩
  rand := ⟨4804, 2 ^ 14 + 2 ^ 8, { a := 7000, ψ := 1, cell := 1, req := 1 }, { a := 50000 }, wayCell, wayRates⟩
  key := latting x 1237000 50 { a := 971625000, β := 76, call := 7, bit := 47886, long := 2 } { a := 629016000, γ := 2816, call := 9, bit := 3474 }
  sis := latting x 1219000 114 { a := 810909000, β := 69, call := 3, bit := 20614, long := 1 } { a := 629071000, γ := 2816, call := 17, bit := 56738 }
  fipsSize := ways
  fips := wayRates
  fipsCell := wayCell
  perms := perms x 1 .all
  work := Rime.Keygen.work x.G (Rime.Share.work x.ρ)
  cm := cmBits x
  ans := ans x.ρ
  size | 1 => 24 | 2 => 66020 | 3 => 68210 | _ => 1108210
theorem proved {ans} (a₁ : KemAns x 24 (ans x.ρ 1)) (a₂ : PrfAns x 66020 (ans x.ρ 2)) (a₃ : KeyAns x 68210 (ans x.ρ 3))
    (a₄ : SisAns x 1108210 (ans x.ρ 4)) : Proved x (nums ans x) :=
  have up (s p e spare) : (boxing x s p e).Up x spare := ⟨Outer.send_cert x, Upper.upper_cert x, boxWay_at x spare⟩
  have lat (s c e a) : (latting x s c e a).Up x := ⟨sumsCert x, idealCert x, sideWay_at x, Steering.patchCert x⟩
  ⟨mark_holds x, turn_holds x, euf_holds x, up .., Kem.kem_cert x, Kem.pair_cert x, pairWay_at x, up .., Kem.prf_cert x, Kem.rand_cert,
    keyWay_at x, up .., bottom_cert x, lat .., keyCert x, fipsWay_at x, lat .., sisCert x, Laws.laws x, Forgery.euf_law x, a₁, a₂, a₃, a₄,
    le_rfl, le_rfl, le_rfl⟩
theorem same {ans} (h) : nums ans (toy x.ρ h) = nums ans x := by with_unfolding_all rfl
end Rime.Counted.Join
