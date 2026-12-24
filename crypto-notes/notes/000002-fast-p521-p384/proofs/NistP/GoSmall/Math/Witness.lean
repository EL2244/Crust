import NistP.GoSmall.Math.Shapes
import NistP.GoSmall.Math.Nonce
/-! # Tests: the model on RFC 6979, A.2.6 and A.2.7, and premises that are met -/
namespace NistP.GoSmall
open Exec Hash

private def power (m x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else let h := power m x f (e / 2); if e % 2 = 1 then h * h % m * x % m else h * h % m
private def inv (m x : ℕ) := power m x 600 (m - 2)
private def modOps (p : ℕ) : Ops ℕ := ⟨0, 1, fun a b => (a + b) % p, fun a b => (a + p - b) % p, fun a b => a * b % p⟩

private def signed (c : Params) (H : Bytes → Bytes) (hlen : ℕ) (s : Shape) (d : ℕ) (h : Bytes) : ℕ × ℕ :=
  let A := modOps c.p
  let e := leftmost c h % c.n
  let k := nonce H hlen c (beBytes c.bytes d) e []
  let u := k * inv c.n 2 % c.n + s.ahead c.n
  let (g, t) := if s.count = 1 then let x := A.seen 3 216 s c.gx c.gy 7; (x.1, [x.2]) else A.kept (inv c.p) 3 216 s c.gx c.gy (some 5)
  let x := A.summed s.columns g (A.rows s 1 t t u u)
  let r := x.1.1 * inv c.p x.2.1 % c.p % c.n
  (r, (e + r * d) * inv c.n k % c.n)

#guard signed params384 sha384 48 ⟨64, 6, 1, 0, 0⟩ 0x6B9D3DAD2E1B8C1C05B19875B6659F4DE23C3B667BF297BA9AA47740787137D896D5724E4C70A825F872C9EA60D2EDF5 (sha384 (ascii "sample")) =
  (0x94EDBB92A5ECB8AAD4736E56C691916B3F88140666CE9FA73D64C4EA95AD133C81A648152E44ACF96E36DD1E80FABE46,
   0x99EF4AEB15F178CEA1FE40DB2603138F130E740A19624526203B6351D0A3A94FA329C145786E679E7B82C71A38628AC8)
#guard (signed params521 sha512 64 ⟨8, 66, 10, 0, 0⟩ 0x0FAD06DAA62BA3B25D2FB40133DA757205DE67F5BB0018FEE8C86E1B68C7E75CAA896EB32F1F47C70855836A6D16FCC1466F6D8FBEC67DB89EC0C08B0E996B83538 (sha512 (ascii "sample"))).1 =
  0x00C328FAFCBD79DD77850370C46325D987CB525569FB63C5D3BC53950E6D4C5F174E25A1EE9017B5D450606ADD152B534931D7D4E8455CC91F9B15BF05EC36E377FA

-- Under the key 1 (Q = G) equal signs leave verification inconclusive.
#guard
  let A := modOps params384.p
  let s : Shape := ⟨6, 64, 16, 0, 0⟩
  let (g, t) := A.kept (inv params384.p) 3 216 s params384.gx params384.gy none
  (A.summed 6 g (A.rows s 2 t t (5 + s.offset params384.n) (5 + s.offset params384.n))).2.1 = 0

example : ∃ g t, Starts 1 P384.G g ∧ Tables (shapeOf P384 5 8) 1 P384.G t :=
  let ⟨g, t, _⟩ := kept_spec (suits384 (5, 8) (by simp)) P384.G_isAff (a := none) nofun; ⟨_, _, g, t⟩

end NistP.GoSmall
