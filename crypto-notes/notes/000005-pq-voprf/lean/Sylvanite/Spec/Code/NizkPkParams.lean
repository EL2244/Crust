import Sylvanite.Spec.Code.NizkPkTables
import Sylvanite.Spec.Math.Nizk.Key
/-!
When a Rust suite and its cosine table describe a key proof configuration: `GroupAgrees` for a group and `PkAgrees`
for the whole configuration.
-/
open Aeneas Aeneas.Std sylvanite_core Finset
namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params}

structure GroupAgrees (P : Params) (g : params.Group) (G : Grp) (first count : ℕ) : Prop where
  first : g.first.val = first
  count : g.count.val = count
  f2 : (g.f2.val : ℤ) = G.F2 ∧ g.f2.val < P.q
  fb : g.fb.val = G.fb ∧ G.fb ≤ 64
  spectral : g.spectral = G.spectral
  nb : g.nb.val = G.nb ∧ G.nb ≤ 64
  bd : G.spectral = true → ∀ i < P.N / 2,
    G.bd i = (g.bd.val[clsOf P.d i]!.val : ℤ) ∧ g.bd.val[clsOf P.d i]!.val < P.q

/-- The numbers of a Rust suite and the cosine table are those of `c`, and they are small enough for the code. -/
structure PkAgrees (s : params.Suite) (cos : Array I32 257#usize) (c : KeyCfg P) : Prop where
  ok : ∃ lam a, c.Ok lam a
  dims : s.deg.val = P.N ∧ s.s.val = P.s ∧ s.d.val = P.d ∧ s.n.val = P.n ∧ s.m.val = P.m ∧
    s.tau.val = P.e + 1
  small : P.N ∣ 512 ∧ 8 ∣ P.N ∧ P.n ≤ 16 ∧ P.m ≤ 16 ∧ P.e ≤ 1 ∧ 2 ∣ P.d ∧ P.d ≤ 256 ∧ P.d ≤ P.N
  pk : s.pk.log_d.val = c.logD ∧ s.pk.k.val = c.k ∧ s.pk.rows.val = c.nr ∧ s.pk.ell.val = c.l ∧
    s.pk.eta.val = c.η ∧ s.pk.rho.val = c.ρ ∧ s.pk.grind.val = c.g ∧ s.pk.jg.val = c.J ∧
    s.pk.tg2.val = c.T2 ∧ s.pk.zbg.val = c.zb
  sizes : c.logD ≤ 16 ∧ c.logk ≤ 9 ∧ 2 ≤ c.l ∧ c.l ≤ c.k + 1 ∧ c.l ≤ 256 ∧ c.η ≤ 256 ∧ c.ρ ≤ 8 ∧
    c.g < 64 ∧ c.nr ≤ 2048 ∧ c.nb = 3 ∧ Nat.clog 2 (c.k + c.l + 1) + 2 ≤ c.logD ∧
    2 ^ (c.bits - 1) ≤ P.q ∧ P.q < 2 ^ c.bits
  guard : 8 ∣ c.J ∧ c.J ≤ 1024 ∧ ne P * P.N * P.q < 2 ^ 65 ∧ 1 ≤ c.zb ∧ 2 ^ c.zb ≤ P.q
  blocks : c.B ≤ 2 ^ 64 ∧ c.ρ * (c.J + c.nc) ≤ 2 ^ 24
  prim : s.prim.val < P.q ∧ ∀ b ≤ 16, primRoot P.q s.prim.val b ^ 2 ^ b = -1
  psi : c.ψD = primRoot P.q s.prim.val c.logD ∧ c.ψk = primRoot P.q s.prim.val c.logk
  cos : (∀ u < 257, 0 ≤ cos.val[u]!.val ∧ cos.val[u]!.val ≤ 512) ∧ c.C.κ = 8 ∧
    ∀ u < 2 * P.N, c.C.T u = specT (cos.val.map (·.val)) P.N u
  g₀ : GroupAgrees P s.pk.groups.val[0]! c.C.g₀ 0 (first₁ P)
  g₁ : GroupAgrees P s.pk.groups.val[1]! c.C.g₁ (first₁ P) (P.m * ((P.e + 1) * P.m))
  g₂ : GroupAgrees P s.pk.groups.val[2]! c.C.g₂ (first₂ P) (P.e + 1)

end Sylvanite.Impl
