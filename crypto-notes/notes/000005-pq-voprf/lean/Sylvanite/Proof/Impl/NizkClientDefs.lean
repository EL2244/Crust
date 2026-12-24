import Sylvanite.Proof.Impl.NizkStmtDefs
import Sylvanite.Spec.Nizk.Client
/-! How the parameters and the statement of the client proof are read. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

/-- The statement part of `p` has the sizes of `P`. -/
structure PaShape (p : nizk_a.ParamsA) (P : Params) : Prop where
  wf : Shape.WF p.shape P.N
  e_le : P.e ≤ 1
  copies : p.shape.copies.val = P.G
  n : p.shape.n.val = P.n
  m : p.shape.m.val = P.m
  nb : p.shape.nb.val = (P.e + 1) * P.m
  nx : p.shape.nx.val = P.e * P.m
  nw : p.nw.val = Client.nW P * P.N
  ne : p.ne.val = P.G * (P.n + P.m + P.e * P.m) * P.N
  cols₀ : p.p1.cols.val = Client.n₀ P * P.N
  cols₁ : p.p2.cols.val = Client.n₁ P * P.N
  segs₀ : p.p1.segs.val.map (fun g => (g.off.val, g.len.val, g.weight.val)) =
    [(0, P.G * P.n * P.N, 1), (p.nw.val, P.G * P.n * P.N, 1),
     (P.G * P.n * P.N, P.G * ((P.e + 1) * P.m) * P.N, 1), (P.G * P.n * P.N, P.G * ((P.e + 1) * P.m) * P.N, P.L),
     (p.nw.val + P.G * P.n * P.N + P.G * P.m * P.N, P.G * (P.e * P.m) * P.N, 1)]
  segs₁ : p.p2.segs.val.map (fun g => (g.off.val, g.len.val, g.weight.val)) =
    [(p.nw.val + P.G * P.n * P.N, P.G * P.m * P.N, 1)]

/-- Entry `j` of a row of `U` or `V`, which has `(e + 1) m` entries; zero outside. -/
noncomputable def colAt {P : Params} (r : P.Col → P.Rq) (j : ℕ) : P.Rq :=
  ext0 (fun u : Fin ((P.e + 1) * P.m) => r (finProdFinEquiv.symm u)) j

/-- `[[Aᵀ, U], [t Bᵀ, t V]]`. -/
noncomputable def keyM {P : Params} (K : P.FullKey) (i j : ℕ) : P.Rq :=
  if i < P.n then
    if j < P.n then ext0 (fun a => ext0 (K.A a) i) j else ext0 (fun a => colAt (K.U a) (j - P.n)) i
  else P.tq *
    if j < P.n then ext0 (fun a => ext0 (K.B a) (i - P.n)) j
    else ext0 (fun a => colAt (K.V a) (j - P.n)) (i - P.n)

/-- The ring elements `u | t v | 0`. -/
noncomputable def ctRing {P : Params} (c : P.Ct) (i : ℕ) : P.Rq :=
  if i < P.G * P.n then ext0 (fun g => ext0 (c.u g) (i % P.n)) (i / P.n)
  else P.tq * ext0 (fun g => ext0 (c.v g) ((i - P.G * P.n) % P.m)) ((i - P.G * P.n) / P.m)

/-- The configuration that `p` holds. -/
noncomputable abbrev cfgOf (p : nizk_a.ParamsA) (P : Params) [NeZero p.e.val]
    [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod P.q)))] (bits B : ℕ)
    (fits : Client.nW P * P.N + (p.p1.rows.val + p.p2.rows.val) ≤ p.m.val * p.k.val) :
    ClientCfg P (Kx p.e.val (p.beta.val : ZMod P.q)) where
  logN := p.decs.logn.val
  μ := p.mu.val
  k := p.k.val
  nr := p.m.val
  l := p.decs.ell.val
  η := p.decs.eta.val
  g := p.decs.grind.val
  e := p.e.val
  J₀ := p.p1.rows.val
  J₁ := p.p2.rows.val
  T₀ := p.p1.zsq.val
  T₁ := p.p2.zsq.val
  zb₀ := p.p1.zb.val
  zb₁ := p.p2.zb.val
  bits := bits
  B := B
  basis := Kx.basis ..
  ψ := p.decs.psi.val
  fits := fits

/-- The projection for a fixed context, with its columns renumbered along `h`. -/
def projAt {q m k J c c' : ℕ} {St Ctx : Type} (p : Proj q (St × Ctx) m k J c) (x : Ctx) (h : c' = c) :
    Proj q St m k J c' where
  lin st := (LinearMap.funLeft _ _ (Fin.cast h)).comp (p.lin (st, x))
  off st j := p.off (st, x) (Fin.cast h j)
  mask := p.mask
  T2 := p.T2
  zb := p.zb

end Sylvanite.Impl
