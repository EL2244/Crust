import Sylvanite.Spec.Code.Hashing
import Sylvanite.Proof.Impl.NizkDefs
import Sylvanite.Proof.Impl.Ext
import Sylvanite.Proof.Impl.Ntt
import Sylvanite.Spec.Nizk.Wire
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Spec.Nizk.Key
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Gen.NizkStmt
import Sylvanite.Gen.T.NizkA
import Sylvanite.Gen.T.NizkB
import Sylvanite.Gen.NizkPk
/-! What the parameter structures of the proof-system code must satisfy. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

/-- The upper half of the INIT tag. -/
def Decs.dom (p : nizk_decs.Decs) : ℕ := 0x53 * 2 ^ 24 + 2 ^ 16 + p.suite.val * 2 ^ 8 + p.sys.val

/-- `B` is the number of blocks that the specification keeps of each stream. -/
structure Decs.WF (q : ℕ) (p : nizk_decs.Decs) (B : ℕ) : Prop where
  sys : p.sys.val % 8 = 0
  psi_lt : p.psi.val < q
  psi : (p.psi.val : ZMod q) ^ 2 ^ p.logn.val = -1
  logn : p.logn.val ≤ 16
  lc : 2 ≤ p.lc.val ∧ p.lc.val + 2 ≤ p.logn.val
  d1 : 2 ≤ p.d1.val ∧ p.d1.val ≤ 2 ^ p.lc.val
  rows : p.nopen.val ≤ p.nr.val ∧ p.nr.val ≤ 2 ^ 12 ∧ p.eta.val ≤ 2 ^ 8
  ell : 1 ≤ p.ell.val ∧ p.ell.val ≤ 2 ^ 8
  grind : p.grind.val < 64
  blocks : p.eta.val * p.nr.val * 256 ≤ 17 * B ∧ p.ell.val * 256 + 1 ≤ 17 * B ∧ B ≤ 2 ^ 64

structure Proj.WF (q : ℕ) (p : nizk_proj.Proj) (B : ℕ) : Prop where
  rows : 8 ∣ p.rows.val ∧ p.rows.val ≤ 2 ^ 10
  cols : 8 ∣ p.cols.val ∧ p.cols.val ≤ 2 ^ 20 ∧ p.cols.val * q < 2 ^ 65
  zb : 1 ≤ p.zb.val ∧ 2 ^ p.zb.val ≤ q
  blocks : p.rows.val / 4 * (p.cols.val / 8) ≤ 17 * B

/-- The segments lie inside a vector of length `n` and fill the columns. -/
structure Proj.SegsOk (q : ℕ) (p : nizk_proj.Proj) (n : ℕ) : Prop where
  inside : ∀ g ∈ p.segs.val, g.off.val + g.len.val ≤ n ∧ g.weight.val < q
  total : (p.segs.val.map (·.len.val)).sum = p.cols.val

/-- The weighted segments of `s`, one after another. -/
def gatherF {q : ℕ} : List nizk_proj.Seg → (ℕ → ZMod q) → ℕ → ZMod q
  | [], _, _ => 0
  | g :: gs, s, j =>
    if j < g.len.val then (g.weight.val : ZMod q) * s (g.off.val + j) else gatherF gs s (j - g.len.val)

/-- `r` holds the words of the matrix of projection `p` on stream `sid` of `x`. -/
def RWords {B : ℕ} (p : nizk_proj.Proj) (r : List U64) (x : Raw B) (sid : Fin 2) : Prop :=
  wordsV r = (List.range (p.rows.val / 4 * (p.cols.val / 8))).map (x.stream sid)

/-- A function on `Fin n`, extended by zero. -/
def ext0 {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : ℕ) : α := if h : i < n then f ⟨i, h⟩ else 0

structure ParamsA.WF (q : ℕ) [Fact q.Prime] (p : nizk_a.ParamsA) (B : ℕ) : Prop where
  decs : Decs.WF q p.decs B
  p1 : Proj.WF q p.p1 B
  p2 : Proj.WF q p.p2 B
  s1 : Proj.SegsOk q p.p1 (p.nw.val + p.ne.val)
  s2 : Proj.SegsOk q p.p2 (p.nw.val + p.ne.val)
  beta : p.beta.val < q
  ext : Ext.WF q p.ext p.e.val p.beta.val
  d1 : p.decs.d1.val = p.k.val + p.decs.ell.val + 1
  nopen : p.decs.nopen.val = p.m.val + p.e.val
  nr : p.decs.nr.val = p.m.val + p.e.val + p.e.val
  mu : 1 ≤ p.mu.val ∧ p.mu.val ≤ 11
  cube : p.m.val + 2 * p.mu.val ≤ 2 ^ p.mu.val ∧ 2 * p.mu.val ≤ p.k.val
  fits : p.nw.val + (p.p1.rows.val + p.p2.rows.val) ≤ p.m.val * p.k.val
  sizes : p.ne.val ≤ 2 ^ 15 ∧ p.k.val ≤ 2 ^ 10
  blocks : p.e.val * (p.p1.rows.val + p.p2.rows.val) * 256 ≤ 17 * B ∧ p.e.val * 256 ≤ 17 * B

/-- The specification of tail A for the parameters `p` and two projections. -/
noncomputable abbrev ParamsA.tail {q : ℕ} [Fact q.Prime] (p : nizk_a.ParamsA) [NeZero p.e.val]
    [Fact (Irreducible (Polynomial.X ^ p.e.val - Polynomial.C (p.beta.val : ZMod q)))] (bits B : ℕ) {St : Type}
    (p₀ : Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val)
    (p₁ : Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val) :=
  TailA.ofStreams (K := Kx p.e.val (p.beta.val : ZMod q)) B bits p.decs.logn.val p.mu.val p.decs.ell.val p.decs.eta.val p.decs.grind.val
    (Kx.basis p.e.val (p.beta.val : ZMod q)) (nttPoint p.decs.logn.val (p.decs.psi.val : ZMod q))
    (Front.ofProj p₀ p₁)

/-- The statement held by `key` and `st` is `s`: the derived values are `ct - M w` for the flat matrix `M`,
`adjoint` applies its transpose, and the projections read the segments of `w` and the derived values. -/
structure StmtRep {q : ℕ} [Fact q.Prime] (z : zq.Zq) (t : ntt.Ntt) (p : nizk_a.ParamsA)
    (key : Slice (alloc.vec.Vec VecU)) (st : nizk_a.Stmt) {St : Type} (s : St)
    (p₀ : Proj q St p.m.val p.k.val p.p1.rows.val p.p1.cols.val)
    (p₁ : Proj q St p.m.val p.k.val p.p2.rows.val p.p2.cols.val)
    (M : ℕ → ℕ → ZMod q) (ct : ℕ → ZMod q) : Prop where
  adj : ∀ (ge : Slice U64) f, IsVec q p.ne.val ge.val f →
    nizk_stmt.adjoint z t p.shape key st.x0.deref st.x1.deref ge
      ⦃ o => IsVec q p.nw.val o.val fun i => ∑ j ∈ range p.ne.val, f j * M j i ⦄
  ct_eq : IsVec q p.ne.val st.ct.val ct
  lin₀ : ∀ W j, p₀.lin s W j = gatherF p.p1.segs.val (glue p.nw.val (unroll _ _ W)
    fun a => -∑ i ∈ range p.nw.val, M a i * unroll _ _ W i) j
  lin₁ : ∀ W j, p₁.lin s W j = gatherF p.p2.segs.val (glue p.nw.val (unroll _ _ W)
    fun a => -∑ i ∈ range p.nw.val, M a i * unroll _ _ W i) j
  off₀ : ∀ j, p₀.off s j = gatherF p.p1.segs.val (glue p.nw.val 0 ct) j
  off₁ : ∀ j, p₁.off s j = gatherF p.p2.segs.val (glue p.nw.val 0 ct) j
  mask₀ : ∀ r, (p₀.mask r).1.val * p.k.val + (p₀.mask r).2.val = p.nw.val + r
  mask₁ : ∀ r, (p₁.mask r).1.val * p.k.val + (p₁.mask r).2.val = p.nw.val + p.p1.rows.val + r
  test₀ : p₀.T2 = p.p1.zsq.val ∧ p₀.zb = p.p1.zb.val
  test₁ : p₁.T2 = p.p2.zsq.val ∧ p₁.zb = p.p2.zb.val

structure ParamsB.WF (q : ℕ) [Fact q.Prime] (p : nizk_b.ParamsB) (B logk logq : ℕ) (ψk ψq : ZMod q) : Prop where
  decs : Decs.WF q p.decs B
  k : p.k.val = 2 ^ logk ∧ logk ≤ 9
  nq : p.nq.val = 2 ^ logq ∧ p.dq1.val ≤ p.nq.val
  tk : Ntt.WF p.tk q logk ψk
  tq : Ntt.WF p.tq q logq ψq
  kinv : p.kinv.val < q ∧ (p.kinv.val : ZMod q) * p.k.val = 1
  d1 : p.decs.d1.val = p.k.val + p.decs.ell.val + 1
  dq1 : p.dq1.val = 2 * (p.k.val + p.decs.ell.val) + (p.k.val - 1) + 1
  ell : 2 ≤ p.decs.ell.val ∧ p.decs.ell.val ≤ p.k.val + 1
  nopen : p.decs.nopen.val = p.m.val + p.rho.val * 3
  nr : p.decs.nr.val = p.m.val + p.rho.val * 3 + p.rho.val
  rho : p.rho.val ≤ 8
  quad : p.quad.val.length ≤ 2 ^ 12 ∧ ∀ t ∈ p.quad.val, t.val.length ≤ 2 ^ 12 ∧
    ∀ uv ∈ t.val, uv.1.val < p.m.val ∧ uv.2.val < p.m.val

/-- The weights `co` (`m` rows first, then the quadratic terms `quad`) give the polynomial `body`. -/
def FormB {q : ℕ} {m k : ℕ} (quad : List (alloc.vec.Vec (Usize × Usize)))
    (interp : (Fin k → ZMod q) → Polynomial (ZMod q))
    (body : (Fin m → Polynomial (ZMod q)) → Polynomial (ZMod q)) (co : ℕ → ZMod q) : Prop :=
  ∀ P, body P = ∑ i : Fin m, interp (fun c => co (i * k + c)) * P i +
    ∑ t ∈ range quad.length, interp (fun c => co ((m + t) * k + c)) *
      ((quad[t]!).val.map fun uv => ext0 P uv.1.val * ext0 P uv.2.val).sum

/-- The sizes in `p` are those of the specification. -/
structure ParamsB.Dims (p : nizk_b.ParamsB) (m k l η ρ nb dq : ℕ) : Prop where
  m_eq : p.m.val = m
  k_eq : p.k.val = k
  l_eq : p.decs.ell.val = l
  η_eq : p.decs.eta.val = η
  ρ_eq : p.rho.val = ρ
  nb_eq : 3 = nb
  dq_eq : p.dq1.val = dq + 1

/-- The coins of tail B are the entries of `f`: blinding values, then the rows `B`, `A`, `M`. -/
structure CoinsB {q m k l η ρ nb : ℕ} (c : TailB.Coins (ZMod q) m k l η ρ nb) (f : ℕ → ZMod q) : Prop where
  r : ∀ i j, c.r i j = f (i * (l + 1) + j)
  B : ∀ j s i, c.B j s i = f (m * (l + 1) + (j * nb + s) * (k + l + 1) + i)
  A : ∀ j i, c.A j i = f (m * (l + 1) + (ρ * nb + j) * (k + l + 1) + i)
  M : ∀ j i, c.M j i = f (m * (l + 1) + (ρ * nb + ρ + j) * (k + l + 1) + i)

/-- The raw challenge of round `i` from the state `h`; it is `(w.oracle B hashFn).xof (.chal i h)` for
every wire `w` with this `dom`. -/
noncomputable def chalX (B dom i : ℕ) (h : Digest) : Raw B :=
  ((⟨dom, fun _ => none, fun _ _ => none, fun _ => []⟩ : Wire Unit Unit Unit).oracle B hashFn).xof
    (.chal i h)

/-- `pk_forms` fails exactly when the batching challenge does not decode, and otherwise returns the batched
forms and targets of `T` for the statement `s`. -/
def PkFormsOk {q : ℕ} [Fact q.Prime] (z : zq.Zq) (t : ntt.Ntt) (p : nizk_pk.ParamsPk) (st : nizk_pk.PkStmt)
    {St Con Grp : Type} [Fintype Con] [Fintype Grp] {B m k l η J ρ nb dq : ℕ}
    (T : TailB (ZMod q) St (Raw B) Con Grp m k l η (J + 0) ρ nb dq) (s : St) : Prop :=
  ∀ (h : Array U64 num(digestWords)#usize) (r zv : Slice U64) (x₁ : Raw B) (zf : Fin (J + 0) → ZMod q),
    RWords p.guard r.val x₁ 0 → IsVec q J zv.val (ext0 zf) →
    nizk_pk.pk_forms z t p st h r zv ⦃ o =>
      match T.decβ (chalX B (Decs.dom p.b.decs) 2 (digestV h)) with
      | none => o = none
      | some β => ∃ co ts cf, o = some (co, ts) ∧
          IsMat q ρ ((m + p.b.quad.val.length) * k) co.val cf ∧
          IsVec q ρ ts.val (ext0 fun j => T.formT s x₁ (β j) zf) ∧
          ∀ j : Fin ρ, FormB p.b.quad.val T.interp (T.body s x₁ (β j)) (cf j) ⦄

end Sylvanite.Impl
