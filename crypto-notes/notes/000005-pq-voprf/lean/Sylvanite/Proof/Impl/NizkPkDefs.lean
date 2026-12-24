import Sylvanite.Spec.Code.NizkPkDefs
import Sylvanite.Proof.Impl.NizkWf
import Sylvanite.Proof.Impl.RingDefs
import Sylvanite.Proof.Math.Nizk.KeyRel
import Sylvanite.Gen.T.NizkPk
/-! How the parameters and the statement of the key proof are read. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout

/-- `∑ x u • cs[u]`. -/
def batch {F : Type} [Field F] : List (Nizk.Con F) → (ℕ → F) → Nizk.Con F
  | [], _ => ⟨0, 0, 0⟩
  | c :: cs, x =>
    let r := batch cs fun u => x (u + 1)
    ⟨x 0 • c.lin + r.lin, x 0 • c.quad + r.quad, x 0 * c.rhs + r.rhs⟩

variable {P : Params}

/-- The row pairs of the elements `first, …, first + count - 1`, block by block; `r` rows per element. -/
def groupTerms (r first count : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range (r / 2)).map fun b => (List.range' first count).map fun e => (e * r + b, e * r + r / 2 + b)

/-- The quadratic terms in the order of the code. -/
def quadTerms (L : KeyLayout P) : List (List (ℕ × ℕ)) :=
  groupTerms (P.N / L.k) 0 (first₁ P) ++ groupTerms (P.N / L.k) (first₁ P) (P.m * ((P.e + 1) * P.m)) ++
    groupTerms (P.N / L.k) (first₂ P) (P.e + 1) ++
    (List.range' (L.bo₀ / L.k) (L.nr - L.bo₀ / L.k)).map fun r => [(r, r)]

structure GroupRep (P : Params) (g : params.Group) (bd : List U64) (G : Grp) (first count : ℕ) : Prop where
  first : g.first.val = first
  count : g.count.val = count
  f2 : (g.f2.val : ℤ) = G.F2 ∧ g.f2.val < P.q
  fb : g.fb.val = G.fb ∧ G.fb ≤ 64
  spectral : g.spectral = G.spectral
  nb : g.nb.val = G.nb ∧ G.nb ≤ 64
  bd : G.spectral = true → IsVec P.q (P.N / 2) bd fun i => (G.bd i : ZMod P.q)

/-- The part of the parameters that fixes the table and the constraints. -/
structure LayoutRep (p : nizk_pk.ParamsPk) (L : KeyLayout P) : Prop where
  ok : L.Ok
  small : P.N ≤ 1024 ∧ P.n ≤ 16 ∧ P.m ≤ 16 ∧ P.e ≤ 1 ∧ L.J ≤ 1024 ∧ L.k ≤ 512
  rows : p.b.m.val = L.nr
  k : p.b.k.val = L.k
  quad : p.b.quad.val.map (fun t => t.val.map fun uv => (uv.1.val, uv.2.val)) = quadTerms L
  guard : p.guard.rows.val = L.J ∧ p.guard.cols.val = ne P * P.N ∧ p.guard.zb.val = L.zb ∧
    p.guard.zsq.val = L.T2
  dims : p.deg.val = P.N ∧ p.s.val = P.s ∧ p.n.val = P.n ∧ p.m.val = P.m ∧ p.tau.val = P.e + 1 ∧
    p.nel.val = ne P
  bo : p.bo.val = L.bo₀
  nc : p.nc.val = L.J + L.nc
  len : p.groups.val.length = 3 ∧ p.bd.val.length = 3
  g₀ : GroupRep P p.groups.val[0]! p.bd.val[0]!.val L.C.g₀ 0 (first₁ P)
  g₁ : GroupRep P p.groups.val[1]! p.bd.val[1]!.val L.C.g₁ (first₁ P) (P.m * ((P.e + 1) * P.m))
  g₂ : GroupRep P p.groups.val[2]! p.bd.val[2]!.val L.C.g₂ (first₂ P) (P.e + 1)
  cos : IsMat P.q (P.N / 2) (P.N / 2) p.cos.val fun i j =>
    if j = 0 then 2 ^ L.C.κ else (L.C.T (j * (2 * i + 1) % (2 * P.N)) : ZMod P.q)
  hinv : p.hinv.val < P.q ∧ (p.hinv.val : ZMod P.q) * (P.N / 2 : ℕ) = 1

/-- All parameters of the key proof. -/
structure ParamsPk.Rep (z : zq.Zq) (p : nizk_pk.ParamsPk) (c : KeyCfg P) : Prop where
  lay : LayoutRep p c.toKeyLayout
  b : ∃ logq ψq, ParamsB.WF P.q p.b c.B c.logk logq c.ψk ψq
  guard : Proj.WF P.q p.guard c.B
  bits : z.bits.val = c.bits
  decs : p.b.decs.logn.val = c.logD ∧ (p.b.decs.psi.val : ZMod P.q) = c.ψD ∧ p.b.decs.ell.val = c.l ∧
    p.b.decs.eta.val = c.η ∧ p.b.decs.grind.val = c.g
  tail : p.b.rho.val = c.ρ ∧ c.nb = 3 ∧ p.b.dq1.val = c.dq + 1
  blocks : c.ρ * (c.J + c.nc) * 256 ≤ 17 * c.B ∧ c.ρ * (c.J + c.nc) ≤ 2 ^ 24

/-- Entry `u` of `M` holds the values of `a`. -/
def HatAt (L : KeyLayout P) (M : List VecU) (u : ℕ) (a : P.Rq) : Prop :=
  IsVec P.q P.N M[u]!.val fun c => L.hat c a

/-- `st` holds the key `K` in value form. -/
structure KeyRepPk (L : KeyLayout P) (st : nizk_pk.PkStmt) (K : P.FullKey) : Prop where
  len : st.a.val.length = P.n * P.n ∧ st.b.val.length = P.n * P.m ∧
    st.u.val.length = P.n * ((P.e + 1) * P.m) ∧ st.v.val.length = P.m * ((P.e + 1) * P.m)
  a : ∀ i j, HatAt L st.a.val (i.val * P.n + j.val) (K.A i j)
  b : ∀ i j, HatAt L st.b.val (i.val * P.m + j.val) (K.B i j)
  u : ∀ i (j : P.Col), HatAt L st.u.val (i.val * ((P.e + 1) * P.m) + (j.1.val * P.m + j.2.val)) (K.U i j)
  v : ∀ i (j : P.Col), HatAt L st.v.val (i.val * ((P.e + 1) * P.m) + (j.1.val * P.m + j.2.val)) (K.V i j)
  tinv : IsVec P.q P.N st.tinv.val fun c => L.hat c P.tinv

/-- `xs` holds the elements of `w` in value form. -/
def WitRepPk (L : KeyLayout P) (xs : List VecU) (w : WitQ P) : Prop :=
  xs.length = ne P ∧ ∀ a, HatAt L xs (eIx P a) (elt w a)

/-- The constraints of the three groups. -/
def grpAll (L : KeyLayout P) : List (Nizk.Con (ZMod P.q)) :=
  L.grpCons L.C.g₀ .inl L.go₀ L.bo₀ ++ L.grpCons L.C.g₁ (.inr ∘ .inl) L.go₁ L.bo₁ ++
    L.grpCons L.C.g₂ (.inr ∘ .inr) L.go₂ L.bo₂

/-- Bounds under which the tests modulo `q` are the integer tests. -/
structure NoWrap (L : KeyLayout P) (w : P.PkWit) : Prop where
  n₀ : Neg.nsqV (grp₀ w.Pr w.Pu) ≤ L.C.B2
  n₁ : Neg.nsqV (grp₁ w.Pv) ≤ L.C.B2
  n₂ : Neg.nsqV w.kt ≤ L.C.B2
  room : ∀ G ∈ [L.C.g₀, L.C.g₁, L.C.g₂], G.spectral = true → ∀ i < P.N / 2, G.bd i + (P.N / 2 : ℕ) * G.F2 < P.q

section
variable {F : Type} [Field F]

theorem batch_append (a b : List (Nizk.Con F)) (x : ℕ → F) :
    (batch (a ++ b) x).lin = (batch a x).lin + (batch b fun u => x (a.length + u)).lin ∧
    (batch (a ++ b) x).quad = (batch a x).quad + (batch b fun u => x (a.length + u)).quad ∧
    (batch (a ++ b) x).rhs = (batch a x).rhs + (batch b fun u => x (a.length + u)).rhs := by
  induction a generalizing x with
  | nil => simp [batch]
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun u => x (u + 1)
    have e : (fun u => x (cs.length + u + 1)) = fun u => x (cs.length + 1 + u) := by
      funext u; congr 1; omega
    rw [e] at h1 h2 h3
    simp only [List.cons_append, batch, h1, h2, h3, List.length_cons]
    exact ⟨(add_assoc ..).symm, (add_assoc ..).symm, (add_assoc ..).symm⟩

theorem batch_eq_sum (cs : List (Nizk.Con F)) (x : ℕ → F) :
    (batch cs x).lin = ∑ u ∈ range cs.length, x u • (cs.getD u ⟨0, 0, 0⟩).lin ∧
    (batch cs x).quad = ∑ u ∈ range cs.length, x u • (cs.getD u ⟨0, 0, 0⟩).quad ∧
    (batch cs x).rhs = ∑ u ∈ range cs.length, x u * (cs.getD u ⟨0, 0, 0⟩).rhs := by
  induction cs generalizing x with
  | nil => simp [batch]
  | cons c cs ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun u => x (u + 1)
    simp only [batch, h1, h2, h3, List.length_cons, sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    exact ⟨add_comm .., add_comm .., add_comm ..⟩

/-- The constraints `f 0, …, f (n - 1)`. -/
theorem batch_range (n : ℕ) (f : ℕ → Nizk.Con F) (x : ℕ → F) :
    (batch ((List.range n).map f) x).lin = ∑ u ∈ range n, x u • (f u).lin ∧
    (batch ((List.range n).map f) x).quad = ∑ u ∈ range n, x u • (f u).quad ∧
    (batch ((List.range n).map f) x).rhs = ∑ u ∈ range n, x u * (f u).rhs := by
  obtain ⟨h1, h2, h3⟩ := batch_eq_sum ((List.range n).map f) x
  have e : ∀ u ∈ range n, ((List.range n).map f).getD u ⟨0, 0, 0⟩ = f u := fun u hu => by
    simp [List.getD_eq_getElem?_getD, mem_range.1 hu]
  simp only [List.length_map, List.length_range] at h1 h2 h3
  exact ⟨h1.trans (sum_congr rfl fun u hu => by rw [e u hu]),
    h2.trans (sum_congr rfl fun u hu => by rw [e u hu]),
    h3.trans (sum_congr rfl fun u hu => by rw [e u hu])⟩

end
end Sylvanite.Impl
