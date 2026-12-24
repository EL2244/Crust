import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Spec.Nizk.Sys
import Sylvanite.Spec.Math.Nizk.Defs
import Sylvanite.Spec.Lemmas.Math.PkCert.KeyMore
/-!
The key proof of SPEC section 8: the committed table, the guard projection and the constraints.
-/
open Finset LinearMap
namespace Sylvanite.Nizk
open Math.PkCert Sylvanite.Neg

section Flat
variable {F : Type} [Field F]

/-- A table read row by row; zero beyond its end. -/
def unroll (nr k : ℕ) : (Fin nr → Fin k → F) →ₗ[F] ℕ → F where
  toFun W p := if h : p / k < nr ∧ 0 < k then W ⟨p / k, h.1⟩ ⟨p % k, Nat.mod_lt _ h.2⟩ else 0
  map_add' a b := by funext p; simp only [Pi.add_apply]; split <;> simp
  map_smul' r a := by funext p; simp only [Pi.smul_apply]; split <;> simp

/-- The first `nr k` values of a vector as a table. -/
def tableOf (nr k : ℕ) (f : ℕ → F) : Fin nr → Fin k → F := fun i c => f (i * k + c)

/-- `n` values of `f`, then `g`. -/
def glue (n : ℕ) (f g : ℕ → F) (p : ℕ) : F := if p < n then f p else g (p - n)

/-- Entry `p` of a vector. -/
abbrev ent (p : ℕ) : (ℕ → F) →ₗ[F] F := proj p

/-- A constraint `lin W + quad W₂ = rhs`, where `W₂[p]` is the product of `W[p]` with the entry
in the same column of the paired row. -/
structure Con (F : Type) [Field F] where
  lin : (ℕ → F) →ₗ[F] F
  quad : (ℕ → F) →ₗ[F] F
  rhs : F

/-- `∑ 2^u W[o + u]` over `n` bits. -/
def bitsAt (o n : ℕ) : (ℕ → F) →ₗ[F] F := ∑ u ∈ range n, (2 : F) ^ u • ent (o + u)

/-- Bit `u` of `v`. -/
def bitOf (v : ℤ) (u : ℕ) : F := if v.toNat.testBit u then 1 else 0

end Flat

/-- Constants that fix the table and the constraints. -/
structure KeyLayout (P : Params) where
  C : KeyCert
  ψ : ZMod P.q
  hψ : IsPrimitiveRoot ψ (2 * P.N)
  /-- Row width. -/
  k : ℕ
  k_pos : 0 < k
  /-- Rows, squared norm bound and entry width of the guard projection. -/
  (J T2 zb : ℕ)

namespace KeyLayout
variable {P : Params}

/-- The secret ring elements: `P_r`, `P_u`, `P_v`, `k~`. -/
abbrev Elem (P : Params) :=
  ((Fin P.n × P.Col) ⊕ (Fin P.n × P.Col)) ⊕ ((Fin P.m × P.Col) ⊕ P.Blk)

/-- Their number. -/
abbrev ne (P : Params) : ℕ :=
  (P.n * ((P.e + 1) * P.m) + P.n * ((P.e + 1) * P.m)) + (P.m * ((P.e + 1) * P.m) + (P.e + 1))

/-- Row-major numbering of a matrix with `τ m` columns. -/
def matIx (P : Params) (r : ℕ) : Fin r × P.Col ≃ Fin (r * ((P.e + 1) * P.m)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- The order of the elements in the table. -/
def eIx (P : Params) : Elem P ≃ Fin (ne P) :=
  ((((matIx P _).sumCongr (matIx P _)).trans finSumFinEquiv).sumCongr
    (((matIx P _).sumCongr (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- The elements of a witness. -/
def elt (w : WitQ P) : Elem P → P.Rq := Sum.elim (grp₀ w.Pr w.Pu) (Sum.elim (grp₁ w.Pv) w.kt)

/-- The columns `j` of `U` and `V` in order. -/
def cols (P : Params) : List P.Col :=
  (List.finRange _).flatMap fun b => (List.finRange _).map fun i => (b, i)

/-- The offset of NTT value `c` inside an element: `0, …, N/2 - 1`, then `N - 1, …, N/2`. It is
its own inverse. -/
def perm (N c : ℕ) : ℕ := if c < N / 2 then c else N / 2 + (N - 1 - c)

/-- The position of `E^[c]` for element number `e`. -/
def posE (P : Params) (e c : ℕ) : ℕ := e * P.N + perm P.N c

/-- Number of `g_j` values of a group. -/
def gl (P : Params) (G : Math.PkCert.Grp) : ℕ := if G.spectral then P.N / 2 else 0
/-- Number of bits of a group. -/
def bl (P : Params) (G : Math.PkCert.Grp) : ℕ := G.fb + gl P G * G.nb

variable (L : KeyLayout P)

/-! Offsets of the parts of the table. -/
def go₀ (_ : KeyLayout P) : ℕ := ne P * P.N
def go₁ : ℕ := L.go₀ + gl P L.C.g₀
def go₂ : ℕ := L.go₁ + gl P L.C.g₁
def yo : ℕ := L.go₂ + gl P L.C.g₂
def bo₀ : ℕ := (L.yo + L.J + L.k - 1) / L.k * L.k
def bo₁ : ℕ := L.bo₀ + bl P L.C.g₀
def bo₂ : ℕ := L.bo₁ + bl P L.C.g₁
/-- Number of rows. -/
def nr : ℕ := (L.bo₂ + bl P L.C.g₂ + L.k - 1) / L.k

abbrev Tab := Fin L.nr → Fin L.k → ZMod P.q

/-- `a^[c]`. -/
noncomputable abbrev hat (c : ℕ) : P.Rq →+* ZMod P.q := Math.PkCert.hat L.hψ L.C.logN c
abbrev pt (c : ℕ) : ZMod P.q := nttPoint L.C.logN L.ψ c

/-- `E^[c]` as an entry of the table. -/
abbrev val (a : Elem P) (c : ℕ) : (ℕ → ZMod P.q) →ₗ[ZMod P.q] ZMod P.q := ent (posE P (eIx P a) c)

/-- Coefficient `j` of the inverse transform of element number `e`. -/
def coef (e j : ℕ) : (ℕ → ZMod P.q) →ₗ[ZMod P.q] ZMod P.q :=
  ∑ c ∈ range P.N, ((P.N : ZMod P.q)⁻¹ * (L.pt c)⁻¹ ^ j) • ent (posE P e c)

/-! ### The honest table -/

/-- The bits of a group's certificate values. -/
noncomputable def grpBits {ι : Type} [Fintype ι] (G : Math.PkCert.Grp) (E : ι → P.Rz) :
    ℕ → ZMod P.q :=
  glue G.fb (bitOf (G.F2 - cf (gram E) 0)) fun p =>
    bitOf (G.bd (p / G.nb) - tabSum P.N (P.N / 2) L.C.κ L.C.T (cf (gram E)) (p / G.nb)) (p % G.nb)

/-- The committed vector of SPEC 8.1. -/
noncomputable def vec (w : P.PkWit) (y : Fin L.J → ℤ) (p : ℕ) : ZMod P.q :=
  let E₀ := grp₀ w.Pr w.Pu
  let E₁ := grp₁ w.Pv
  let E₂ := fun b => P.incl (w.kt b)
  if h : p / P.N < ne P then
    L.hat (perm P.N (p % P.N)) (elt (WitQ.ofWit w) ((eIx P).symm ⟨_, h⟩))
  else if p < L.bo₀ then
    glue (gl P L.C.g₀) (fun j => (cf (gram E₀) j : ℤ)) (glue (gl P L.C.g₁)
      (fun j => (cf (gram E₁) j : ℤ)) (glue (gl P L.C.g₂) (fun j => (cf (gram E₂) j : ℤ))
      fun i => if h : i < L.J then (y ⟨i, h⟩ : ℤ) else 0)) (p - L.go₀)
  else
    glue (bl P L.C.g₀) (L.grpBits L.C.g₀ E₀) (glue (bl P L.C.g₁) (L.grpBits L.C.g₁ E₁)
      (glue (bl P L.C.g₂) (L.grpBits L.C.g₂ E₂) 0)) (p - L.bo₀)

noncomputable def table (w : P.PkWit) (y : Fin L.J → ℤ) : L.Tab := tableOf _ _ (L.vec w y)

/-! ### Constraints -/

/-- Constraints 5 for the group with elements `idx`, values `g_j` at `go` and bits at `bo`. -/
def grpCons {ι : Type} [Fintype ι] (G : Math.PkCert.Grp) (idx : ι → Elem P) (go bo : ℕ) :
    List (Con (ZMod P.q)) :=
  let h := P.N / 2
  let S := fun c => ∑ a, val (idx a) c
  if G.spectral then
    ((List.range h).map fun c =>
      ⟨-(ent go + ∑ j ∈ Ico 1 h, (L.pt c ^ j + (L.pt c)⁻¹ ^ j) • ent (go + j)), S c, 0⟩) ++
    [⟨ent go + bitsAt bo G.fb, 0, G.F2⟩] ++
    (List.range h).map fun i =>
      ⟨(2 : ZMod P.q) ^ L.C.κ • ent go
        + ∑ j ∈ Ico 1 h, (L.C.T (j * (2 * i + 1) % (2 * P.N)) : ZMod P.q) • ent (go + j)
        + bitsAt (bo + G.fb + i * G.nb) G.nb, 0, G.bd i⟩
  else [⟨bitsAt bo G.fb, (h : ZMod P.q)⁻¹ • ∑ c ∈ range h, S c, G.F2⟩]

/-- Constraints 2: the keys lie in `R_d`. -/
def consSub : List (Con (ZMod P.q)) :=
  (List.finRange (P.e + 1)).flatMap fun b =>
    ((List.range P.N).filter fun j => ¬ P.s ∣ j).map fun j =>
      ⟨L.coef (eIx P (.inr (.inr b))) j, 0, 0⟩

/-- Constraints 3. -/
noncomputable def consU (K : P.FullKey) : List (Con (ZMod P.q)) :=
  (List.finRange P.n).flatMap fun i => (cols P).flatMap fun j => (List.range P.N).map fun c =>
    ⟨∑ a, L.hat c (K.A a i) • val (.inl (.inl (a, j))) c + val (.inl (.inr (i, j))) c, 0,
      L.hat c (K.U i j)⟩

/-- Constraints 4. -/
noncomputable def consV (K : P.FullKey) : List (Con (ZMod P.q)) :=
  (List.finRange P.m).flatMap fun i => (cols P).flatMap fun j => (List.range P.N).map fun c =>
    ⟨∑ a, L.hat c (K.B a i) • val (.inl (.inl (a, j))) c + val (.inr (.inl (i, j))) c
      + (if j.2 = i then L.hat c P.tinv • val (.inr (.inr j.1)) c else 0), 0, L.hat c (K.V i j)⟩

/-- Constraints 6. -/
def consBit : List (Con (ZMod P.q)) :=
  (List.range' L.bo₀ (L.nr * L.k - L.bo₀)).map fun p => ⟨-ent p, ent p, 0⟩

/-- Constraints 2-6 of SPEC 8.2, in order. Constraints 1 are the projection round. -/
noncomputable def cons (K : P.FullKey) : List (Con (ZMod P.q)) :=
  L.consSub ++ L.consU K ++ L.consV K ++ L.grpCons L.C.g₀ .inl L.go₀ L.bo₀ ++
    L.grpCons L.C.g₁ (.inr ∘ .inl) L.go₁ L.bo₁ ++ L.grpCons L.C.g₂ (.inr ∘ .inr) L.go₂ L.bo₂ ++
    L.consBit

/-- Their number, which does not depend on the key. -/
noncomputable def nc : ℕ := (L.cons ⟨⟨0, 0, 0⟩, 0⟩).length

/-- The row paired with row `i`: `i + N/(2k)` in the first half of an element, `i` for bits. -/
def pairs (i : Fin L.nr) : List (Fin L.nr × Fin L.nr) :=
  if i * L.k < L.go₀ then
    if h : i * L.k % P.N < P.N / 2 ∧ i + P.N / 2 / L.k < L.nr then [(i, ⟨_, h.2⟩)] else []
  else if L.bo₀ ≤ i * L.k then [(i, i)] else []

variable {St : Type} (key : St → P.FullKey)

noncomputable def quad : Quad (ZMod P.q) St (Fin L.nc) (Fin L.nr) L.nr L.k where
  lin st n i c := ((L.cons (key st)).getD n ⟨0, 0, 0⟩).lin
    (unroll _ _ (Pi.single i (Pi.single c 1) : L.Tab))
  pairs := L.pairs
  quad st n i c := ((L.cons (key st)).getD n ⟨0, 0, 0⟩).quad
    (unroll _ _ (Pi.single i (Pi.single c 1) : L.Tab))
  tgt st n := ((L.cons (key st)).getD n ⟨0, 0, 0⟩).rhs

theorem bo₀_le : L.bo₀ ≤ L.nr * L.k := by
  have := L.k_pos
  unfold nr bo₂ bo₁
  have h := Nat.div_add_mod (L.bo₀ + bl P L.C.g₀ + bl P L.C.g₁ + bl P L.C.g₂ + L.k - 1) L.k
  have := Nat.mod_lt (L.bo₀ + bl P L.C.g₀ + bl P L.C.g₁ + bl P L.C.g₂ + L.k - 1) L.k_pos
  rw [mul_comm] at h; omega

theorem le_bo₀ : L.yo + L.J ≤ L.bo₀ := by
  have := L.k_pos
  unfold bo₀
  have h := Nat.div_add_mod (L.yo + L.J + L.k - 1) L.k
  have := Nat.mod_lt (L.yo + L.J + L.k - 1) L.k_pos
  rw [mul_comm] at h; omega

/-- The guard projection of all coefficient vectors. -/
def guard : Proj P.q St L.nr L.k L.J (ne P * P.N) where
  lin _ := (LinearMap.pi fun j : Fin (ne P * P.N) => L.coef (j / P.N) (j % P.N)).comp (unroll _ _)
  off _ := 0
  mask i := (⟨(L.yo + i) / L.k, Nat.div_lt_of_lt_mul (by
      have := L.bo₀_le; have := L.le_bo₀; have := i.2; rw [mul_comm]; omega)⟩,
    ⟨(L.yo + i) % L.k, Nat.mod_lt _ L.k_pos⟩)
  T2 := L.T2
  zb := L.zb

/-- The empty second projection. -/
def noProj : Proj P.q St L.nr L.k 0 0 := ⟨fun _ => 0, fun _ => 0, Fin.elim0, 0, 0⟩

/-- The ring elements that a table holds. -/
noncomputable def eltOf (W : L.Tab) (a : Elem P) : P.Rq :=
  ofCoeff fun j => L.coef (eIx P a) j (unroll _ _ W)

noncomputable def witQ (W : L.Tab) : WitQ P :=
  ⟨fun i j => L.eltOf W (.inl (.inl (i, j))), fun i j => L.eltOf W (.inl (.inr (i, j))),
    fun i j => L.eltOf W (.inr (.inl (i, j))), fun b => L.eltOf W (.inr (.inr b))⟩

/-- The key witness read from a table. -/
noncomputable def wit (W : L.Tab) : P.PkWit := (L.witQ W).lift

end KeyLayout

/-- Parameters of the key proof. -/
structure KeyCfg (P : Params) extends KeyLayout P where
  (logD logk l η ρ nb dq g : ℕ)
  /-- Bit length of `q`, and the number of blocks kept of each stream. -/
  (bits B : ℕ)
  /-- In the suites, roots of `X^(2^logD) + 1` and `X^k + 1`. -/
  (ψD ψk : ZMod P.q)

namespace KeyCfg
variable {P : Params} (c : KeyCfg P) (H : Hashes P)

/-- The matrices of a public key with its expanded `A`. -/
def key (st : PubKey H × P.MatA) : P.FullKey := ⟨st.1.mat, st.2⟩

noncomputable def tail : TailB (ZMod P.q) (PubKey H × P.MatA) (Raw c.B) (Fin c.nc) (Fin c.nr)
    c.nr c.k c.l c.η (c.J + 0) c.ρ c.nb c.dq :=
  TailB.ofStreams c.B c.bits c.logD c.l c.η c.ρ c.nb c.dq c.g (nttPoint c.logD c.ψD)
    (fun i : Fin c.k => nttPoint c.logk c.ψk i) (Front.ofProj c.guard c.noProj) (c.quad (key H))

open Classical in
/-- The key's proof system; the mask is the integer vector `y₀`. -/
noncomputable def sys : ProofSys (PubKey H) P.MatA P.PkWit :=
  (c.tail H).iop.toSys Digest fun _ _ => c.table

end KeyCfg
end Sylvanite.Nizk
