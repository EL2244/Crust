import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Spec.Nizk.Sys
import Sylvanite.Spec.Ntt
import Sylvanite.Spec.Math.Nizk.Defs
/-!
The client proof (SPEC section 7).
-/
open Matrix
namespace Sylvanite.Nizk

/-- The coefficients of a family of ring elements in one vector, element by element in the
order `ix`. -/
noncomputable def flat {A ι : Type} [CommRing A] {N n : ℕ} [NeZero N] (ix : ι ≃ Fin n) :
    (ι → Neg A N) →ₗ[A] (Fin (n * N) → A) where
  toFun v j := Neg.coeff (v (ix.symm (finProdFinEquiv.symm j).1)) (finProdFinEquiv.symm j).2
  map_add' a b := by funext j; simp
  map_smul' c a := by funext j; simp

namespace Client
variable (P : Params)

def colIx : P.Col ≃ Fin ((P.e + 1) * P.m) := finProdFinEquiv

/-- Ciphertext by ciphertext. -/
def byCt {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) : Fin P.G × ι ≃ Fin (P.G * n) :=
  ((Equiv.refl _).prodCongr ix).trans finProdFinEquiv

/-- One block after the other. -/
def cat {ι κ : Type} {a b : ℕ} (x : ι ≃ Fin a) (y : κ ≃ Fin b) : ι ⊕ κ ≃ Fin (a + b) :=
  (x.sumCongr y).trans finSumFinEquiv

/-- The committed ring elements: `r`, then `β`. -/
abbrev IW := (Fin P.G × Fin P.n) ⊕ (Fin P.G × P.Col)
abbrev nW : ℕ := P.G * P.n + P.G * ((P.e + 1) * P.m)
def ixW : IW P ≃ Fin (nW P) := cat (byCt P (Equiv.refl _)) (byCt P (colIx P))

/-- The ring elements of `s₀`: `r`, `e`, `β`, `L β`, `e'`. -/
abbrev I₀ := (Fin P.G × Fin P.n) ⊕ (Fin P.G × Fin P.n) ⊕ (Fin P.G × P.Col) ⊕ (Fin P.G × P.Col) ⊕
  (Fin P.G × Fin P.e × Fin P.m)
abbrev n₀ : ℕ := P.G * P.n + (P.G * P.n + (P.G * ((P.e + 1) * P.m) +
  (P.G * ((P.e + 1) * P.m) + P.G * (P.e * P.m))))
def ix₀ : I₀ P ≃ Fin (n₀ P) :=
  cat (byCt P (Equiv.refl _)) (cat (byCt P (Equiv.refl _)) (cat (byCt P (colIx P))
    (cat (byCt P (colIx P)) (byCt P finProdFinEquiv))))

/-- The ring elements of `s₁`: `ŵ`. -/
abbrev I₁ := Fin P.G × Fin P.m
abbrev n₁ : ℕ := P.G * P.m
def ix₁ : I₁ P ≃ Fin (n₁ P) := byCt P (Equiv.refl _)

variable {P}

def toWit (v : IW P → P.Rq) : P.ClWit := ⟨fun γ a => v (.inl (γ, a)), fun γ c => v (.inr (γ, c))⟩
def ofWit (w : P.ClWit) : IW P → P.Rq := Sum.elim (fun x => w.r x.1 x.2) fun x => w.β x.1 x.2

theorem toWit_add_r (a b : IW P → P.Rq) (γ) : (toWit (a + b)).r γ = (toWit a).r γ + (toWit b).r γ :=
  rfl
theorem toWit_add_β (a b : IW P → P.Rq) (γ) : (toWit (a + b)).β γ = (toWit a).β γ + (toWit b).β γ :=
  rfl
theorem toWit_smul_r (c : P.Rq) (a : IW P → P.Rq) (γ) : (toWit (c • a)).r γ = c • (toWit a).r γ :=
  rfl
theorem toWit_smul_β (c : P.Rq) (a : IW P → P.Rq) (γ) : (toWit (c • a)).β γ = c • (toWit a).β γ :=
  rfl

/-- The linear part of `s₀`. -/
noncomputable def lin₀ (K : P.FullKey) (h : Fin P.e → P.F) :
    (IW P → P.Rq) →ₗ[P.Rq] (I₀ P → P.Rq) where
  toFun v
    | .inl x => v (.inl x)
    | .inr (.inl x) => (-(K.Aᵀ *ᵥ (toWit v).r x.1) - K.U *ᵥ (toWit v).β x.1) x.2
    | .inr (.inr (.inl x)) => v (.inr x)
    | .inr (.inr (.inr (.inl x))) => (P.L : P.Rq) * v (.inr x)
    | .inr (.inr (.inr (.inr x))) => (toWit v).e' h x.1 x.2
  map_add' a b := by
    funext x
    rcases x with x | x | x | x | x
    · rfl
    · simp only [toWit_add_r, toWit_add_β, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    · rfl
    · exact mul_add ..
    · simp only [Params.ClWit.e', toWit_add_β, Pi.add_apply]; ring
  map_smul' c a := by
    funext x
    rcases x with x | x | x | x | x
    · rfl
    · simp only [toWit_smul_r, toWit_smul_β, mulVec_smul, Pi.smul_apply, Pi.sub_apply,
        Pi.neg_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · rfl
    · exact mul_left_comm ..
    · simp only [Params.ClWit.e', toWit_smul_β, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring

/-- The constant part of `s₀`: `u` in the block of `e`. -/
noncomputable def off₀ (c : P.Ct) : I₀ P → P.Rq
  | .inr (.inl x) => c.u x.1 x.2
  | _ => 0

/-- The linear part of `s₁`. -/
noncomputable def lin₁ (K : P.FullKey) : (IW P → P.Rq) →ₗ[P.Rq] (I₁ P → P.Rq) where
  toFun v x := P.tq * (-(K.Bᵀ *ᵥ (toWit v).r x.1) - K.V *ᵥ (toWit v).β x.1) x.2
  map_add' a b := by
    funext x
    simp only [toWit_add_r, toWit_add_β, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  map_smul' c a := by
    funext x
    simp only [toWit_smul_r, toWit_smul_β, mulVec_smul, Pi.smul_apply, Pi.sub_apply,
      Pi.neg_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The constant part of `s₁`: `t v`. -/
noncomputable def off₁ (c : P.Ct) (x : I₁ P) : P.Rq := P.tq * c.v x.1 x.2

end Client

/-- Parameters of the client proof. `K` is the extension field of degree `e`. -/
structure ClientCfg (P : Params) (K : Type) [Field K] [Algebra (ZMod P.q) K] where
  (logN μ k nr l η g e : ℕ)
  (J₀ J₁ T₀ T₁ zb₀ zb₁ : ℕ)
  /-- Bit length of `q`, and the number of blocks kept of each stream. -/
  (bits B : ℕ)
  basis : Module.Basis (Fin e) (ZMod P.q) K
  /-- In the suites, a root of `X^(2^logN) + 1`. -/
  ψ : ZMod P.q
  fits : Client.nW P * P.N + (J₀ + J₁) ≤ nr * k

namespace ClientCfg
open Client
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)

abbrev Tab := Fin c.nr → Fin c.k → ZMod P.q
abbrev Mask := (Fin c.J₀ → ℤ) × (Fin c.J₁ → ℤ)

/-- Entry `j` of the committed vector sits in row `j / k`, column `j % k`. -/
def cell (j : Fin (nW P * P.N + (c.J₀ + c.J₁))) : Fin c.nr × Fin c.k :=
  finProdFinEquiv.symm (j.castLE c.fits)

/-- The committed vector `(r, β, y₀, y₁)`. -/
noncomputable def vec (w : P.ClWit) (y : c.Mask) :
    Fin (nW P * P.N + (c.J₀ + c.J₁)) → ZMod P.q :=
  Fin.append (flat (ixW P) (ofWit w)) (Fin.append (fun i => y.1 i) fun i => y.2 i)

/-- The committed table, padded with zeros. -/
noncomputable def tab (w : P.ClWit) (y : c.Mask) : c.Tab := fun i j =>
  if h : (finProdFinEquiv (i, j)).val < nW P * P.N + (c.J₀ + c.J₁) then c.vec w y ⟨_, h⟩ else 0

/-- The ring elements held by a table. -/
noncomputable def read : c.Tab →ₗ[ZMod P.q] (IW P → P.Rq) where
  toFun W x := Neg.ofCoeff fun j =>
    let p := c.cell (Fin.castAdd _ (finProdFinEquiv (ixW P x, j)))
    W p.1 p.2
  map_add' a b := by funext x; simp only [Pi.add_apply, ← map_add]; rfl
  map_smul' r a := by funext x; simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]; rfl

variable {H : Hashes P}

noncomputable def proj₀ : Proj P.q (ClSt H × P.FullKey) c.nr c.k c.J₀ (n₀ P * P.N) where
  lin st := flat (ix₀ P) ∘ₗ (lin₀ st.2 st.1.h).restrictScalars _ ∘ₗ c.read
  off st := flat (ix₀ P) (off₀ st.1.ct)
  mask i := c.cell (Fin.natAdd _ (Fin.castAdd _ i))
  T2 := c.T₀
  zb := c.zb₀

noncomputable def proj₁ : Proj P.q (ClSt H × P.FullKey) c.nr c.k c.J₁ (n₁ P * P.N) where
  lin st := flat (ix₁ P) ∘ₗ (lin₁ st.2).restrictScalars _ ∘ₗ c.read
  off st := flat (ix₁ P) (off₁ st.1.ct)
  mask i := c.cell (Fin.natAdd _ (Fin.natAdd _ i))
  T2 := c.T₁
  zb := c.zb₁

variable (H)

noncomputable def tail :
    TailA (ZMod P.q) K (ClSt H × P.FullKey) (Raw c.B) c.nr c.k c.l c.η c.e (c.J₀ + c.J₁) :=
  TailA.ofStreams c.B c.bits c.logN c.μ c.l c.η c.g c.basis (nttPoint c.logN c.ψ)
    (Front.ofProj c.proj₀ c.proj₁)

open Classical in
/-- The client's proof system. -/
noncomputable def sys [Fintype K] : ProofSys (ClSt H) P.FullKey P.ClWit :=
  (c.tail H).iop.toSys Digest fun _ _ => c.tab

/-- Number of field elements that the prover draws. -/
abbrev nCoins : ℕ :=
  c.nr * (c.l + 1) + (c.e * (c.k + c.l + 1) + (c.e * (c.k + c.l + 1) + c.η * (c.k + c.l + 1)))

/-- The prover's coins in stream order: blinding values row by row, the planes of `U₁`, the planes
of `U₀`, the masks. -/
noncomputable def coinsOf (v : Fin c.nCoins → ZMod P.q) :
    TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η where
  ρ i j := v (Fin.castAdd _ (finProdFinEquiv (i, j)))
  u₁ j := c.basis.equivFun.symm fun t =>
    v (Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (t, j))))
  u₀ j := c.basis.equivFun.symm fun t =>
    v (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ (finProdFinEquiv (t, j)))))
  M i j := v (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ (finProdFinEquiv (i, j)))))

noncomputable def coins : Sampler (Option (TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η)) :=
  (Sampler.vec P.q c.bits c.nCoins).bind fun o => .pure (o.map c.coinsOf)

def maskOf (y₀ y₁ : List ℤ) : c.Mask := (fun i => y₀.getD i 0, fun i => y₁.getD i 0)

open Classical in
/-- The prover with its coins given. -/
noncomputable def proveWith [Fintype K] (st : ClSt H) (key : P.FullKey) (w : P.ClWit) (y : c.Mask)
    (r : TailA.Coins (ZMod P.q) K c.nr c.k c.l c.η) :
    Comp (c.sys H).Q (c.sys H).R (Option (c.sys H).Proof) :=
  ((c.tail H).iop.comap (·, key)).prove romOracle st (c.tab w y) r

end ClientCfg
end Sylvanite.Nizk
