import Sylvanite.Spec.Nizk.Client
import Sylvanite.Spec.Math.Nizk.Adapter
import Sylvanite.Spec.Lemmas.Math.Nizk.Inst
import Sylvanite.Spec.Math.Nizk.TailASound
import Sylvanite.Spec.Math.Nizk.TailAZk
import Sylvanite.Spec.Lemmas.Math.Projection.Front
import Sylvanite.Spec.Math.Privacy.Ideal
/-!
Client NIZK witness vectors `vec₀`, `vec₁` as a linear map plus ciphertext offset, their coefficient flattening and
squared norm, and `ClWit.Short` as bounds on those norms.
-/
open ENNReal Matrix
namespace Sylvanite.Nizk
open Math.Projection Client Params

theorem flat_apply {A ι : Type} [CommRing A] {N n : ℕ} [NeZero N] (ix : ι ≃ Fin n)
    (v : ι → Neg A N) (x : ι) (j : Fin N) :
    flat ix v (finProdFinEquiv (ix x, j)) = Neg.coeff (v x) j := by
  simp only [flat, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]

theorem normSq_flat {q N n : ℕ} {ι : Type} [Fintype ι] [NeZero N] (ix : ι ≃ Fin n)
    (v : ι → Neg (ZMod q) N) : normSq (flat ix v) = ∑ x, Neg.nsq (Neg.lift (v x)) := by
  rw [normSq, ← ((ix.prodCongr (Equiv.refl (Fin N))).trans finProdFinEquiv).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Neg.coeff_lift, ← flat_apply ix]; rfl

namespace Client
variable {P : Params}

/-- `ξ = (r, e, β, L β, e')`. -/
noncomputable def vec₀ (w : P.ClWit) (K : P.FullKey) (h : Fin P.e → P.F) (ct : P.Ct) :
    I₀ P → P.Rq
  | .inl x => w.r x.1 x.2
  | .inr (.inl x) => w.e K ct x.1 x.2
  | .inr (.inr (.inl x)) => w.β x.1 x.2
  | .inr (.inr (.inr (.inl x))) => (P.L : P.Rq) * w.β x.1 x.2
  | .inr (.inr (.inr (.inr x))) => w.e' h x.1 x.2

/-- `ŵ`. -/
noncomputable def vec₁ (w : P.ClWit) (K : P.FullKey) (ct : P.Ct) (x : I₁ P) : P.Rq :=
  w.wh K ct x.1 x.2

theorem lin₀_add (K : P.FullKey) (h ct) (v : IW P → P.Rq) :
    lin₀ K h v + off₀ ct = vec₀ (toWit v) K h ct := by
  funext x
  rcases x with x | x | x | x | x
  · exact add_zero _
  · change (-_ - _ : P.Rq) + ct.u x.1 x.2 = ct.u x.1 x.2 - _ - _
    ring
  · exact add_zero _
  · exact add_zero _
  · exact add_zero _

theorem lin₁_add (K : P.FullKey) (ct) (v : IW P → P.Rq) :
    lin₁ K v + off₁ ct = vec₁ (toWit v) K ct := by
  funext x
  change P.tq * (-_ - _ : P.Rq) + P.tq * ct.v x.1 x.2 = P.tq * (ct.v x.1 x.2 - _ - _)
  ring

theorem nsqq_eq {ι : Type} [Fintype ι] (v : Fin P.G → ι → P.Rq) :
    nsqq v = ∑ x : Fin P.G × ι, Neg.nsq (Neg.lift (v x.1 x.2)) :=
  (Fintype.sum_prod_type (fun x : Fin P.G × ι => Neg.nsq (Neg.lift (v x.1 x.2)))).symm

theorem short_iff (w : P.ClWit) (K : P.FullKey) (h ct) : w.Short K h ct ↔
    normSq (flat (ix₀ P) (vec₀ w K h ct)) ≤ (P.B : ℤ) ^ 2 ∧
      normSq (flat (ix₁ P) (vec₁ w K ct)) ≤ (P.W : ℤ) ^ 2 := by
  simp only [normSq_flat, Fintype.sum_sum_type, ClWit.Short, nsqq_eq, vec₀, vec₁, add_assoc]

end Client

namespace ClientCfg
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)
  {H : Hashes P}

theorem s₀_eq (st : ClSt H × P.FullKey) (W : c.Tab) :
    c.proj₀.s st W = flat (ix₀ P) (vec₀ (toWit (c.read W)) st.2 st.1.h st.1.ct) := by
  rw [← lin₀_add, map_add]; rfl

theorem s₁_eq (st : ClSt H × P.FullKey) (W : c.Tab) :
    c.proj₁.s st W = flat (ix₁ P) (vec₁ (toWit (c.read W)) st.2 st.1.ct) := by
  rw [← lin₁_add, map_add]; rfl

end ClientCfg

end Sylvanite.Nizk
