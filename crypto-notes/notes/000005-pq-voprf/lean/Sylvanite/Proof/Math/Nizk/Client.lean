import Sylvanite.Spec.Math.Nizk.Client
import Sylvanite.Spec.Nizk.Client
import Sylvanite.Proof.Math.Nizk.Adapter
import Sylvanite.Proof.Math.Nizk.Inst
import Sylvanite.Proof.Math.Nizk.Cube
import Sylvanite.Proof.Math.Projection.Front
import Sylvanite.Proof.Math.Privacy.Ideal
/-!
The client proof is zero knowledge, and the simulator's challenge and projection have the form that privacy of one
attempt asks for.
-/
open ENNReal Matrix
namespace Sylvanite.Nizk
open Math.Projection Client Params

theorem Raw.law_binZ {B J c : ℕ} (sid : Fin 2) (hJ : 4 ∣ J) (hc : 8 ∣ c)
    (hB : J / 4 * (c / 8) ≤ 17 * B) :
    (U (Raw B)).map (fun x => x.binZ sid J c) = Privacy.binMat Sampler.pairDiff (Fin J) (Fin c) := by
  ext R
  have := Raw.pr_run (Sampler.reads_bin1Matrix J c) hB sid (· = R)
  simp only [Sampler.run_bin1Matrix hJ hc, Sampler.dist_bin1Matrix hJ hc] at this
  rw [← Pr_eq_apply, ← Pr_eq_apply, Privacy.Pr_map]
  exact this

namespace Client
variable {P : Params}

theorem toWit_ofWit (w : P.ClWit) : toWit (ofWit w) = w := rfl

/-- The columns of the first projection, in the order of the privacy proof. -/
def col₀ (P : Params) : Privacy.Idx P (Privacy.Row P) ≃ Fin (n₀ P * P.N) :=
  ((Equiv.prodAssoc ..).symm.trans ((((Equiv.prodSumDistrib ..).trans
    ((Equiv.refl _).sumCongr ((Equiv.prodSumDistrib ..).trans
    ((Equiv.refl _).sumCongr ((Equiv.prodSumDistrib ..).trans
    ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib ..))))))).trans (ix₀ P)).prodCongr
      (Equiv.refl _))).trans finProdFinEquiv

/-- The columns of the second projection. -/
def col₁ (P : Params) : Privacy.Idx P (Fin P.m) ≃ Fin (n₁ P * P.N) :=
  ((Equiv.prodAssoc ..).symm.trans ((ix₁ P).prodCongr (Equiv.refl _))).trans finProdFinEquiv

theorem flat_col₀ (w : P.ClWit) (K : P.FullKey) (h ct x) :
    flat (ix₀ P) (vec₀ w K h ct) (col₀ P x) = Privacy.xiQ K h ct w x := by
  rcases x with ⟨γ, x | x | x | x | x, j⟩
  · exact flat_apply (ix₀ P) _ (.inl (γ, x)) j
  · exact flat_apply (ix₀ P) _ (.inr (.inl (γ, x))) j
  · exact flat_apply (ix₀ P) _ (.inr (.inr (.inl (γ, x)))) j
  · exact flat_apply (ix₀ P) _ (.inr (.inr (.inr (.inl (γ, x))))) j
  · exact flat_apply (ix₀ P) _ (.inr (.inr (.inr (.inr (γ, x))))) j

theorem flat_col₁ (w : P.ClWit) (K : P.FullKey) (ct x) :
    flat (ix₁ P) (vec₁ w K ct) (col₁ P x) = Privacy.whQ K ct w x :=
  flat_apply (ix₁ P) _ (x.1, x.2.1) x.2.2

theorem projQ_col {ι : Type} [Fintype ι] {B J n : ℕ} (σ : ι ≃ Fin n) (x : Raw B) (sid : Fin 2)
    (s : Fin n → ZMod P.q) (s' : ι → ZMod P.q) (h : ∀ i, s (σ i) = s' i) (y : Fin J → ℤ) :
    Privacy.projQ (P := P) ((x.binZ sid J n).submatrix id σ) s' y =
      fun r : Fin J => ∑ j : Fin n, x.bin P.q n sid r j * s j + (y r : ZMod P.q) := by
  funext r
  rw [← σ.sum_comp]
  simp only [h]; rfl

end Client

namespace ClientCfg
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)
  {H : Hashes P}

theorem tab_cell (w y j) : c.tab w y (c.cell j).1 (c.cell j).2 = c.vec w y j := by
  have e : finProdFinEquiv ((c.cell j).1, (c.cell j).2) = j.castLE c.fits :=
    finProdFinEquiv.apply_symm_apply _
  simp only [tab, e]
  exact dif_pos j.2

theorem read_tab (w y) : c.read (c.tab w y) = ofWit w := by
  funext x
  rw [← Neg.ofCoeff_coeff (ofWit w x)]
  refine congrArg Neg.ofCoeff (funext fun j => (c.tab_cell ..).trans ?_)
  rw [vec, Fin.append_left, flat_apply]

/-- The message `z = (R₀ s₀ + y₀, R₁ s₁ + y₁)`. -/
theorem proj_tab (st : ClSt H × P.FullKey) (x : Raw c.B) (w y) :
    (c.tail H).front.proj st x (c.tab w y) = Fin.addCases
      (fun r => ∑ j : Fin (n₀ P * P.N),
        x.bin P.q (n₀ P * P.N) 0 r j * flat (ix₀ P) (vec₀ w st.2 st.1.h st.1.ct) j
          + (y.1 r : ZMod P.q))
      (fun r => ∑ j : Fin (n₁ P * P.N),
        x.bin P.q (n₁ P * P.N) 1 r j * flat (ix₁ P) (vec₁ w st.2 st.1.ct) j + (y.2 r : ZMod P.q)) := by
  refine (Front.ofProj_proj ..).trans ?_
  rw [s₀_eq, s₁_eq, read_tab, toWit_ofWit]
  have e₀ (r) : c.tab w y ((c.proj₀ (H := H)).mask r).1 ((c.proj₀ (H := H)).mask r).2 = y.1 r :=
    (c.tab_cell ..).trans (by rw [vec, Fin.append_right, Fin.append_left])
  have e₁ (r) : c.tab w y ((c.proj₁ (H := H)).mask r).1 ((c.proj₁ (H := H)).mask r).2 = y.2 r :=
    (c.tab_cell ..).trans (by rw [vec, Fin.append_right, Fin.append_right])
  simp only [e₀, e₁]

variable {c} [Fintype K]
open Classical

theorem card_digest : (Fintype.card Digest : ℝ≥0∞) = 2 ^ num(digestBits) := by
  have : Fintype.card Word = 2 ^ 64 := by
    rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin]
  rw [Fintype.card_fun, this, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

variable (c) in
/-- The simulation error after `T` queries. -/
noncomputable def epsZk (T : ℕ) : ℝ≥0∞ :=
  c.μ * (c.e * (2 ^ 256)⁻¹ + 2 / Fintype.card K) + (2 * c.μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞)
    + (T + 1 : ℕ) * (((P.q : ℝ≥0∞) ^ c.η)⁻¹ + (2 ^ num(digestBits))⁻¹)
    + (T + T + 1 : ℕ) * ((P.q : ℝ≥0∞) ^ c.nr)⁻¹

theorem Ok.zk (ok : c.Ok) : (ok.sim (H := H)).ZK (fun _ _ _ => True) c.cp c.epsZk := by
  have := (ok.hvzk (H := H)).sysSim_zk (D := Digest) (tab := fun _ _ => c.tab)
    (Hon := fun _ _ _ => True) (by change 2 ≤ c.μ + 3; omega) (ok.wf (H := H)).pos ok.l_le
    fun _ _ _ _ _ => trivial
  refine ⟨this.len, fun st K w y hw T L hL D hD => (this.close st K w y hw T L hL D hD).mono ?_⟩
  rw [card_digest, ZMod.card]
  exact le_rfl

end ClientCfg

/-- A suite with this client proof and mask law. -/
noncomputable def _root_.Sylvanite.Suite.setCl (S : Suite) {K : Type} [Field K]
    [Algebra (ZMod S.P.q) K] [Fintype K] (c : ClientCfg S.P K) (Dmask : PMF c.Mask) : Suite :=
  { S with cl := c.sys S.H, Dmask := Dmask }

/-- The simulator's challenge and projection have the form that privacy of one attempt asks for. -/
noncomputable def ClientCfg.Ok.projForm {S : Suite} {K : Type} [Field K]
    [Algebra (ZMod S.P.q) K] [Fintype K] {c : ClientCfg S.P K} (ok : c.Ok) (Dmask : PMF c.Mask) :
    Privacy.ProjForm (S.setCl c Dmask) (ok.sim (H := S.H)) (Fin c.J₀) (Fin c.J₁) where
  Ω := Bool × Bool
  e := Sampler.pairDiff
  bin := Sampler.isBin1_pairDiff
  R x := (Raw.binZ x 0 c.J₀ _).submatrix id (col₀ S.P)
  R' x := (Raw.binZ x 1 c.J₁ _).submatrix id (col₁ S.P)
  law := by
    refine Eq.trans ?_ (Privacy.binMat_submatrix Sampler.pairDiff (col₀ S.P))
    rw [← Raw.law_binZ 0 ok.dvd₀ (ok.dvdN.mul_left (n₀ S.P)) ok.blk₀, PMF.map_comp]; rfl
  law' := by
    refine Eq.trans ?_ (Privacy.binMat_submatrix Sampler.pairDiff (col₁ S.P))
    rw [← Raw.law_binZ 1 ok.dvd₁ (ok.dvdN.mul_left (n₁ S.P)) ok.blk₁, PMF.map_comp]; rfl
  y := id
  φ _ _ _ a b := Fin.addCases a b
  proj st K w y x := by
    refine (c.proj_tab (st, K) x w y).trans ?_
    exact congrArg₂ (fun a b => (Fin.addCases a b : Fin (c.J₀ + c.J₁) → ZMod S.P.q))
      (projQ_col (col₀ S.P) x 0 _ _ (flat_col₀ w K st.h st.ct) y.1).symm
      (projQ_col (col₁ S.P) x 1 _ _ (flat_col₁ w K st.ct) y.2).symm

end Sylvanite.Nizk
