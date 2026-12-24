import Sylvanite.Spec.Math.Protocol.Final
import Sylvanite.Proof.Math.Protocol.Omu.Main
import Sylvanite.Proof.Math.Protocol.Client.Game
import Sylvanite.Proof.Math.Protocol.Client.Exact
import Sylvanite.Proof.Math.Protocol.PoprfStep
import Sylvanite.Proof.Math.Protocol.Bytes.FactsInstance
import Sylvanite.Proof.Math.Privacy.Concrete
import Sylvanite.Proof.Math.Renyi.PkHides
import Sylvanite.Proof.Math.Renyi.Suites
import Sylvanite.Proof.Math.Nizk.ClientNum
import Sylvanite.Proof.Math.Nizk.Key
import Sylvanite.Spec.Lemmas.Eqns.Spec.Protocol
/-! The hypotheses of the security theorems, discharged for the samplers and proof systems of the
specification. -/
open ENNReal Matrix
namespace Sylvanite
open Nizk Sample

/-- Simulation error of the key proof. -/
noncomputable def epsZkPk (T : ℕ) : ℝ≥0∞ := (4 * T + 3) / 2 ^ num(digestBits)
/-- The loss from the key proof's mask: a factor on `p`, taken as at least `2 ^ -level`, and `2 ^ -216`. -/
noncomputable def maskLoss (c : ℚ) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (1 + 1 / 2 ^ 104) * (ENNReal.ofReal c * max p (2 ^ num(level))⁻¹) + 1 / 2 ^ 216

namespace Consts
variable {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {a : ℕ}

theorem clientHyp {pc : Privacy.Consts} (hc : c.Ok) (hk : k.Ok num(level) a) {zk u₁ u₂ : ℕ}
    (hz : (hc.sim (H := C.hashes)).ZK (fun _ _ _ => True) c.cp (epsZkCl zk))
    (hF : pc.Fits P) (hM : Privacy.Matches C pc) (h0 : c.J₀ = C.J0) (h1 : c.J₁ = C.J1)
    (hG : k.C.Good (P := P) = pc.Good)
    (hu₁ : 2 * (Privacy.encUnits C + Privacy.maskUnits C) + 256 * pc.err ≤ u₁)
    (hu₂ : Privacy.encUnits C + 1 ≤ u₂) :
    (C.full c k).ClientHyp (hc.sim (H := C.hashes)) pc.Good c.cp k.cv (epsZkCl zk) epsExt
      (u₁ / 2 ^ 116) (u₂ / 2 ^ 116) (wideMax P) (64 * wideMax P) where
  clCosts := ⟨_, hc.costs⟩
  pkCosts := ⟨_, KeyCfg.sys_costs hk _⟩
  zk := hz
  view ck tag h w xs e g s x := by
    refine (Privacy.viewHides_concrete hF hM hc k h0 h1 ck tag h w xs e g s x).mono ?_
    have : (pc.err : ℝ≥0∞) / 2 ^ 108 = (256 * pc.err : ℕ) / 2 ^ 116 := by
      rw [show (2 : ℝ≥0∞) ^ 116 = 256 * 2 ^ 108 by norm_num, Nat.cast_mul, Nat.cast_ofNat,
        ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    rw [this, ← mul_div_assoc, ← ENNReal.add_div]
    gcongr; exact_mod_cast hu₁
  short K' h xs s := by
    refine (Privacy.shortWhp_concrete hF hM _ K' h xs s).trans ?_
    calc (1 : ℝ≥0∞) / 2 ^ 126 + Privacy.encUnits C / 2 ^ 116
        ≤ (1 : ℝ≥0∞) / 2 ^ 116 + Privacy.encUnits C / 2 ^ 116 := by gcongr <;> norm_num
      _ ≤ (u₂ : ℝ≥0∞) / 2 ^ 116 := by
        rw [← ENNReal.add_div, add_comm]; gcongr; exact_mod_cast hu₂
  extracts := by
    have key : ∀ Good : P.PkWit → Prop, k.C.Good = Good →
        ∃ ext, (C.full c k).pk.Extracts ((C.full c k).RelPk Good) ext epsExt := by
      rintro _ rfl; exact ⟨_, KeyCfg.sys_extracts hk C.hashes⟩
    exact key _ hG
  spread := C.spread

theorem pkHides (hk : k.Ok num(level) a) (hJ : k.J = C.Jg) (hg : C.GaussFits C.ladG C.Jg)
    (hs : gaussUnits C.ladG C.Jg ≤ 4096) {ord : ℕ} {F2 cR : ℚ}
    (hl : Math.Renyi.lossOk k.J ord num(level) (C.ladG.W * (214308 / 100)) F2 cR = true)
    (hF : ((k.C.g₀.F2 + k.C.g₁.F2 + k.C.g₂.F2 : ℤ) : ℚ) ≤ F2) :
    (C.full c k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR) := by
  obtain ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, Jg, reps, pd, a1, a2, a3, a4⟩ := C
  obtain rfl : k.J = Jg := hJ
  set C : Consts P :=
    ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, k.J, reps, pd, a1, a2, a3, a4⟩
  refine Math.Renyi.pkHides (C.full c k) (KeyCfg.sim hk C.hashes) Sampler.isBin1_pairDiff
    (by rw [Fintype.card_fin]; exact hl) (width_pos hg.lad_ok) (Math.Renyi.width_sq_ge hg.lad_ok)
    (fun y => y) (DpkMask_approx (proofs C.hashes c k) hg hs _ fun _ _ => rfl)
    _ (KeyCfg.sim_chal hk C.hashes) KeyCfg.coefZ (fun w hw => ?_) _
    fun pk A w _ m _ ρ => KeyCfg.sim_proj hk C.hashes pk A w m ρ
  have h1 := (Rat.cast_le (K := ℝ)).2 hF
  have h2 := (Int.cast_le (R := ℝ)).2 (KeyCfg.sum_coefZ_le (c := k) hw)
  simp only [Privacy.sqNorm]
  push_cast at h1 h2 ⊢
  exact h2.trans h1

theorem omuHyp (hc : c.Ok) (hn : c.Norms num(level)) (hk : k.Ok num(level) a) (hN : P.NoWrap)
    (hf : ∀ r, r.Prime → r ∣ P.l → 2 ^ P.f < r)
    (he : (c.sys C.hashes).Extracts (fun st K w => w.Short K st.h st.ct) c.extFirst epsExt)
    {cR : ℚ} (hp : (C.full c k).PkHides (KeyCfg.sim hk C.hashes) (C.simZ hk) (maskLoss cR))
    (hx : (C.full c k).ExpandsUniformly (C.fullResample c k)) (A : (C.full c k).OmuAdv) (DL) :
    Suite.OmuHyp (C.setup hc hn hk A DL) c.cp c.cv k.cp k.cv epsExt epsZkPk (maskLoss cR)
      (1 + (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords)) (wideMax P) (64 * wideMax P) where
  noWrap := hN
  fold := Toy.coprime_of_factors hf
  clCosts := hc.costs
  pkCosts := KeyCfg.sys_costs hk _
  extracts := he
  zk := KeyCfg.sim_zk hk _
  mono := Math.Renyi.loss_mono _ _ _ _
  hides := hp
  expands := hx
  key x := ((C.key_dom (proofs C.hashes c k)).apply x).trans_eq (add_zero _)
  spread := C.spread

end Consts

end Sylvanite
