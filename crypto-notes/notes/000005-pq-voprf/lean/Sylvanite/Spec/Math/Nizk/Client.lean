import Sylvanite.Spec.Lemmas.Math.Nizk.Client
/-!
The client proof is complete, extractable and zero knowledge given the projections.
-/
open ENNReal Matrix
namespace Sylvanite.Nizk
open Math.Projection Client Params

instance {F K : Type} [Zero K] {d η nz : ℕ} : Inhabited (TailA.Msg F K d η nz) := ⟨.s 0⟩

namespace ClientCfg
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] (c : ClientCfg P K)
  {H : Hashes P}

/-- Numeric conditions on the parameters. -/
structure Ok : Prop where
  q_ne : P.q ≠ 2
  q_le : P.q ≤ 2 ^ c.bits
  q_ge : 2 ^ c.bits ≤ 2 * P.q
  bits_le : c.bits ≤ 64
  g_le : c.g ≤ 64
  logN_le : c.logN ≤ 64
  root : c.ψ ^ 2 ^ c.logN = -1
  mu_pos : 1 ≤ c.μ
  cube : c.nr + 2 * c.μ ≤ 2 ^ c.μ
  cols : 2 * c.μ ≤ c.k
  l_pos : 0 < c.l
  l_le : c.l ≤ 2 ^ c.logN
  dvd₀ : 4 ∣ c.J₀
  dvd₁ : 4 ∣ c.J₁
  dvdN : 8 ∣ P.N
  blkΓ : c.η * (c.nr + c.e + c.e) * 256 ≤ 17 * c.B
  blkγ : c.e * (c.J₀ + c.J₁) * 256 ≤ 17 * c.B
  blkr : c.e * 256 ≤ 17 * c.B
  blkp : c.l * 256 + 1 ≤ 17 * c.B
  blk₀ : c.J₀ / 4 * (n₀ P * P.N / 8) ≤ 17 * c.B
  blk₁ : c.J₁ / 4 * (n₁ P * P.N / 8) ≤ 17 * c.B

/-- The projection lemma applies with bounds that imply `‖ξ‖ ≤ B` and `‖ŵ‖ ≤ W`. -/
structure Norms (lam : ℕ) : Prop where
  xi : ∃ B2, Sound c.J₀ lam P.q B2 c.T₀ ∧ B2 ≤ P.B ^ 2 + 1
  wh : ∃ B2, Sound c.J₁ lam P.q B2 c.T₁ ∧ B2 ≤ P.W ^ 2 + 1

variable {c} [Fintype K]
open Classical

theorem Ok.wf (ok : c.Ok) : (c.tail H).Wf c.g :=
  TailA.ofStreams_wf c.basis _ ok.q_ne ok.q_le ok.bits_le ok.g_le ok.logN_le ok.root ok.mu_pos
    ok.cube ok.cols ok.blkΓ ok.blkγ ok.blkr ok.blkp

omit [Fintype K] in
theorem Ok.sound (ok : c.Ok) {lam} (hn : c.Norms lam) : (c.tail H).front.Sound
    (fun st W => (toWit (c.read W)).Short st.2 st.1.h st.1.ct) ((2 : ℝ≥0∞) ^ lam)⁻¹ := by
  obtain ⟨B₀, h₀, e₀⟩ := hn.xi
  obtain ⟨B₁, h₁, e₁⟩ := hn.wh
  intro st W hW
  refine Front.ofProj_sound (p₀ := c.proj₀) (p₁ := c.proj₁) h₀ ok.dvd₀ (ok.dvdN.mul_left _) ok.blk₀
    h₁ ok.dvd₁ (ok.dvdN.mul_left _) ok.blk₁ st W fun h => hW ?_
  beta_reduce at h ⊢
  rw [short_iff, ← s₀_eq, ← s₁_eq]
  have e₀' : (B₀ : ℤ) ≤ P.B ^ 2 + 1 := by exact_mod_cast e₀
  have e₁' : (B₁ : ℤ) ≤ P.W ^ 2 + 1 := by exact_mod_cast e₁
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable (c) in
/-- Queries of the prover. -/
def cp : ℕ := 2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32 + 1
variable (c) in
/-- Queries of the verifier. -/
def cv : ℕ := 2 * (c.μ + 3) + c.l * (c.logN + 1) + 3

theorem Ok.costs (ok : c.Ok) : (c.sys H).Costs c.cp c.cv :=
  Iop.toSys_costs (P := (c.tail H).iop) (ok.wf (H := H)).pos

theorem Ok.complete (ok : c.Ok) : (c.sys H).Complete fun _ _ _ => True :=
  Iop.toSys_complete (P := (c.tail H).iop) (ok.wf (H := H)).pos ok.l_pos (TailA.complete _ ok.wf)
    fun _ _ _ _ _ => trivial

noncomputable def Ok.hvzk (ok : c.Ok) :=
  TailA.hvzk (ok.wf (H := H)) (TailA.ofStreams_decr_none c.basis _ _ ok.bits_le ok.q_ge ok.blkr)

/-- The simulator. -/
noncomputable def Ok.sim (ok : c.Ok) : (c.sys H).Sim := ok.hvzk.sysSim Digest _

end ClientCfg

end Sylvanite.Nizk
