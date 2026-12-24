import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.ZkOneSuites
import Sylvanite.Proof.Math.Quantum.ZkTwo
import Sylvanite.Proof.Math.Quantum.ZkSuites
/-! The client proof of each suite has a simulator that is given the challenge and programs two points. -/
open ENNReal
namespace Sylvanite.Nizk
open Quantum Suites Privacy

namespace ClientCfg
open Client Classical
variable {P : Params} {K : Type} [Field K] [Algebra (ZMod P.q) K] [Fintype K] (c : ClientCfg P K)
  {H : Hashes P} {ψ a lam zk : ℕ}

omit [Fintype K] in
theorem proj_fake (st : ClSt H × P.FullKey) (x z) :
    (c.tail H).front.proj st x (c.fake st x z) = z := by
  funext r
  simp only [fake, proj_tab]
  induction r using Fin.addCases <;> simp

variable (H) in
/-- Zero knowledge with error `δ T` for the simulator that is given the challenge and `z` and programs two points,
against continuations of at most `T` calls. -/
def TwoPoints (δ : ℕ → ℝ≥0∞) : Prop :=
  ∀ st key w y (M : Reg (c.sys H).Q) (T : ℕ) (L : (c.sys H).L) (ψ : Vec (Bas (c.sys H).R M)),
    Supp all T L ψ → ∀ (α : Type) (D : Option (c.sys H).Proof → Game (c.sys H).R M α),
    (∀ π, (D π).Cost (wq all) T) →
    QClose (δ T) (inGame (reads ((c.sys H).prove st key w y)) >>= D)
      (inGame (Comp.coin (U (Raw c.B)) >>= fun x => ((c.tail H).iop.comap (·, key)).two st x
        (c.fake (st, key) x ((c.tail H).front.proj (st, key) x (c.tab w y)))) >>= D) L ψ

variable {c} in
theorem Ok.twoPoints (ok : c.Ok)
    (h : NumA P.q c.bits c.logN ψ c.k c.nr c.l c.η c.g a lam c.e c.μ zk)
    (hp : 2 ^ 2400 ≤ P.q ^ c.nr)
    (hn : 16 * (2 * 2 ^ c.logN + 2 * (c.μ + 3) + 2 ^ 32) ≤ 25 * 2 ^ 32) :
    c.TwoPoints H fun T => 2 * (((2 : ℝ≥0∞) ^ zk)⁻¹ + epsQzk T) := by
  intro st key w y M T L φ hφ α D hD g hg
  let _ : DecidableEq (Q _ _ _ _) := (c.sys H).decQ
  have := ((ok.hvzk (H := H)).comap (·, key)).qzk_two (D := Digest) (by change 2 ≤ c.μ + 3; omega)
    ((ok.wf (H := H)).pos.opens' (P := (c.tail H).iop) key) (pr := (2 ^ num(digestBits))⁻¹)
    (by rw [ZMod.card]; exact h.fresh_le) (by rw [KeyCfg.card_digest]) (w := c.tab w y) trivial
    (fake := c.fake (st, key)) (fun x z => ⟨trivial, c.proj_fake _ x z⟩) hφ D hD g hg
  have h1 : c.μ * (c.e * (2 ^ 256)⁻¹ + 2 / Fintype.card K) +
      (2 * c.μ - 2 : ℕ) / (Fintype.card K : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ zk)⁻¹ :=
    le_trans (by gcongr; exact Nat.sub_le _ _) (h.zk_le c.basis)
  rw [ZMod.card, add_assoc] at this
  have h2 := mul_le_mul_left (mul_le_mul_right
    (add_le_add h1 (add_le_add (hidden_term hp T) (fresh_term hn (T + 1)))) 2) (nsq φ)
  exact ⟨this.1.trans (add_le_add le_rfl h2), this.2.trans (add_le_add le_rfl h2)⟩

end ClientCfg

protected theorem _root_.Sylvanite.SuiteId.cl_two (s : SuiteId) (ht : s.tagged) (H : Hashes s.P) : s.cl.TwoPoints H fun T =>
    2 * (((2 : ℝ≥0∞) ^ s.zk)⁻¹ + epsQzk T) :=
  s.clOk.twoPoints s.numA (by cases s <;> first | exact absurd ht (by decide) | decide +kernel) (by cases s <;> first | exact absurd ht (by decide) | decide +kernel)

end Sylvanite.Nizk
