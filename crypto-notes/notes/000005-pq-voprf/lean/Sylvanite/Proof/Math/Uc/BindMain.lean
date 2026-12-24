import Sylvanite.Spec.Suite
import Sylvanite.Spec.Lemmas.Math.Uc.BindMain
import Sylvanite.Proof.Math.Uc.BindLower
import Sylvanite.Proof.Math.Uc.BindSeeds
import Sylvanite.Proof.Math.Uc.BindEvents
import Sylvanite.Proof.Math.Uc.BindDet
/-! References are bound to keys: the closed bound. -/
open ENNReal
namespace Sylvanite.Final.Uc.Bind
open Nizk Consts Privacy
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (T : Final.Setting C (proofs C.hashes c k))

/-- The costs of the honest calls are within those that `bindBound` charges. -/
def Cheap : Prop := ∀ qH u qU qE qL qP,
  tBind T qH u qU qE qL qP ≤ qH + 2 ^ 41 * (u + qU) + 2 ^ 9 * (qE + qL + qP)

theorem cheap_of (h1 : P.keyTries * (T.cpk + 6) + 3 ≤ 2 ^ 41) (h2 : T.cv + 2 ≤ 2 ^ 9)
    (h3 : T.cvk + 8 ≤ 2 ^ 9) : Cheap T := fun qH u qU qE qL qP => by
  have a := Nat.mul_le_mul_left u h1
  have a' := Nat.mul_le_mul_left qU (show P.keyTries * (T.cpk + 6) + 2 ≤ 2 ^ 41 by omega)
  have b := Nat.mul_le_mul_left qE h2
  have d := Nat.mul_le_mul_left qL (show T.cvk + 4 ≤ 2 ^ 9 by omega)
  have e := Nat.mul_le_mul_left qP h3
  unfold tBind; omega

theorem arith {n u t : ℕ} (hn : n ≤ t) (hu : u ≤ t) :
    (u * n / 2 ^ num(digestBits) + 3 * n * (n + 1) / 2 ^ num(digestBits) + (n * (2 ^ num(level))⁻¹ + 3 * n ^ 2 / 2 ^ num(digestBits)) +
      n * (2 ^ 2048)⁻¹ + 2 * u * n / 2 ^ num(digestBits) : ℝ≥0∞) ≤ t / 2 ^ num(level) + t ^ 2 / 2 ^ num(digestBits - 4) := by
  have h1 : (n : ℝ≥0∞) ≤ t := by exact_mod_cast hn
  have h2 : (u : ℝ≥0∞) ≤ t := by exact_mod_cast hu
  have h3 : (n : ℝ≥0∞) ≤ t * t := by exact_mod_cast hn.trans (Nat.le_mul_self t)
  have h4 : (n : ℝ≥0∞) * (n + 1) ≤ 2 * (t * t) := by
    rw [mul_add, mul_one, two_mul]; gcongr
  have h5 : ((2 : ℝ≥0∞) ^ 2048)⁻¹ ≤ (2 ^ num(digestBits))⁻¹ :=
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two (by norm_num))
  have h6 : ((2 : ℝ≥0∞) ^ num(digestBits - 4))⁻¹ = 16 * (2 ^ num(digestBits))⁻¹ := by
    rw [show (2 : ℝ≥0∞) ^ num(digestBits) = 16 * 2 ^ num(digestBits - 4) by rw [show num(digestBits) = 4 + num(digestBits - 4) from rfl, pow_add]; norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [div_eq_mul_inv, h6, mul_assoc 3 (n : ℝ≥0∞)]
  generalize ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹ = κ at *
  calc _ ≤ t * t * κ + 3 * (2 * (t * t)) * κ + (t * (2 ^ num(level))⁻¹ + 3 * t ^ 2 * κ) + t * t * κ +
        2 * t * t * κ := by gcongr
    _ = t * (2 ^ num(level))⁻¹ + t ^ 2 * (13 * κ) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem bindCore {Leak} {Y : Parties C (proofs C.hashes c k) Leak} [Plainly T Y] {ι} (hι : Lowers T Y ι) {a} (ok : k.Ok num(level) a) (hG : k.C.Good = T.Good) (hL : T.Lens)
    (hK : T.KdfApart)
    {Nice : P.MatA → Prop} (hN : (C.suite (proofs C.hashes c k)).KeyBound T.Good Nice (2 ^ 2048)⁻¹) (hC : Cheap T)
    {X : (typed T.W Y T.Good).ClientSim} {dev L} {U : Aux (shape T.W X dev L (finder T.W T.β) ι)}
    (hU : ∀ ck, U.keyOf ck = (C.suite (proofs C.hashes c k)).keyOf T.Good ck.K) :
    BindCore U bindBound := by
  intro α Z qH u qU qE qL qP h1 h2 h3 h4 h5 h6 h7
  let t₀ : Tag P := ⟨⟨[], by decide⟩, fun _ => rfl⟩
  obtain ⟨Z', hZ, h⟩ := hι X dev L U hU Z _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 t₀
  have hc := step_cost T (t₀ := t₀) (Y := Y) true hZ
  refine h.trans ((kdf_le T hK hZ).trans (le_trans ?_ (arith (u := u) (hC qH u qU qE qL qP) (by omega))))
  refine add_le_add ?_ le_rfl
  refine (Pr_mono _ fun o ho hb => ?_ : _ ≤ Pr _ fun o =>
    ((o.1.2.hit ∨ Late o.2) ∨ ExtBad ok o.2) ∨ NotNice Nice o.2).trans ?_
  · have := bad_imp T ok hG hL hN o ho hb; tauto
  refine (Pr_or _ _ _).trans (add_le_add ((Pr_or _ _ _).trans (add_le_add ((Pr_or _ _ _).trans
    (add_le_add (hit_le T hZ) (late_le T hc))) (extBad_le T ok hc))) (notNice_le T hN hc))

protected theorem _root_.Sylvanite.SuiteId.cheap (s : SuiteId) : Cheap s.setting := by
  refine cheap_of _ ?_ ?_ ?_ <;> cases s <;> decide +kernel
end Sylvanite.Final.Uc.Bind
