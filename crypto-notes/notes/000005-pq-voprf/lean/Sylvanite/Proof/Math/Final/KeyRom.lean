import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Final.Key
import Sylvanite.Proof.Math.Final.Setting
/-! Key soundness and binding in the classical random-oracle model. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Suite Seeding Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Leak : Type}

theorem claimAdv_le (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {Good cpk cvk}
    (hc : (C.suite N).pk.Costs cpk cvk) {ext εpk}
    (hx : (C.suite N).pk.Extracts ((C.suite N).RelPk Good) ext εpk)
    {B : (romT β).Prog (C.seeding N).Claim} {T}
    (hB : B.Cost (Sum.elim (romT β).cost fun _ => 1) T) :
    claimAdv Good B ≤ εpk (T + cvk) + (T + 7 : ℕ) ^ 2 *
      ((Fintype.card Digest : ℝ≥0∞)⁻¹ + (Fintype.card Digest : ℝ≥0∞)⁻¹) := by
  refine le_trans (le_of_eq ?_) (claimJudge_le (Z := C.seeding N) hc hx
    ((β.raise_qbound (flat_qbound β hB) ([], [])).map Prod.fst))
  refine (congrFun (congrArg DFunLike.coe (romT_typed β _)) true).trans ?_
  rw [← pr_true_eq, Privacy.Pr_map]
  have e : Prod.fst <$> (flat β (B >>= fun k => Model.hon (M := romT β)
      (liftR ((C.seeding N).claimJudge Good k)))).sim β.raise ([], []) =
      Prod.fst <$> (flat β B).sim β.raise ([], []) >>= (C.seeding N).claimJudge Good := by
    rw [flat_bind, sim_bind, _root_.map_bind, bind_map_left]
    congr 1; funext o
    rw [flat_hon, liftR_raise, Functor.map_map]; exact id_map _
  exact congrArg (fun c => Pr (Comp.run (C.seeding N).rom c _) fun o => o.1 = true) e

namespace Setting
variable (T : Setting C N)

theorem keyEnc : KeyEnc T.W T.E.w where
  pk _ := rfl
  inj := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    obtain ⟨h1, h2⟩ := List.append_inj (Hash.bytes_injective (List.append_cancel_left e))
      (C.length_bodyWords _ _)
    exact Prod.ext (C.bodyWords_injective T.fits.q h1) h2
  det := T.costPk.det

theorem kid2Ok {H} (h : T.Ok H) : Kid2Ok T.E.w H := fun π =>
  ((h _).trans ((hashEqs T.fits T.E fun b => H (.inl b)).kid2 π)).symm

/-- The loss after `T` hash calls. -/
noncomputable def _root_.Sylvanite.Final.epsKey (T : ℕ) : ℝ≥0∞ := T / 2 ^ num(level) + 5 * T ^ 2 / 2 ^ num(digestBits)

/-- **Key soundness and binding**, for parties that load keys as `attempts` do. -/
theorem keyCore {Good} {Y : Parties C N Leak} {n} (hY : Loads T.W Y n) (hn : n ≤ 512)
    (hv : T.cvk ≤ 500) (hx : ∃ ext, (C.suite N).pk.Extracts ((C.suite N).RelPk Good) ext epsExt)
    (π₀ : N.pk.Proof) : (typed T.W Y Good).KeyCore T.model (goodKey T.W Good)
      fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9) := by
  intro α A qH qL h
  obtain ⟨_, hx⟩ := hx
  let pk₀ : PubKey C.hashes := ⟨fun _ => (0 : Word), 0, 0, 0⟩
  refine (keyAdv_le_claim T.keyEnc passes_goodKey hY (T.pointwise.mono fun _ => T.kid2Ok)
    ((pk₀, π₀), (pk₀, fun _ => (0 : Word)), π₀) A).trans ((claimAdv_le T.β T.costPk hx
      (cost_claimant hY T.costPk.verify _ h)).trans ?_)
  have m : (n + T.cvk + 9) * qL ≤ 2 ^ 10 * qL := Nat.mul_le_mul_right _ (by omega)
  show _ ≤ epsKey (qH + 2 ^ 10 * qL + 2 ^ 9)
  obtain ⟨U, hU⟩ : ∃ U, U = qH + 2 ^ 10 * qL + 2 ^ 9 := ⟨_, rfl⟩
  have a : qH + (n + T.cvk + 9) * qL + T.cvk ≤ U := by omega
  have b : qH + (n + T.cvk + 9) * qL + 7 ≤ U := by omega
  rw [← hU, epsExt, epsKey, Nizk.KeyCfg.card_digest]
  calc _ ≤ U * ((2 : ℝ≥0∞) ^ num(level))⁻¹ + 3 * U ^ 2 / 2 ^ num(digestBits)
        + U ^ 2 * ((2 ^ num(digestBits))⁻¹ + (2 ^ num(digestBits))⁻¹) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Without a size condition every key has a witness. -/
theorem extracts_true : (C.suite N).pk.Extracts ((C.suite N).RelPk fun _ => True)
    (fun _ pk _ _ => ⟨0, pk.mat.U.map Neg.lift, pk.mat.V.map Neg.lift, 0⟩) fun _ => 0 := by
  intro ctx α c T _
  refine (pr_eq_zero ?_).le
  rintro o - ⟨L, -, st, π, -, h⟩
  refine h ⟨⟨?_, ?_⟩, trivial⟩ <;> ext i j : 2 <;>
    simp [Params.PkWit.diag, Neg.cast_lift, Matrix.map_zero]

/-- **Binding** alone costs collisions only. -/
theorem bindCore {Good} {Y : Parties C N Leak} {n} (hY : Loads T.W Y n) (hn : n ≤ 512)
    (hv : T.cvk ≤ 500) (π₀ : N.pk.Proof) : (typed T.W Y Good).KeyCore T.model
      (fun _ _ => pure true) fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits) := by
  intro α A qH qL h
  let pk₀ : PubKey C.hashes := ⟨fun _ => (0 : Word), 0, 0, 0⟩
  refine (keyAdv_le_claim T.keyEnc (passes_true (Good := fun _ => True)) hY
    (T.pointwise.mono fun _ => T.kid2Ok)
    ((pk₀, π₀), (pk₀, fun _ => (0 : Word)), π₀) A).trans ((claimAdv_le T.β T.costPk extracts_true
      (cost_claimant hY T.costPk.verify _ h)).trans ?_)
  have m : (n + T.cvk + 9) * qL ≤ 2 ^ 10 * qL := Nat.mul_le_mul_right _ (by omega)
  show _ ≤ 2 * ((qH + 2 ^ 10 * qL + 7 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ num(digestBits)
  rw [zero_add, Nizk.KeyCfg.card_digest]
  calc _ ≤ ((qH + 2 ^ 10 * qL + 7 : ℕ) : ℝ≥0∞) ^ 2 * ((2 ^ num(digestBits))⁻¹ + (2 ^ num(digestBits))⁻¹) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Setting
end Sylvanite.Final

namespace Sylvanite.Suites
open Final Nizk

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.keyCore_of (s : SuiteId) {Leak} {Y : Parties s.C _ Leak} {n} (hY : Loads s.setting.W Y n)
    (hn : n ≤ 512) : (typed s.setting.W Y s.priv.Good).KeyCore s.setting.model
      (goodKey s.setting.W s.priv.Good) fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9) :=
  s.setting.keyCore hY hn (show s.key.cv ≤ 500 by cases s <;> decide +kernel) s.client.extracts
    ⟨fun _ => 0, [], 0, [], []⟩

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.bindCore_of (s : SuiteId) {Leak} {Y : Parties s.C _ Leak} {n} (hY : Loads s.setting.W Y n)
    (hn : n ≤ 512) : (typed s.setting.W Y s.priv.Good).KeyCore s.setting.model
      (fun _ _ => pure true) fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  s.setting.bindCore hY hn (show s.key.cv ≤ 500 by cases s <;> decide +kernel) ⟨fun _ => 0, [], 0, [], []⟩

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.bindCore (s : SuiteId) : (typed s.setting.W (attempts s.setting.W) s.priv.Good).KeyCore
    s.setting.model (fun _ _ => pure true)
    fun qH qL => 2 * (qH + 2 ^ 10 * qL + 7 : ℕ) ^ 2 / 2 ^ num(digestBits) :=
  s.bindCore_of (loads_attempts s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel)

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.keyCore (s : SuiteId) : (typed s.setting.W (attempts s.setting.W) s.priv.Good).KeyCore
    s.setting.model (goodKey s.setting.W s.priv.Good)
    fun qH qL => epsKey (qH + 2 ^ 10 * qL + 2 ^ 9) :=
  s.keyCore_of (loads_attempts s.setting.costPk.verify)
    (show s.key.cv + 4 ≤ 512 by cases s <;> decide +kernel)

end Sylvanite.Suites
