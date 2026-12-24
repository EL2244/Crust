import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Leak.ClientClaim
import Sylvanite.Proof.Math.Final.KeyRom
import Sylvanite.Proof.Math.Final.ZeroSuites
/-! The claim from the one-shot key game and the one-shot zero game. -/
open ENNReal
namespace Sylvanite.Final
open Model Suite Seeding Privacy Consts
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Good : P.PkWit → Prop}
  {M : Model (TQ C N) (TR C N)}

/-- The key of a claim; `k₀` if there is none. -/
def keyOfClaim (k₀ : PubKey C.hashes × N.pk.Proof) (c : Option (Claim (C.suite N))) :
    (C.seeding N).Claim :=
  let k := (c.map Prod.fst).getD k₀
  (k, (k.1, fun _ => (0 : Word)), k.2)

/-- The points of a claim. -/
noncomputable def pointsOfClaim (c : Option (Claim (C.suite N))) : List (C.suite N).ZeroClaim :=
  c.elim [] fun c => List.ofFn fun i => (c.1, c.2.1, c.2.2 i)

theorem val_checkKey' (hd : ∀ st A π, (N.pk.verify st A π).Det) (H : ∀ q, (C.suite N).R q) (pk π) :
    ∃ o, ((C.suite N).checkKey pk π).val H = some o ∧ ∀ ck, o = some ck →
      ck.kid = H (.inl (.kid pk π)) ∧
        ck.K = ⟨pk.mat, ((C.suite N).H.toA (H (.inl (.expA pk.seed)))).getD 0⟩ := by
  simp only [checkKey, val_bind, val_hash, Option.bind_some]
  rcases e : (C.suite N).H.toA (H (.inl (.expA pk.seed))) with _ | A
  · exact ⟨none, rfl, by simp⟩
  obtain ⟨b, hb⟩ := (hd pk A π).eval_pure (H := fun q => H (.inr (.inr q)))
  have hv := (hd pk A π).val_of_eval hb
  simp only [checkKeyWith, val_bind, val_liftPk]
  erw [hv]
  cases b
  · exact ⟨none, rfl, by simp⟩
  · exact ⟨_, rfl, by rintro _ ⟨rfl⟩; exact ⟨rfl, by simp⟩⟩

theorem judge_cases (hd : ∀ st A π, (N.pk.verify st A π).Det) (H : ∀ q, (C.seeding N).R q) (k₀ c) :
    ∃ b, ((C.seeding N).lift (judge (S := C.suite N) Good c)).val H = some b ∧ (b = true →
      ((C.seeding N).claimJudge Good (keyOfClaim k₀ c)).val H = some true ∨
      ∃ d ∈ pointsOfClaim c, Holds Good (induced H) d) := by
  classical
  rw [val_lift]
  rcases c with _ | ⟨⟨pk, π⟩, t, xs⟩
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨o, ho, hk⟩ := val_checkKey' hd (induced H) pk π
  simp only [judge, val_bind, ho, Option.bind_some]
  rcases o with _ | ck
  · exact ⟨false, rfl, by simp⟩
  obtain ⟨e1, e2⟩ := hk ck rfl
  simp only [unfit]
  split_ifs with hw
  swap
  · refine ⟨true, rfl, fun _ => .inl ?_⟩
    unfold claimJudge
    rw [val_bind, val_lift]
    erw [ho]
    exact congrArg some (decide_eq_true ⟨ck, rfl, .inl hw⟩)
  simp only [val_bind, val_hash, Option.bind_some]
  split
  swap
  · exact ⟨false, rfl, by simp⟩
  rename_i h hh
  rw [val_bind, val_forFin (v := fun i => (C.suite N).H.toX
    (induced H (.inl (.h1 ck.kid t (xs i))))) fun _ => rfl]
  refine ⟨_, rfl, fun e => .inr ?_⟩
  obtain ⟨i, hi⟩ := of_decide_eq_true e
  refine ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, h, e1 ▸ hh, ?_⟩
  dsimp only
  rw [← e1, ← e2]; exact hi

/-- In every model that is an average over fixed functions, a claim that wins gives an accepted key without a
witness, or a zero. -/
theorem claim_le {ok} (hM : M.Pointwise ok) (hd : ∀ st A π, (N.pk.verify st A π).Det) (k₀)
    (B : M.Prog (Option (Claim (C.suite N)))) :
    Pr (M.run (B >>= fun c =>
      Model.hon (liftR ((C.seeding N).lift (judge (S := C.suite N) Good c))))) (· = true) ≤
    claimAdv Good (keyOfClaim k₀ <$> B) + Pr (M.run (zeroGame Good (B >>= fun c =>
      Model.hon (liftR (firstZero _ Good (pointsOfClaim c)))))) (· = true) := by
  rw [claimAdv, ← pr_true_eq]
  refine (hM.pr_le_add (ε := 0) fun H _ τ e t => ?_).trans_eq (add_zero _)
  rw [bind_map_left, zeroGame, bind_assoc]
  simp only [← hon_bind]
  rw [at_run_bind_hon, at_run_bind_hon, at_run_bind_hon, add_zero, pr_bind_ex, pr_bind_ex,
    pr_bind_ex, ← ex_add]
  refine ex_mono _ fun c _ => ?_
  obtain ⟨b, hb, h⟩ := judge_cases (Good := Good) hd (fun q => H (.inr q)) k₀ c
  rw [eval_liftR, eval_of_val hb]
  cases b
  · simp
  refine (Pr_le_one _ _).trans ?_
  rcases h rfl with h | h
  · rw [eval_liftR, eval_of_val h]; simp
  · obtain ⟨d, hd, k⟩ := val_firstZero _ h
    refine le_add_left ?_
    rw [eval_bind, eval_liftR, eval_of_val hd, PMF.pure_bind, eval_liftR, Option.elim]
    erw [eval_of_val (val_judge _ d)]
    simp [k]

/-- The loss after `T` hash calls. -/
noncomputable def epsClaim (T : ℕ) : ℝ≥0∞ :=
  (T + 2 ^ 9 : ℕ) / 2 ^ num(level) + 11 * (T + 2 ^ 9 : ℕ) ^ 2 / 2 ^ num(digestBits)

theorem Setting.claimIn (T : Setting C N) (hv : T.cvk ≤ 500) (hm : P.nMain ≤ 64)
    (hp : 2 ^ num(fpBits) ≤ P.p) (hx : ∃ ext, (C.suite N).pk.Extracts ((C.suite N).RelPk Good) ext epsExt)
    (π₀ : N.pk.Proof) : ClaimIn T.model Good epsClaim := by
  intro B n hB
  obtain ⟨_, hx⟩ := hx
  have hz : (B >>= fun c => (Model.hon (liftR (firstZero _ Good (pointsOfClaim c))) :
      T.model.Prog _)).Cost (Sum.elim T.model.cost fun _ => 1) (n + 6 * 64) :=
    hB.bind fun c => cost_hon (Cost.liftR ((qb_firstZero _).mono (by
      cases c <;> simp [pointsOfClaim]; exact Nat.mul_le_mul_left 6 hm)))
  refine (claim_le T.pointwise T.costPk.det (⟨fun _ => (0 : Word), 0, 0, 0⟩, π₀) B).trans
    ((add_le_add (claimAdv_le T.β T.costPk hx (hB.map _))
      ((zeroGame_le T.β C.spread hz).trans (zeroErr_le hp _))).trans ?_)
  rw [epsClaim]
  obtain ⟨U, hU⟩ : ∃ U, U = n + 2 ^ 9 := ⟨_, rfl⟩
  have a : n + T.cvk ≤ U := by omega
  have b : n + 7 ≤ U := by omega
  have c : n + 6 * 64 + 3 ≤ U := by omega
  rw [← hU, epsExt, Nizk.KeyCfg.card_digest]
  calc _ ≤ U * ((2 : ℝ≥0∞) ^ num(level))⁻¹ + 3 * U ^ 2 / 2 ^ num(digestBits)
        + U ^ 2 * ((2 ^ num(digestBits))⁻¹ + (2 ^ num(digestBits))⁻¹) + 6 * U ^ 2 / 2 ^ num(digestBits) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

end Sylvanite.Final

namespace Sylvanite.Suites
open Final Nizk

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.claimIn (s : SuiteId) : ClaimIn s.setting.model s.priv.Good epsClaim :=
  s.setting.claimIn (show s.key.cv ≤ 500 by cases s <;> decide +kernel) (by cases s <;> decide) (by cases s <;> decide +kernel)
    s.client.extracts ⟨fun _ => 0, [], 0, [], []⟩

end Sylvanite.Suites
