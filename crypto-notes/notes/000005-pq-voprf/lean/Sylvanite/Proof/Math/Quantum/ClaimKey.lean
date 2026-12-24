import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ClaimSuites
import Sylvanite.Proof.Math.Quantum.ViaZero
import Sylvanite.Proof.Math.Final.KeyRom
/-! Key soundness and binding against quantum adversaries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum.Claim
open Sylvanite.Comp Final Privacy Suite Seeding Bridge Nizk Consts
section
variable {S : Suite} {Z : Seeding S} {Bq A : Type} [DecidableEq (KQ Z Bq)] [Fintype A] [Nonempty A]
  {M : Reg (KQ Z Bq)} {Fit : S.P.PkWit → Prop} {εpk : ℕ → ℝ≥0∞} {κ εx εT : ℝ≥0∞}

theorem claimJudge_le (hy : Hyp Z Fit εpk κ εx εT)
    {B : Prog (KR Z Bq A) M _ (KR Z Bq A) Z.Claim} {T' T : ℕ}
    (hB' : B.Cost (weight 1 Z.wKey) T') (hB : B.Cost (weight 1 fun _ => 1) T) :
    Pr ((qrom _ M).run (B >>= fun k => liftR (liftR (Z.claimJudge Fit k)))) (· = true) ≤
      εpk T' + badErr κ εx εT (T + 3 + 6) := by
  classical
  refine judged_le hy hB' hB (fun k => some k.1)
    (p := fun k => .query (k1 k.1.1) fun d => .query (k2 k.1.2) fun e => .query (k1 k.2.1.1) fun d' =>
      .pure [k1 k.1.1, k0 d e, k1 k.2.1.1, k0 d' k.2.1.2, k2 k.1.2, k2 k.2.2])
    (fun k => .query _ _ 2 fun _ => .query _ _ 1 fun _ => .query _ _ 0 fun _ => .pure _ _)
    (fun H k => [k1 k.1.1, k0 (H (k1 k.1.1)) (H (k2 k.1.2)), k1 k.2.1.1,
      k0 (H (k1 k.2.1.1)) k.2.1.2, k2 k.1.2, k2 k.2.2]) (fun H k => rfl) fun H k => ?_
  obtain ⟨⟨pk, π⟩, ⟨pk', d'⟩, π'⟩ := k
  obtain ⟨o, ho, hk⟩ := val_checkKey hy.det H pk π
  have hj : (Z.claimJudge Fit ((pk, π), (pk', d'), π')).val (ty H) = some (decide (∃ ck, o = some ck ∧
      ((¬ ∃ w : S.P.PkWit, w.Encrypts ck.K ∧ Fit w) ∨
        H (k0 (H (k1 pk')) d') = ck.kid ∧ (pk', d') ≠ (pk, H (k2 π)) ∨ H (k2 π') = H (k2 π) ∧ π' ≠ π))) := by
    rw [claimJudge, val_bind, val_lift, ho]
    exact congrArg some (decide_eq_decide.2 Iff.rfl)
  refine ⟨_, (eval_liftR ..).trans (eval_of_val hj), fun e => ?_⟩
  obtain ⟨ck, hck, e'⟩ := of_decide_eq_true e
  clear e hj
  obtain ⟨a, ha, hv, rfl⟩ := hk ck hck
  rcases e' with e | ⟨e, ne⟩ | ⟨e, ne⟩
  · exact .inl ⟨pk, π, a, rfl, ha, hv, e⟩
  · refine .inr ⟨le_rfl, .inl ?_⟩
    by_cases c : ((H (k1 pk') : Z.Sd), d') = (H (k1 pk), H (k2 π))
    · obtain ⟨c1, c2⟩ := Prod.mk.inj c
      exact .inl ⟨pk', pk, H (k1 pk), ⟨k1 pk', by simp, congrArg (Ent.B pk') c1⟩,
        ⟨k1 pk, by simp, rfl⟩, fun h => ne (Prod.ext h c2)⟩
    · exact .inr (.inr ⟨_, _, _, _, _, ⟨k0 (H (k1 pk')) d', by simp, congrArg (Ent.K _ _) e⟩,
        ⟨k0 (H (k1 pk)) (H (k2 π)), by simp, rfl⟩, c⟩)
  · exact .inr ⟨le_rfl, .inl (.inr (.inl ⟨π', π, H (k2 π), ⟨k2 π', by simp, congrArg (Ent.P π') e⟩,
      ⟨k2 π, by simp, rfl⟩, ne⟩))⟩
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Leak : Type} (T : Setting C N)

theorem keyCore_of {G₀ Fit good εpk κ εx εT} (hy : Hyp (C.seeding N) Fit εpk κ εx εT)
    (hg : PassesKey T.W Fit good) {Y : Parties C N Leak} {n} (hY : Loads T.W Y n)
    (π₀ : N.pk.Proof) (M : Reg Bytes) : (typed T.W Y G₀).KeyCore (T.qmodel M) good fun qH qL =>
      εpk (qH + (n + T.cvk + 9) * qL) + badErr κ εx εT (qH + (n + T.cvk + 9) * qL + 3 + 6) := by
  intro α A qH qL h
  let pk₀ : PubKey C.hashes := ⟨fun _ => (0 : Word), 0, 0, 0⟩
  refine (keyAdv_le_claim T.keyEnc hg hY ((T.qpointwise M).mono fun _ => T.kid2Ok)
    ((pk₀, π₀), (pk₀, fun _ => (0 : Word)), π₀) A).trans ?_
  obtain ⟨B, hB, e⟩ := claim_apart T.β _ (j := fun k => liftR ((C.seeding N).claimJudge Fit k))
    (fun _ => free_liftR _) (cost_claimant hY T.costPk.verify _ h)
  exact ((pr_true_eq _).symm.trans (congrArg (Pr · _) e)).trans_le (claimJudge_le (Z := C.seeding N) hy
    (cost_wKey (cost_weight hB)) (cost_weight hB))

include T in
/-- Without a size condition every key has a witness. -/
theorem hyp_true : Hyp (C.seeding N) (fun _ => True) (fun _ => 0) (Fintype.card Digest : ℝ≥0∞)⁻¹
    (wideMax P) (64 * wideMax P) := by
  refine ⟨fun ctx M B n _ => (pr_eq_zero fun o _ h => h.2 ?_).le, T.costPk.det, C.spread, le_rfl, le_rfl⟩
  refine ⟨⟨0, o.1.1.mat.U.map Neg.lift, o.1.1.mat.V.map Neg.lift, 0⟩, ⟨?_, ?_⟩, trivial⟩ <;>
    ext i j : 2 <;> simp [Params.PkWit.diag, Neg.cast_lift, Matrix.map_zero]

theorem keyErr_mono (cv) {a b : ℕ} (h : a ≤ b) : keyErr cv a ≤ keyErr cv b := by
  unfold keyErr dl192 dlOf mC mH
  gcongr <;> (apply rt_mono; gcongr)

/-- The loss for collisions after `qH` queries and `qL` loads. -/
noncomputable def bindBound (qH qL : ℕ) : ℝ≥0∞ := 9 * (qH + 2 ^ 10 * qL + 9 : ℕ) ^ 3 / 2 ^ num(digestBits)

/-- The same with the soundness error of the key proof. -/
noncomputable def keyBound (cv qH qL : ℕ) : ℝ≥0∞ := keyErr cv (qH + 2 ^ 10 * qL) + bindBound qH qL

/-- **Binding** alone costs collisions only. -/
theorem bindCore (hp : 2 ^ num(fpBits) ≤ P.p) {G₀} {Y : Parties C N Leak} {n} (hY : Loads T.W Y n)
    (hn : n ≤ 512) (hv : T.cvk ≤ 500) (π₀ : N.pk.Proof) (M : Reg Bytes) :
    (typed T.W Y G₀).KeyCore (T.qmodel M) (fun _ _ => Pure.pure true) bindBound := fun A qH qL h => by
  refine (keyCore_of T (hyp_true T) passes_true hY π₀ M A qH qL h).trans ?_
  have m : (n + T.cvk + 9) * qL ≤ 2 ^ 10 * qL := Nat.mul_le_mul_right _ (by omega)
  refine (zero_add _).trans_le ((badErr_le hp _).trans ?_)
  rw [bindBound]
  have : qH + (n + T.cvk + 9) * qL + 3 + 6 ≤ qH + 2 ^ 10 * qL + 9 := by omega
  gcongr

/-- **Key soundness and binding.** -/
theorem keyCore (hp : 2 ^ num(fpBits) ≤ P.p) {Fit cv} (hy : Hyp (C.seeding N) Fit (keyErr cv)
    (Fintype.card Digest : ℝ≥0∞)⁻¹ (wideMax P) (64 * wideMax P)) {Y : Parties C N Leak} {n}
    (hY : Loads T.W Y n) (hn : n ≤ 512) (hv : T.cvk ≤ 500) (π₀ : N.pk.Proof) (M : Reg Bytes) :
    (typed T.W Y Fit).KeyCore (T.qmodel M) (goodKey T.W Fit) (keyBound cv) := fun A qH qL h => by
  refine (keyCore_of T hy passes_goodKey hY π₀ M A qH qL h).trans ?_
  have m : (n + T.cvk + 9) * qL ≤ 2 ^ 10 * qL := Nat.mul_le_mul_right _ (by omega)
  refine add_le_add (keyErr_mono _ (by omega)) ((badErr_le hp _).trans ?_)
  have : qH + (n + T.cvk + 9) * qL + 3 + 6 ≤ qH + 2 ^ 10 * qL + 9 := by omega
  rw [bindBound]; gcongr

open Suites

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.q_keyCore (s : SuiteId) {Leak} {Y : Parties s.C _ Leak} {n} (hY : Loads s.setting.W Y n)
    (hn : n ≤ 512) (M) : (typed s.setting.W Y s.priv.Good).KeyCore (s.setting.qmodel M)
      (goodKey s.setting.W s.priv.Good) (keyBound s.key.cv) :=
  keyCore _ (by cases s <;> decide +kernel) (hyp s.keyOk s.good) hY hn
    (show s.key.cv ≤ 500 by cases s <;> decide +kernel) ⟨fun _ => 0, [], 0, [], []⟩ M

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.q_bindCore (s : SuiteId) {Leak} {Y : Parties s.C _ Leak} {n} (hY : Loads s.setting.W Y n)
    (hn : n ≤ 512) (M) : (typed s.setting.W Y s.priv.Good).KeyCore (s.setting.qmodel M)
      (fun _ _ => Pure.pure true) bindBound :=
  bindCore _ (by cases s <;> decide +kernel) hY hn (show s.key.cv ≤ 500 by cases s <;> decide +kernel)
    ⟨fun _ => 0, [], 0, [], []⟩ M

end Sylvanite.Quantum.Claim
