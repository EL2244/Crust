import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Quantum.ClaimKey
import Sylvanite.Proof.Math.Quantum.ClientSim
import Sylvanite.Proof.Math.Quantum.QNum
import Sylvanite.Proof.Math.Final.ClientKey
import Sylvanite.Proof.Math.Protocol.Bytes.Seeds
/-! Key soundness against quantum adversaries that also run sessions, which do not count for it. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
open Quantum Suite Seeding Scheme Nizk Consts Privacy
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Leak α κ : Type}

/-- Blind and Finalize do not ask the key proof's oracle. -/
structure Parties.KeyFree (Y : Parties C N Leak) : Prop where
  blind : ∀ k t xs r, (Y.blind k t xs r).Cost (C.seeding N).wPk 0
  finalize : ∀ st r, (Y.finalize st r).Cost (C.seeding N).wPk 0

theorem keyFree_attempts (W : (C.suite N).Codec) : (attempts W).KeyFree where
  blind k t xs r := by
    have e : ∀ q : (C.seeding N).XQ, (extra q).Cost (C.seeding N).wPk 0 := fun _ => Cost.ask _
    simp only [attempts, wBlind]
    split
    swap; · exact .pure _ _
    have tp (g) : (hedgeTapes (Z := C.seeding N) g).Cost (C.seeding N).wPk 0 :=
      ((cost_forFin fun a => e (.bseed a g)).mono (m := 0) (by simp)).bind (m := 0) fun σ =>
        (cost_forFin fun a => e (.btape (σ a))).mono (by simp)
    refine Cost.map (.bind (n := 0) (m := 0) ((e _).bind (m := 0) tp) fun ts =>
      key_lift ((key_hash _).bind (m := 0) fun r => ?_)) _
    split
    swap; · exact .pure _ _
    refine (key_points ..).bind (m := 0) fun _ => ?_
    split_ifs
    exacts [.pure _ _, key_cl _]
  finalize _ _ := (key_wFinalize W ..).map _

variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M : Reg Bytes}

/-- The program against independent oracles. -/
noncomputable def apartProg (B : (qromT β M).Prog κ) : (qromI β M).Prog κ :=
  Prod.fst <$> Comp.sim (viaProg (apart β)) B []

theorem cost_viaProg {B : (qromT β M).Prog κ} {w : TQ C N → ℕ} (hw : ∀ b, w (.inl b) = 1)
    (h1 : ∀ q, w q ≤ 1) {T} (hB : B.Cost (Sum.elim (qromT β M).cost w) T) :
    (apartProg β B).Cost (Sum.elim (qromI β M).cost w) T := by
  refine (Cost.sim ?_ hB _).map _
  rintro (o | q | q) L
  · refine (((apart β).step_cost (.inl o) L).mono_weight ?_).mono ?_
    · rintro ((_ | _) | q); exacts [le_rfl, le_rfl, h1 q]
    · cases o <;> exact le_rfl
  · refine (((apart β).step_cost (M := M) (.inr q) L).mono_weight ?_).mono (hw q).ge
    rintro ((_ | _) | q); exacts [le_rfl, le_rfl, h1 q]
  · exact (Cost.ask _).map _

theorem run_viaProg (B : (qromT β M).Prog κ) {j : κ → Comp (TQ C N) (TR C N) α}
    (hj : ∀ k, (j k).Cost wStr 0) : (qromT β M).run (B >>= fun k => Model.hon (j k)) =
      (qromI β M).run (apartProg β B >>= fun k => Model.hon (j k)) := by
  rw [via_prog (raises_bridge β), apartProg]
  congr 1
  erw [sim_bind, _root_.map_bind, bind_map_left]
  congr 1; funext o
  erw [viaProg_hon _ _ (hj _), Functor.map_map]
  exact id_map _

variable (T : Setting C N)

theorem Setting.q_keyAll_of {G₀ Fit good εpk κ εx εT}
    (hy : Claim.Hyp (C.seeding N) Fit εpk κ εx εT) (hg : PassesKey T.W Fit good)
    {Y : Parties C N Leak} {n cB cF} (hY : Loads T.W Y n) (hf : Y.KeyFree)
    (hc : (typed T.W Y G₀).ClientCosts n cB cF) (π₀ : N.pk.Proof) {A : Env (T.qmodel M) Leak α}
    {qH qL qS qF} (h : EnvBound A qH qL qS qF) : (typed T.W Y G₀).keyAdv good A ≤
      εpk (qH + (n + T.cvk + 9) * qL) +
        Claim.badErr κ εx εT (qH + ((n + T.cvk + 9) * qL + cB * qS + cF * qF) + 3 + 6) := by
  let pk₀ : PubKey C.hashes := ⟨fun _ => (0 : Word), 0, 0, 0⟩
  refine (keyAdv_le_claim T.keyEnc hg hY ((T.qpointwise M).mono fun _ => T.kid2Ok)
    ((pk₀, π₀), (pk₀, fun _ => (0 : Word)), π₀) A).trans ?_
  have load : ∀ l s, (claimClients T.W Y G₀ Fit (.load l) s).QBound (n + (T.cvk + 9)) := fun l s =>
    (qb_load hY l _).bind fun o => Cost.map (Cost.liftR (qb_keep T.costPk.verify ..)) _
  refine ((pr_true_eq _).symm.trans (congrArg (Pr · _) (run_viaProg T.β _
    (j := fun k => liftR ((C.seeding N).claimJudge Fit k)) fun _ => free_liftR _))).trans_le
    (Claim.claimJudge_le (Z := C.seeding N) hy
      (Claim.cost_weight' (cost_viaProg T.β (fun _ => rfl) (C.seeding N).wKey_le
        ((cost_serve_key ?_ h.hash (h.load.smul _) _).map _)))
      (Claim.cost_weight (cost_viaProg T.β (fun _ => rfl) (fun _ => le_rfl)
        ((Model.cost_serve ?_ h.hash (EnvBound.calls h ..) _).map _))))
  · rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
    · exact ((load l s).mono_weight (C.seeding N).wKey_le).mono (by simp [Cli.wLoad]; omega)
    · refine Cost.map ?_ _
      simp only [clients]; split
      · exact ((Cost.coin _ 0).bind (m := 0) fun _ => (Cost.liftR (hf.blind ..)).map _).bind'
          (fun _ => .pure _ 0) (by simp)
      · exact .pure _ _
    · refine Cost.map ?_ _
      simp only [clients]; split
      · rename_i a st _
        split_ifs
        · exact .pure _ _
        refine Cost.bind' (n := 0) ?_ (fun _ => .pure _ 0) (by simp)
        cases st
        exacts [.pure _ _, (Cost.liftR (hf.finalize ..)).map _]
      · exact .pure _ _
  · rintro (l | ⟨k, t, xs⟩ | ⟨j, r⟩) s
    · exact (load l s).mono (by simp [wCli, Cli.wLoad, Cli.wStart, Cli.wFinish]; omega)
    all_goals exact ((qbound_clients _ hc ⊤ _ _).mono
      (by simp [wCli, Cli.wLoad, Cli.wStart, Cli.wFinish])).map _

/-- **Key soundness and binding**, with `h` for the soundness term and `U` for collisions. -/
theorem Setting.q_keyAll (hp : 2 ^ num(fpBits) ≤ P.p) {Fit}
    (hy : Claim.Hyp (C.seeding N) Fit (Claim.keyErr T.cvk) (Fintype.card Digest : ℝ≥0∞)⁻¹ (wideMax P)
      (64 * wideMax P)) {Y : Parties C N Leak} {n cB cF} (hY : Loads T.W Y n) (hf : Y.KeyFree)
    (hc : (typed T.W Y Fit).ClientCosts n cB cF) (hn : n ≤ 512) (hv : T.cvk ≤ 500) (π₀ : N.pk.Proof)
    {A : Env (T.qmodel M) Leak α} {qH qL qS qF h U} (b : EnvBound A qH qL qS qF)
    (hh : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ h) (hU : h + cB * qS + cF * qF ≤ U) :
    (typed T.W Y Fit).keyAdv (goodKey T.W Fit) A ≤ 34 * h ^ 2 / 2 ^ num(level) + U ^ 3 / 2 ^ num(digestBits - 14) := by
  refine (T.q_keyAll_of hy passes_goodKey hY hf hc π₀ b).trans ?_
  have m : (n + T.cvk + 9) * qL ≤ 2 ^ 10 * qL := Nat.mul_le_mul_right _ (by omega)
  have c : qH + ((n + T.cvk + 9) * qL + cB * qS + cF * qF) + 3 + 6 ≤ U := by omega
  have c' : (h : ℝ≥0∞) ^ 3 ≤ U ^ 3 := by gcongr; omega
  have k4 : (9 : ℝ≥0∞) * (2 ^ num(digestBits))⁻¹ ≤ (2 ^ num(digestBits - 13))⁻¹ := two_pow_inv_le _ 13 (by norm_num) rfl
  have k5 : (2 : ℝ≥0∞) * (2 ^ num(digestBits - 13))⁻¹ ≤ (2 ^ num(digestBits - 14))⁻¹ := two_pow_inv_le _ 1 (by norm_num) rfl
  rw [Claim.keyErr]
  grw [dl192_sq_le (U := h) (by omega), Claim.badErr_le hp, c, c']
  simp only [div_eq_mul_inv]
  calc _ = 34 * h ^ 2 * (2 ^ num(level))⁻¹ + U ^ 3 * ((2 ^ num(digestBits - 13))⁻¹ + 9 * ((2 : ℝ≥0∞) ^ num(digestBits))⁻¹) := by ring
    _ ≤ 34 * h ^ 2 * (2 ^ num(level))⁻¹ + U ^ 3 * (2 * (2 ^ num(digestBits - 13))⁻¹) := by rw [two_mul]; gcongr
    _ ≤ _ := by gcongr

end Sylvanite.Final

namespace Sylvanite.Suites
open Final Nizk Quantum Scheme
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.q_keyAll (s : SuiteId) {Leak α} {Y : Parties s.C _ Leak} {n cB cF} (hY : Loads s.setting.W Y n)
    (hf : Y.KeyFree) (hc : (typed s.setting.W Y s.priv.Good).ClientCosts n cB cF) (hn : n ≤ 512)
    {M} {A : Env (s.setting.qmodel M) Leak α} {qH qL qS qF h U} (b : EnvBound A qH qL qS qF)
    (hh : qH + 2 ^ 10 * qL + 2 ^ 9 ≤ h) (hU : h + cB * qS + cF * qF ≤ U) :
    (typed s.setting.W Y s.priv.Good).keyAdv (goodKey s.setting.W s.priv.Good) A
      ≤ 34 * h ^ 2 / 2 ^ num(level) + U ^ 3 / 2 ^ num(digestBits - 14) :=
  s.setting.q_keyAll (by cases s <;> decide +kernel) (Claim.hyp s.keyOk s.good) hY hf hc hn
    (show s.key.cv ≤ 500 by cases s <;> decide +kernel) ⟨fun _ => 0, [], 0, [], []⟩ b hh hU

end Sylvanite.Suites
