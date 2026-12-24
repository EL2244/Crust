import Sylvanite.Proof.Math.Protocol.Client.GameMain
import Sylvanite.Proof.Math.Protocol.Client.GameCost
import Sylvanite.Proof.Math.Protocol.Client.GameIdeal
import Sylvanite.Proof.Math.Protocol.Client.Session
/-! Real clients are simulated by ideal clients, against any server and any environment. -/
open PMF ENNReal
namespace Sylvanite.Suite
open Privacy Client

/-- The simulation error for `qH` hash queries, `qS` started and `qF` finished sessions. -/
noncomputable def clientErr (S : Suite) (cp cvk : ℕ) (δ εpk : ℕ → ℝ≥0∞) (ε₁ ε₂ εx εT : ℝ≥0∞)
    (qH qS qF : ℕ) : ℝ≥0∞ :=
  let T : ℕ := qH + qS * (2 + S.P.nMain) + qF * (1 + 2 * S.P.nMain)
  qS * (S.tries δ ε₂ (qH + S.P.blindTries * cp * qS) * (δ (qH + S.P.blindTries * cp * qS) + ε₁ + ε₂))
    + εpk (qH + qS * cvk)
    + T * (T / Fintype.card S.H.Kid + 3 * εx + T * εT)

variable {S : Suite} {X : S.cl.Sim} {Good : S.P.PkWit → Prop} {cp cv cpk cvk : ℕ}
  {δ εpk : ℕ → ℝ≥0∞} {ε₁ ε₂ εx εT : ℝ≥0∞}

/-- **Client simulation.** Requests, attempt counts and verdicts can be produced without the
inputs; accepted outputs are the function of the public key, up to the server's deviation. -/
theorem clients_close (hC : S.cl.Costs cp cv) (hK : S.pk.Costs cpk cvk)
    (hZ : X.ZK (fun _ _ _ => True) cp δ) (hV : S.ViewHides X Good ε₁) (hS : S.ShortWhp ε₂)
    {ext} (hE : S.pk.Extracts (S.RelPk Good) ext εpk) (hs : S.H.Spread εx εT)
    (G : S.H.Seed → Option S.P.MatA) {α} (env : Comp S.CQ S.CR α) {qH qS qF : ℕ}
    (hH : env.Cost CQ.wH qH) (hS' : env.Cost CQ.wS qS) (hF : env.Cost CQ.wF qF) :
    Close (S.clientErr cp cvk δ εpk ε₁ ε₂ εx εT qH qS qF)
      (S.realClients G env) (S.idealClients X Good G false env) := by
  let T := qH + S.P.blindTries * cp * qS
  let Z : Session X Good cp T (S.tries δ ε₂ T * (δ T + ε₁ + ε₂)) :=
    { rebuild := S.rebuild
      close := fun ck tag inputs h x w hw hg hh hx L T1 hT D hD =>
        session_close hZ hV hS hw hg hh hx tag inputs hC L hT D hD
      len := fun ck tag h L => retryP_simAttempt_length hZ ck tag h _ L
      finalize := fun ck tag inputs h κ x ct z sel resp hx => by
        have : S.unblind (S.rebuild ck tag inputs κ x ct z sel) resp.y
            = fun i => S.delta z resp i * S.P.chi (κ + x i) := funext (unblind_rebuild resp)
        rw [finalize, accept_rebuild hx, this]; rfl }
  have Y : Shape G cp :=
    { real := real_cost hC G
      check := fun _ _ => checkKeyG_cl ..
      points := fun _ _ _ => points_cl ..
      finalize := fun _ _ => finalize_cl ..
      check_some := fun pk π L ck o ho e => checkKeyG_support hK ho e
      points_get := fun _ _ _ _ o ho i => points_support ho i }
  refine Close.of_le fun E => ?_
  have h := real_le_mid Z Y E env [] qS T [] [] S.noLogs hS' (hH.add (hS'.smul _)) (by simp) .nil
  rw [← mid_eq_ideal X Good G env, realClients, Pr_map, Pr_map]
  refine h.trans ?_
  have h1 := badPk_le hH hS' hF X Good G true hK hE
  have h2 := badH_mid_le hH hS' hF X Good G true hs le_rfl
  have h3 := (Pr_or ((midGame X Good G true env).run S.rom S.noLogs) (fun o => E o.1.1)
    (fun o => Bad Good G o.2)).trans (add_le_add le_rfl ((Pr_or _ _ _).trans (add_le_add h2 h1)))
  refine (add_le_add h3 le_rfl).trans (le_of_eq ?_)
  simp only [clientErr, T]; ring

end Sylvanite.Suite
