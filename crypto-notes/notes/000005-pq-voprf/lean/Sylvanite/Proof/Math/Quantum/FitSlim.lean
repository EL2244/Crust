import Sylvanite.Proof.Math.Quantum.Fit
import Sylvanite.Proof.Math.Final.Slim
/-! Watched sessions cost no term for key soundness. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim}
  {M : Model Q R} {bad : Bytes → Comp Q R Bool} {α : Type} {ok : (∀ q, R q) → Prop}
  {cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN : ℕ} {A : M.Adv Srv (Srv.Ans Leak) α}

theorem real_fit_fresh {ε} (hM : M.Pointwise ok)
    (hb : ∀ H, ok H → ∀ k, S.Generated H k → Gives H (bad k.2) false) (hs : S.FitCore X M bad ε)
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (h : SrvBound A qH qK qU qE qF qV qS qN) :
    Close (ε (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV))) qS qS
      (qS + qN)) (S.fresh.real A) ((S.fresh.simulated { X with } false).real A) := by
  have e : (S.fresh.simulated { X with } false).clients ⊤ = (S.simulated X false).clients ⊤ := by
    refine Eq.trans ?_ (clients_derive (S.simulated X false) (fun _ _ => Comp.coin S.seed) ⊤)
    congr 1; simp only [simulated]; congr 1
    funext ⟨a, st⟩ r; congr 1; funext ⟨⟨l, d⟩, st⟩; cases d <;> rfl
  rw [real_asEnv, simulated_asEnv]
  unfold withClients
  rw [e, show S.fresh.clients ⊤ = S.clients ⊤ from clients_derive ..]
  exact hs _ _ _ _ _ (asEnv_bound hC.fresh h) (asEnv_short A)
    (fits_asEnv (S := S.fresh) hM (fun _ _ => S.fresh_derives) hb A)

/-- The real game is close to the fresh game against the slimmed adversary, with the simulation error of `FitCore`. -/
theorem real_slim_fit {L : S.Last} {E : S.Echo X} {εk εs εs' εz}
    (hh : SlimHyp L E M ok εk εs εz cKey cLoad cBlind cEval cFin cVal)
    (hb : ∀ H, ok H → ∀ k, S.Generated H k → Gives H (bad k.2) false) (hs : S.FitCore X M bad εs')
    (h : SrvBound A qH qK qU qE qF qV qS qN) :
    Close (S.slimErr εk εs' εz cKey cLoad cBlind cEval cFin cVal qH qK qU qE qF qV qS qN)
      (S.real A) (S.fresh.real (S.slim L X E qK A)) :=
  ((hh.kdf A _ _ h.hash h.key).trans (real_fit_fresh hh.avg hb hs hh.costs h)).trans
    (simulated_slim hh.avg hh.laws hh.costs hh.zero h)

end Sylvanite.Final.Scheme
