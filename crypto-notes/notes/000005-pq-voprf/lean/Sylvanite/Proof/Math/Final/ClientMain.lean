import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Proof.Math.Final.ClientVerif
import Sylvanite.Proof.Math.Final.ClientKey
import Sylvanite.Proof.Math.Final.ClientLim
import Sylvanite.Proof.Math.Final.ClientOnce
import Sylvanite.Proof.Math.Final.ClientBatch
/-! The client games, from the cores of simulation, deviation and key binding. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
variable {Q : Type} {R : Q → Type} {Leak : Type} {α : Type}

namespace ClientHyp
variable {S : Scheme Q R Leak} {X : S.ClientSim} {M : Model Q R} {ok good cL cB cF cV εs εk}
  (h : ClientHyp S X M ok good cL cB cF cV εs εk) {εd : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ≥0∞}
  {qH qL qS qF : ℕ}

/-- The cost of key binding: `εk` at the hash queries of the adversary and the clients, and at `qL`. -/
abbrev key (εk : ℕ → ℕ → ℝ≥0∞) (cL cB cF qH qL qS qF : ℕ) : ℝ≥0∞ :=
  εk (qH + cL * qL + cB * qS + cF * qF) qL

include h
section
variable {A : Env M Leak α} (b : EnvBound A qH qL qS qF)
include b

theorem real_canon (lim) : Close (key εk cL cB cF qH qL qS qF) (S.withClients lim A)
    (S.withCanon lim A) :=
  (close_canon h.avg (fun H o => (h.keys H o).load) good lim A).mono
    (S.keyBad_le h.avg (fun H o => (h.keys H o).load) S.blind S.finalize h.costs h.keyCore lim b)

theorem sim_canon (e lim) : Close (key εk cL cB cF qH qL qS qF)
    ((S.simulated X e).withClients lim A) ((S.simulated X e).withCanon lim A) :=
  have l := fun H o => (h.keys H o).load
  (close_canon (S := S.simulated X e) h.avg
    (fun H o => ⟨(l H o).1, (l H o).2, (l H o).3, (l H o).4, (l H o).5⟩) good lim A).mono
    (S.keyBad_le h.avg l _ _ (h.costsX e) h.keyCore lim b)

theorem canon_sim (lim) : Close (εs (qH + cL * qL) qL qS qF) (S.withCanon lim A)
    ((S.simulated X false).withCanon lim A) := by
  rw [withCanon_eq h.avg, withCanon_eq h.avg, withClients_limit, withClients_limit _ lim]
  exact h.simCore _ _ _ _ _
    ((envBound_limit ((S.envBound_unshort b h.costs.stored _).map _) _ _).map _)
    ((short_limit ((S.short_unshort A _).map _) _ _).map _)

theorem canon_dev (d : S.DevCore X M εd) (lim : ℕ) : Close (εd lim (qH + cL * qL) qL qS qF)
    ((S.simulated X false).withCanon lim A) ((S.simulated X true).withCanon lim A) := by
  rw [withCanon_eq h.avg, withCanon_eq h.avg]
  exact (S.dev_close X h.avg lim _).mono
    (d _ lim _ _ _ _ ((S.envBound_unshort b h.costs.stored _).map _))

/-- Real clients against simulated clients with one key per reference. -/
theorem close_sim (lim) : Close (key εk cL cB cF qH qL qS qF + εs (qH + cL * qL) qL qS qF)
    (S.withClients lim A) ((S.simulated X false).withCanon lim A) :=
  (h.real_canon b lim).trans (h.canon_sim b lim)

theorem close_exact (d : S.DevCore X M εd) (lim : ℕ) : Close (key εk cL cB cF qH qL qS qF +
    εs (qH + cL * qL) qL qS qF + εd lim (qH + cL * qL) qL qS qF)
    (S.withClients lim A) ((S.simulated X true).withCanon lim A) :=
  (h.close_sim b lim).trans (h.canon_dev b d lim)

/-- **Simulation**, for any output. -/
theorem sim_close (lim) : Close (εs (qH + cL * qL) qL qS qF + 2 * key εk cL cB cF qH qL qS qF)
    (S.withClients lim A) ((S.simulated X false).withClients lim A) :=
  ((h.close_sim b lim).trans (h.sim_canon b false lim).symm).mono (le_of_eq (by ring))

theorem exact_close (d : S.DevCore X M εd) (lim : ℕ) : Close (εd lim (qH + cL * qL) qL qS qF +
    εs (qH + cL * qL) qL qS qF + 2 * key εk cL cB cF qH qL qS qF)
    (S.withClients lim A) ((S.simulated X true).withClients lim A) :=
  ((h.close_exact b d lim).trans (h.sim_canon b true lim).symm).mono (le_of_eq (by ring))

theorem keyAdv_le : S.keyAdv good A ≤ key εk cL cB cF qH qL qS qF :=
  S.keyAdv_le h.avg (fun H o => (h.keys H o).load) h.costs h.keyCore b

/-- **Verifiability.** The test of the outputs counts as `nOut * cV` hash queries per Finalize. -/
theorem verifAdv_le (d : S.DevCore X M εd) (lim : ℕ) : S.verifAdv lim A ≤
    εd lim (qH + S.nOut * cV * qF + cL * qL) qL qS qF + εs (qH + S.nOut * cV * qF + cL * qL) qL qS qF
      + key εk cL cB cF (qH + S.nOut * cV * qF) qL qS qF := by
  have := (h.close_exact (S.envBound_flag b h.fn) d lim (· = true)).1
  rw [pr_true_eq, pr_true_eq, flag_canon h.avg h.keys h.sim, zero_add] at this
  exact (verifAdv_le_flag h.avg h.keys lim A).trans (this.trans_eq (by ring))

/-- **Uniqueness.** -/
theorem uniqAdv_le (d : S.DevCore X M εd) (lim : ℕ) : S.uniqAdv lim A ≤
    εd lim (qH + S.nOut * cV * qF + cL * qL) qL qS qF + εs (qH + S.nOut * cV * qF + cL * qL) qL qS qF
      + key εk cL cB cF (qH + S.nOut * cV * qF) qL qS qF :=
  (uniqAdv_le_verif h.avg h.keys lim A).trans (h.verifAdv_le b d lim)
end

theorem simAdv_le {A : Env M Leak Bool} (b : EnvBound A qH qL qS qF) (lim) :
    S.simAdv X false lim A ≤ εs (qH + cL * qL) qL qS qF + 2 * key εk cL cB cF qH qL qS qF :=
  adv_le_of_close (h.sim_close b lim)

theorem simAdv_exact_le {A : Env M Leak Bool} (b : EnvBound A qH qL qS qF) (d : S.DevCore X M εd)
    (lim : ℕ) : S.simAdv X true lim A ≤ εd lim (qH + cL * qL) qL qS qF +
      εs (qH + cL * qL) qL qS qF + 2 * key εk cL cB cF qH qL qS qF :=
  adv_le_of_close (h.exact_close b d lim)

/-- **Request privacy.** -/
theorem privAdv_le {A : M.Adv (Cli Sides) (Cli.Ans Leak) Bool} (hH : Hashes A qH)
    (hL : Calls A Cli.wLoad qL) (hS : Calls A Cli.wStart qS) (hF : Calls A Cli.wFinish qF) :
    S.privAdv A ≤ 2 * εs (qH + cL * qL) qL qS qF + 2 * key εk cL cB cF qH qL qS qF := by
  have c := fun b => h.close_sim ((envBound_leftRight hH hL hS hF b []).map Prod.fst) ⊤
  have e := priv_canon (e := false) (lim := ⊤) h.avg (fun H o => (h.sim H o).1) A
  exact adv_le_of_close (((e ▸ c false).trans (c true).symm).mono (le_of_eq (by ring)))

/-- Two environments that the exact simulation cannot tell apart. -/
theorem close_of_exact {A A' : Env M Leak α} (b : EnvBound A qH qL qS qF)
    (b' : EnvBound A' qH qL qS qF) (d : S.DevCore X M εd) (lim : ℕ)
    (e : canonSt X.marked true lim A = canonSt X.marked true lim A') :
    Close (εd lim (qH + cL * qL) qL qS qF + 2 * εs (qH + cL * qL) qL qS qF
      + 2 * key εk cL cB cF qH qL qS qF) (S.withClients lim A) (S.withClients lim A') :=
  (((h.close_sim b lim).trans ((close_once h.avg lim e).mono
    (d _ lim _ _ _ _ ((S.envBound_unshort b h.costs.stored _).map _)))).trans
    (h.close_sim b' lim).symm).mono (le_of_eq (by ring))

section
variable {A : M.Adv Batch (Batch.Ans Leak) α} (hH : Hashes A qH) (hL : Calls A Batch.wLoad qL)
  (hS : Calls A Batch.wStart qS) (hF : Calls A Batch.wFinish qF) (d : S.DevCore X M εd) (lim : ℕ)
include hH hL hS hF d

theorem batch_close {m b b'} (hb : b < m) (hb' : b' < m) :
    Close (εd lim (qH + cL * qL) qL qS qF + 2 * εs (qH + cL * qL) qL qS qF
      + 2 * key εk cL cB cF qH qL qS qF) (S.withBatch lim m b A) (S.withBatch lim m b' A) :=
  h.close_of_exact (envBound_batch _ _ hH hL hS hF) (envBound_batch _ _ hH hL hS hF) d lim
    (batch_canonSt h.avg (fun H o => (h.sim H o).1.marked) hb hb' A)
end

end ClientHyp
end Sylvanite.Final.Scheme
