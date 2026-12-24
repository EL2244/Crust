import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Proof.Math.Final.ClientMain
import Sylvanite.Proof.Math.Final.TransferVia
/-!
The client theorems for a scheme whose queries are answered by programs `ι`, with bounds in one
count `T` of hash queries.
-/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak α : Type} {M : Model Q R}
  {ι : ∀ q, Comp Q R (R' q)} {S : Scheme Q' R' Leak} {X : S.ClientSim}

theorem batch_down (m b q s) : downA (M := M) ι (batch (Leak := Leak) m b q s) = batch m b q s := by
  cases q
  exacts [rfl, (downA_ite ..).trans rfl, rfl, rfl]

theorem withBatch_up {j : ∀ q, Comp Q' R' (R q)} (hj : ∀ q, (j q).subst ι = ask q) (lim m b)
    (A : M.Adv Batch (Batch.Ans Leak) α) :
    (S.lower ι).withBatch lim m b A = S.withBatch lim m b (upA ι j A) := by
  simp only [withBatch, ← withClients_down ι S, downA_map, downA_wrap, batch_down, downA_upA hj]

/-- The deviation core: `δ` for each error that the clients allow. -/
def ClosedDev (M : Model Q R) (ι : ∀ q, Comp Q R (R' q)) (S : Scheme Q' R' Leak) (X : S.ClientSim)
    (l s f : ℕ) (δ : ℝ≥0∞) (fd : ℕ → ℝ≥0∞) : Prop :=
  ∃ εd, S.DevCore X (M.via ι) εd ∧ ∀ n qH qL qS qF T, qH + l * qL + s * qS + f * qF + n ≤ T →
    εd n qH qL qS qF ≤ n * δ + fd T

theorem lim_cases {lim : ℕ∞} {qF n : ℕ} (h : min lim qF ≤ n) :
    (∃ m ≤ n, lim = m) ∨ (qF ≤ n ∧ (qF : ℕ∞) ≤ lim) := by
  rcases le_total lim qF with c | c
  · rw [min_eq_left c] at h
    induction lim using ENat.recTopCoe with
    | top => simp at h
    | coe m => exact .inl ⟨m, by exact_mod_cast h, rfl⟩
  · rw [min_eq_right c] at h
    exact .inr ⟨by exact_mod_cast h, c⟩

namespace Closed
variable {good l s f v ρ fs fk} (h : Closed M ι S X good l s f v ρ fs fk) {δ : ℝ≥0∞} {fd : ℕ → ℝ≥0∞}
  {qH qL qS qF T n : ℕ} {lim : ℕ∞}
include h

/-- The hypotheses in the form that the proofs below use. -/
theorem unpack : ∃ j : ∀ q, Comp Q' R' (R q), (∀ q, (j q).subst ι = ask q) ∧ (∀ q, (j q).QBound 1) ∧
    ∃ ok cL cB cF cV εs εk, ClientHyp S X (M.via ι) ok good cL cB cF cV εs εk ∧ S.nOut * cV ≤ v ∧
      cL ≤ l ∧ ∀ qH qL qS qF T, qH + 2 * l * qL + s * qS + f * qF ≤ T →
        εs (qH + cL * qL) qL qS qF ≤ qS * ρ + fs T ∧
        ClientHyp.key εk cL cB cF qH qL qS qF ≤ fk T := by
  obtain ⟨⟨j, a, b⟩, ok, cL, cB, cF, cV, εs, εk, c, h1, h2, h3, h4, hs, hk⟩ := h
  refine ⟨j, a, b, ok, cL, cB, cF, cV, εs, εk, c, h4, h1, fun qH qL qS qF T hT => ?_⟩
  have := Nat.mul_le_mul_right qL h1
  have := Nat.mul_le_mul_right qS h2
  have := Nat.mul_le_mul_right qF h3
  rw [mul_assoc] at hT
  exact ⟨hs _ _ _ _ _ (by omega), hk _ _ _ (by omega)⟩

omit h in
theorem envUp {j : ∀ q, Comp Q' R' (R q)} (hj : ∀ q, (j q).QBound 1) {A : Env M Leak α}
    (b : EnvBound A qH qL qS qF) : EnvBound (upA ι j A) qH qL qS qF :=
  ⟨b.hash.upA hj, b.load.upA, b.start.upA, b.finish.upA⟩

omit h in
theorem dev_le {εd : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ≥0∞} {cL m} (hd : ∀ n qH qL qS qF T,
    qH + l * qL + s * qS + f * qF + n ≤ T → εd n qH qL qS qF ≤ n * δ + fd T) (hl : cL ≤ l)
    (hm : m ≤ n) (hT : qH + 2 * l * qL + s * qS + f * qF + n ≤ T) :
    εd m (qH + cL * qL) qL qS qF ≤ n * δ + fd T := by
  have := Nat.mul_le_mul_right qL hl
  rw [mul_assoc] at hT
  exact (hd _ _ _ _ _ T (by omega)).trans (by gcongr)

theorem key {A : Env M Leak α} (b : EnvBound A qH qL qS qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF ≤ T) :
    (S.lower ι).keyAdv (fun pk r => (good pk r).subst ι) A ≤ fk T := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, -, k⟩ := h.unpack
  rw [keyAdv_up S e]
  exact (H.keyAdv_le (envUp c b)).trans (k _ _ _ _ _ hT).2

theorem sim {A : Env M Leak Bool} (b : EnvBound A qH qL qS qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF ≤ T) (lim) :
    (S.lower ι).simAdv (X.lower ι) false lim A ≤ qS * ρ + fs T + 2 * fk T := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, -, k⟩ := h.unpack
  rw [simAdv_up S e]
  obtain ⟨k1, k2⟩ := k _ _ _ _ _ hT
  exact (H.simAdv_le (envUp c b) lim).trans (by gcongr)

theorem priv {A : M.Adv (Cli Sides) (Cli.Ans Leak) Bool} (hH : Model.Hashes A qH)
    (hL : Calls A Cli.wLoad qL) (hS : Calls A Cli.wStart qS) (hF : Calls A Cli.wFinish qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF ≤ T) :
    (S.lower ι).privAdv A ≤ 2 * (qS * ρ + fs T) + 2 * fk T := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, -, k⟩ := h.unpack
  rw [privAdv_up S e]
  obtain ⟨k1, k2⟩ := k _ _ _ _ _ hT
  exact (H.privAdv_le (hH.upA c) hL.upA hS.upA hF.upA).trans (by gcongr)

variable (d : ClosedDev M ι S X l s f δ fd) (hn : min lim qF ≤ n)
include d hn

theorem exact {A : Env M Leak Bool} (b : EnvBound A qH qL qS qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF + n ≤ T) :
    (S.lower ι).simAdv (X.lower ι) true lim A ≤ n * δ + fd T + (qS * ρ + fs T) + 2 * fk T := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, hl, k⟩ := h.unpack
  obtain ⟨εd, d, hd⟩ := d
  obtain ⟨k1, k2⟩ := k qH qL qS qF T (by omega)
  obtain ⟨m, hm, r⟩ : ∃ m ≤ n, (S.lower ι).simAdv (X.lower ι) true lim A =
      (S.lower ι).simAdv (X.lower ι) true m A :=
    (lim_cases hn).elim (fun ⟨m, a, r⟩ => ⟨m, a, r ▸ rfl⟩) fun ⟨a, r⟩ =>
      ⟨qF, a, simAdv_top _ _ _ b.finish r⟩
  have k3 := dev_le hd hl hm hT
  rw [r, simAdv_up S e]
  exact (H.simAdv_exact_le (envUp c b) d m).trans (by gcongr)

theorem verif {A : Env M Leak α} (b : EnvBound A qH qL qS qF)
    (hT : qH + 2 * l * qL + s * qS + (f + v) * qF + n ≤ T) :
    (S.lower ι).uniqAdv lim A ≤ n * δ + fd T + (qS * ρ + fs T) + fk T ∧
    (S.lower ι).verifAdv lim A ≤ n * δ + fd T + (qS * ρ + fs T) + fk T := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, hv, hl, k⟩ := h.unpack
  obtain ⟨εd, d, hd⟩ := d
  have := Nat.mul_le_mul_right qF hv
  rw [add_mul] at hT
  obtain ⟨k1, k2⟩ := k (qH + S.nOut * cV * qF) qL qS qF T (by omega)
  obtain ⟨m, hm, r, r'⟩ : ∃ m ≤ n, (S.lower ι).uniqAdv lim A = (S.lower ι).uniqAdv m A ∧
      (S.lower ι).verifAdv lim A = (S.lower ι).verifAdv m A :=
    (lim_cases hn).elim (fun ⟨m, a, r⟩ => ⟨m, a, r ▸ ⟨rfl, rfl⟩⟩) fun ⟨a, r⟩ =>
      ⟨qF, a, uniqAdv_top _ b.finish r, verifAdv_top _ b.finish r⟩
  have k3 := dev_le (s := s) (f := f) (qH := qH + S.nOut * cV * qF) (qL := qL) (qS := qS) (qF := qF) (T := T) hd hl hm
    (by omega)
  rw [r, r', uniqAdv_up S e, verifAdv_up S e]
  exact ⟨(H.uniqAdv_le (envUp c b) d m).trans (by gcongr),
    (H.verifAdv_le (envUp c b) d m).trans (by gcongr)⟩

omit h d in
theorem batch_lim {A : M.Adv Batch (Batch.Ans Leak) α} (hH : Model.Hashes A qH)
    (hL : Calls A Batch.wLoad qL) (hS : Calls A Batch.wStart qS) (hF : Calls A Batch.wFinish qF) :
    ∃ m ≤ n, ∀ k b, b < k → (S.lower ι).withBatch lim k b A = (S.lower ι).withBatch m k b A :=
  (lim_cases hn).elim (fun ⟨m, a, r⟩ => ⟨m, a, fun _ _ _ => r ▸ rfl⟩) fun ⟨a, r⟩ =>
    ⟨qF, a, fun _ _ _ => withClients_top _ (envBound_batch _ _ hH hL hS hF).finish r⟩

theorem batch_close {A : M.Adv Batch (Batch.Ans Leak) α} (hH : Model.Hashes A qH)
    (hL : Calls A Batch.wLoad qL) (hS : Calls A Batch.wStart qS) (hF : Calls A Batch.wFinish qF)
    (hT : qH + 2 * l * qL + s * qS + f * qF + n ≤ T) {k b b'} (hb : b < k) (hb' : b' < k) :
    Close (n * δ + fd T + 2 * (qS * ρ + fs T) + 2 * fk T) ((S.lower ι).withBatch lim k b A)
      ((S.lower ι).withBatch lim k b' A) := by
  obtain ⟨j, e, c, ok, cL, cB, cF, cV, εs, εk, H, -, hl, k'⟩ := h.unpack
  obtain ⟨εd, d, hd⟩ := d
  obtain ⟨k1, k2⟩ := k' qH qL qS qF T (by omega)
  obtain ⟨m, hm, r⟩ := batch_lim (ι := ι) (S := S) hn hH hL hS hF
  have k3 := dev_le hd hl hm hT
  rw [r _ _ hb, r _ _ hb', withBatch_up e, withBatch_up e]
  exact (H.batch_close (hH.upA c) hL.upA hS.upA hF.upA d m hb hb').mono (by gcongr)

end Closed
end Sylvanite.Final.Scheme
