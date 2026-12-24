import Gyre.Reshare.Delivers
import Gyre.Reshare.Proof.KeyIs
/-! # A fit resharing delivers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header)
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- The shares that honest members of a fit committee send to a newcomer lie on polynomials of the committee's degree. -/
theorem Basic.fitting (G : Γ.Good) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {old new r M V} {J : Finset (Party p)} (fit : old.Fit)
    (hJ : J.Nonempty) (hs : ∀ i ∈ J, (i, ((⟨.reshare old new, r⟩ : Task p), M), Statement.shares V []) ∈ s.said) (j : Party p) :
    J ⊆ old.com.members ∧ ∃ P, Fitting Γ H E ω s (⟨.reshare old new, r⟩, M) old j V J (fun _ => []) P := by
  set sid : Sid p := (⟨.reshare old new, r⟩, M)
  obtain ⟨i₀, hi₀⟩ := hJ
  obtain ⟨x₀, D, h, hx₀, ⟨U, hU⟩, rfl, hn, -⟩ := B.giver (hs i₀ hi₀)
  have hsh : sharing Γ H E ω sid [.dealt D h, .echoed, .echoed] =
      (.tell ((List.finRange p.N).flatMap (gift new (keyPoly Γ H E ω old) (tapePoly ω sid D h))) .stop, true) := by
    simp only [sharing, sid, Task.name, Option.elim]
    exact tell_run _ _ old hn
  obtain ⟨v₀, hv₀⟩ := B.holds' hx₀ (show old ∈ sid.1.name from rfl)
  have hK := (B.key_spec G hL (stored_mem hv₀) fit).1 ω
  have hpass := B.passed hL (sid := sid) fit.com hx₀ (V := [.echoed, .echoed] ++ U) (by rw [← hU]; rfl)
  have ok : old.com.Ok := (B.listed hx₀).1.1
  have deg (k : Fin (5 * 256)) : (keyPoly Γ H E ω old k +
      ∑ e ∈ range new.f, new.point j ^ (e + 1) • tapePoly ω sid D h (1280 * e + k)).natDegree ≤ old.com.f :=
    (natDegree_add_le _ _).trans (max_le (hK k) (natDegree_sum_le_of_forall_le _ _ fun e _ =>
      (natDegree_smul_le _ _).trans (tapePoly_at ω hpass _).1))
  refine ⟨fun i hi => ?_, _, fun k => ⟨(coeff_spec ok (deg k)).1, fun i hi => ?_⟩⟩
  · obtain ⟨x, -, -, hx, -⟩ := B.giver (hs i hi)
    exact (B.listed hx).2.2.2.2
  · obtain ⟨x, D', h', hx, hV, -⟩ := B.giver (hs i hi)
    rw [if_neg (B.listed hx).2.2.2.1, (B.onPoly G hL (sid := sid) fit hx (V := [.dealt D h, .echoed, .echoed]) (by simp)
      (head_of_prefix hV (by simp))).1, hsh, (coeff_spec ok (deg k)).2]
    exact (slice_gift new _ _ _ j k).symm

theorem delivers (G : Γ.Good) : Delivers Γ := by
  intro p H E 𝒜 qG a hb
  refine le_trans ?_ (luckBound p Γ H E 𝒜 qG a hb)
  refine Env.closed.pr_le_ofReal (Env.pr_nonneg _ _) ?_
  have luck_eq : ENNReal.ofReal (luckChance Γ H E 𝒜) =
      mean (unif (Coins p)) fun ω => mean (Env.closed.law (real Γ H E 𝒜 ω)) fun y => Common.ind (Lucky Γ H E ω y.2.1) := by
    rw [luckChance, Env.ofReal_pr, Env.law_sample_seq, ← mean_ind_true, mean_bind]
    simp only [Env.law_map, mean_map]
  rw [luck_eq, ← mean_ind_true]
  refine (congrArg (mean · Common.ind) (Env.closed.law_sample_seq _ _)).trans_le ?_
  rw [mean_bind]
  refine mean_mono _ fun ω _ => ?_
  refine (congrArg (mean · Common.ind) (Engine.closed_law_bind (real Γ H E 𝒜 ω) _)).trans_le ?_
  rw [mean_bind]
  refine mean_mono _ fun y hy => ?_
  refine ((congrArg (mean · Common.ind) (Env.closed.law_pure _)).trans (mean_pure _ _)).trans_le (ind_mono ?_)
  rintro ⟨old, new, r, M, V, J, j, ok, fit, hc, hs, hj, h⟩
  by_contra hL
  obtain ⟨hJ, hP⟩ := ((reaches p Γ G H E ω).2 _ (real_reached 𝒜 ω y hy)).fitting G hL fit (card_pos.1 (by omega)) hs j
  refine h ⟨fun k => epsilon (Fitting Γ H E ω y.2.1 (⟨.reshare old new, r⟩, M) old j V J fun _ => []) k 0, ?_⟩
  simp only [answer]
  rw [if_pos ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1, ok, hJ, fun i hi => .inr (hs i hi)⟩, pick_self hc hP]
  rfl
end Gyre.Reshare
