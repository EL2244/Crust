import Gyre.Reshare.Proof.Delivers
import Gyre.Reshare.Proof.PickTrue
/-! # A fit resharing delivers among false givers -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party View Members Statement Coins Suite)
open scoped ENNReal
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- If the vectors of the honest givers in `J` lie on the polynomials `Q`, the newcomer stores their values at 0. -/
theorem receive_among {old : Name p} {new r M V j} {J : Finset (Party p)} (ok : (⟨.reshare old new, r⟩ : Task p).Ok) (fit : old.com.Fit)
    (hj : j ∈ new.members \ p.C) (hJ : J ⊆ old.com.members) (many : 2 * old.com.f + 1 ≤ #(J \ p.C))
    (hs : ∀ i ∈ J \ p.C, (i, ((⟨.reshare old new, r⟩ : Task p), M), Statement.shares V []) ∈ s.said) {Q : Fin (5 * 256) → Fq[X]}
    (deg : ∀ k, (Q k).natDegree ≤ old.com.f) (on : ∀ i ∈ J \ p.C, ∀ k : Fin (5 * 256),
      (slice (node Γ H E ω s (⟨.reshare old new, r⟩, M) i V).1.sent j).getD k 0 = (Q k).eval (old.com.point i)) (v) :
    hostPlain Γ H E ω (.receive j (⟨.reshare old new, r⟩, M) V J v) (s, ()) =
      pure ([1], { s with disk := s.disk ++ [(j, .moved old new r M V, fun k => (Q k).eval 0)] }, ()) := by
  simp only [hostPlain, answer]
  rw [if_pos ⟨(mem_sdiff.1 hj).2, (mem_sdiff.1 hj).1, ok, hJ, fun i hi => (Classical.em _).imp_right fun c => hs i (mem_sdiff.2 ⟨hi, c⟩)⟩,
    pick_true (c := old.com) ok.1 hJ sdiff_subset many ((card_le_card fun i hi => ?_).trans fit) deg fun i hi k => by
      rw [if_neg (mem_sdiff.1 hi).2]; exact on i hi k]
  · rfl
  · obtain ⟨a, b⟩ := mem_sdiff.1 hi
    exact mem_inter.2 ⟨by by_contra c; exact b (mem_sdiff.2 ⟨a, c⟩), hJ a⟩

theorem deliversAmong (G : Γ.Good) : DeliversAmong Γ := by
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
  rintro ⟨old, new, r, M, V, j, ok, fit, hj, h⟩
  by_contra hL
  let S : Finset (Party p) := {i | (i, ((⟨.reshare old new, r⟩ : Task p), M), Statement.shares V []) ∈ y.2.1.said}
  have sub {J : Finset (Party p)} (hs : ∀ i ∈ J, (i, ((⟨.reshare old new, r⟩ : Task p), M), Statement.shares V []) ∈ y.2.1.said) : J ⊆ S :=
    fun i hi => mem_filter.2 ⟨mem_univ _, hs i hi⟩
  rcases S.eq_empty_or_nonempty with e | ne
  · exact h ⟨0, fun J _ many hs => absurd ((card_le_card (sub hs)).trans_eq (by rw [e, card_empty])) (by omega)⟩
  obtain ⟨-, P, hP⟩ := ((reaches p Γ G H E ω).2 _ (real_reached 𝒜 ω y hy)).fitting G hL fit ne (fun i hi => (mem_filter.1 hi).2) j
  refine h ⟨_, fun J hJ many hs => receive_among ok fit.com hj hJ many hs (Q := fun k => (P k).poly)
    (fun k => old.com.natDegree_of_cut (hP k).1) fun i hi k => ?_⟩
  rw [old.com.eval_poly, (hP k).2 i (sub hs hi), if_neg (mem_sdiff.1 hi).2]
end Gyre.Reshare
