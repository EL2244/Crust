import RobustTools.Statement.Accounts
import RobustTools.Statement.Certificates
import RobustTools.Proof.Keys
/-! Affine forms on points, true answers, the verdict on an account and the end of a dispute on a key. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)

/-- A linear map keeps points on polynomials. -/
theorem lies_linear {H J K : Type} [CommRing K] {π : Points H K} {M : Set H} {d : ℕ} (m : (J → K) →ₗ[K] K) {v : H → J → K}
    (h : ∀ i, Lies π M d (v · i)) : Lies π M d fun l => m (v l) := by
  choose g hg hv using h
  refine ⟨∑ n ∈ range (d + 1), monomial n (m fun i => (g i).coeff n), natDegree_sum_le_of_forall_le _ _ fun n hn =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.1 hn)), fun l hl => ?_⟩
  have e : v l = ∑ n ∈ range (d + 1), π.x l ^ n • fun i => (g i).coeff n := funext fun i => by
    rw [← (show _ = v l i from hv i l hl), eval_eq_sum_range' (Nat.lt_succ_of_le (hg i)), Finset.sum_apply]
    exact sum_congr rfl fun n _ => mul_comm _ _
  show _ = m (v l)
  rw [eval_finsetSum, e, map_sum]
  exact sum_congr rfl fun n _ => by rw [eval_monomial, map_smul, smul_eq_mul, mul_comm]

theorem affineLies : AffineLies := fun _ _ _ _ _ _ _ _ _ _ h ⟨a, ha, m, e⟩ fit =>
  ((fit.1 a ha).add (lies_linear m fit.2)).congr fun l _ => (e (h l).1 (h l).2).symm

theorem joinedRows : JoinedRows := fun V K B _ _ _ _ θ h r => by
  refine ⟨fun e => funext (Fintype.linearIndependent_iff.1 h r ?_), fun e => by simp [e]⟩
  rw [← e]
  exact sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]

/-- A veil is zero at the point of its prover. -/
theorem veil_self {H K : Type} [Fintype H] [CommRing K] (π : Points H K) {f : ℕ} (a : K) (j : H) (p : Sets H f → K) :
    veil π a j p j = 0 := point_only_zero π a (fun _ hU => mem_holding.1 hU (mem_singleton_self j)) p

theorem lies_veil {H K : Type} [Fintype H] [CommRing K] (π : Points H K) {f : ℕ} (a : K) (j : H) (p : Sets H f → K) (M : Set H) :
    Lies π M f (veil π a j p) := lies_point π a M _

theorem trueAnswers : TrueAnswers := fun H _ f G c π a M Δ h j p hΔ fit => by
  have := (affineLies _ _ _ _ π _ M f Δ h hΔ fit).add (lies_veil π a j p M)
  exact ⟨this, fun hj => (this.sharesAt hj).congr (fun _ _ => rfl) (by rw [veil_self, add_zero])⟩

theorem verdict : Verdict := fun H K _ _ π f C a v y z hC ⟨g₀, h1, h2, h3⟩ hz => by
  refine ⟨fun T g hT hg fit => ?_, fun hN => ⟨by rw [card_compl]; omega, g₀, h1, fun l hl => ?_⟩⟩
  · obtain rfl := fitTrue H K π f C T g g₀ hC hT hg h1 fun l hl => by
      rw [fit l (mem_sdiff.1 hl).1, hz l (mem_sdiff.1 hl).2, h3 l trivial]
    exact ⟨h2, fun l ne => by_contra fun k => ne ((h3 l trivial).trans (hz l k).symm)⟩
  · rw [h3 l trivial, hz l (mem_compl.1 hl)]

theorem keyDispute : KeyDispute := fun N f J ω d claim y T g hC ok hm hy hT hg fit => by
  have true (m) (h : m ∈ J.members d \ J.corrupt) : J.read d (g.eval J.slot) = claim m := by
    obtain ⟨v, ⟨g₀, h1, h2, h3⟩, hk⟩ := ok.2 d
    obtain rfl := fit_eq (J.pts _) hC hT hg h1 fun l hl hl' => by rw [fit l hl, hy l hl', h3 l (mem_compl.2 hl')]
    rw [hm m h, hk m h, h2]
  have named {l} (hl : l ∈ J.members d) (ne : J.read d (g.eval J.slot) ≠ claim l) : l ∈ J.corrupt :=
    by_contra fun k => ne (true l (mem_sdiff.2 ⟨hl, k⟩))
  refine ⟨true, fun m a m' a' ne => ?_⟩
  by_cases k : J.read d (g.eval J.slot) = claim m
  · exact ⟨m', by simp, fun e => ne (k.symm.trans e), named a' fun e => ne (k.symm.trans e)⟩
  · exact ⟨m, by simp, k, named a k⟩

end RobustTools.Proof
