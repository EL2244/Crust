import Gyre.Reshare.Proof.Points
import Gyre.Engine.Proof.Deal
/-! # The degree test of a dealing is sound -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
variable {p : Setup}

/-- The top coefficient of the interpolant on `J`. -/
def syndrome (c : Committee p) (J : Finset (Party p)) : (Party p → Fq) →ₗ[Fq] Fq :=
  lcoeff Fq (c.f + 1) ∘ₗ Lagrange.interpolate J c.point
theorem syndrome_eq_zero_iff {c : Committee p} (hc : c.Ok) {J : Finset (Party p)} (hs : J ⊆ c.members) (hJ : #J = c.f + 2)
    (y : Party p → Fq) : syndrome c J y = 0 ↔ ∃ P : Fq[X], P.natDegree ≤ c.f ∧ ∀ j ∈ J, P.eval (c.point j) = y j := by
  have hinj := hc.inj hs
  have hdeg := Lagrange.degree_interpolate_lt y hinj
  constructor
  · intro h
    refine ⟨_, ?_, fun j hj => Lagrange.eval_interpolate_at_node y hinj hj⟩
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn'
    · exact h
    · exact coeff_eq_zero_of_degree_lt (hdeg.trans_le (by rw [hJ]; exact_mod_cast hn'))
  · rintro ⟨P, hP, hy⟩
    have : P = Lagrange.interpolate J c.point y :=
      Lagrange.eq_interpolate_of_eval_eq y hinj (degree_le_natDegree.trans_lt (by rw [hJ]; exact_mod_cast by omega)) hy
    show (Lagrange.interpolate J c.point y).coeff (c.f + 1) = 0
    rw [← this]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
theorem total_syndrome {c : Committee p} (hc : c.Ok) {J : Finset (Party p)} (hs : J ⊆ c.members) (hJ : #J = c.f + 2)
    (v : Party p → Rows p Fq) (γ : Ext Fq) (σ : Fin (p.f + 1) → Ext Fq) (hσ : c.cut σ = σ)
    (h : ∀ j ∈ J, ∑ e, c.point j ^ e.val • σ e = total γ (v j)) : total γ (fun t => syndrome c J fun j => v j t) = 0 := by
  funext k
  have h0 : syndrome c J (fun j => total γ (v j) k) = 0 := by
    refine (syndrome_eq_zero_iff hc hs hJ _).2 ⟨Engine.Poly.poly fun e => σ e k, c.natDegree_of_cut ?_, fun j hj => ?_⟩
    · funext e; have := congrFun (congrFun hσ e) k
      simp only [Committee.cut] at this ⊢
      split <;> simp_all
    · rw [← h j hj, c.eval_poly]; simp [Committee.at, mul_comm]
  have hn : ∀ x, nth (fun t => syndrome c J fun j => v j t) x = syndrome c J fun j => nth (v j) x := fun x => by
    unfold nth; split_ifs
    · rfl
    · exact (map_zero _).symm
  have e : (fun j => total γ (v j) k) = (fun j => nth (v j) (p.rows + k)) + ∑ t ∈ range p.rows, γ.pow (t + 1) k • fun j => nth (v j) t := by
    funext j; simp [total, Ext.read, mul_comm]
  rw [e, map_add, map_sum] at h0
  simpa [total, Ext.read, hn, mul_comm] using h0
theorem choose_le_min (n : ℕ) {f F : ℕ} (h : f ≤ F) : n.choose (f + 2) ≤ n.choose (min (F + 2) (n / 2)) := by
  rcases le_total (F + 2) (n / 2) with h1 | h1
  · rw [min_eq_left h1]
    induction F, h using Nat.le_induction with
    | base => rfl
    | succ F _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  · rw [min_eq_right h1]; exact Nat.choose_le_middle _ _
theorem ncard_badDeal (sid : Sid p) (v : Party p → Rows p Fq) : (badDeal sid v).ncard ≤ p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows := by
  by_cases hc : sid.1.com.Ok
  swap
  · have : badDeal sid v = ∅ := by ext γ; simp [badDeal, hc]
    simp [this]
  let syn (J : Finset (Party p)) : Rows p Fq := fun t => syndrome sid.1.com J fun j => v j t
  choose T hT hm using Engine.exists_total_zero (p := p)
  have hsub : badDeal sid v ⊆ ((sid.1.com.members.powersetCard (sid.1.com.f + 2)).biUnion fun J => T (syn J) : Finset (Ext Fq)) := by
    rintro γ ⟨-, J, hin, hJ, hno, σ, hcut, hσ⟩
    have hne : syn J ≠ 0 := fun h0 => hno fun t => (syndrome_eq_zero_iff hc hin hJ _).1 (congrFun h0 t)
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe]
    exact ⟨J, mem_powersetCard.2 ⟨hin, hJ⟩, hm _ hne γ (total_syndrome hc hin hJ v γ σ hcut hσ)⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_biUnion_le_card_mul _ _ p.rows fun J _ => hT _).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_choose _ hc.1).trans (choose_le_min _ hc.2.2.2.1))
/-- If every `f + 2` points of a set fit a polynomial of degree `f`, then all of them fit one. -/
theorem fits_of_subsets {c : Committee p} (hc : c.Ok) (J₀ : Finset (Party p)) (hs : J₀ ⊆ c.members) (y : Party p → Fq)
    (h : ∀ J ⊆ J₀, #J = c.f + 2 → ∃ P : Fq[X], P.natDegree ≤ c.f ∧ ∀ j ∈ J, P.eval (c.point j) = y j) :
    ∃ P : Fq[X], P.natDegree ≤ c.f ∧ ∀ j ∈ J₀, P.eval (c.point j) = y j := by
  have low : ∀ B ⊆ J₀, #B ≤ c.f + 1 → (Lagrange.interpolate B c.point y).natDegree ≤ c.f := fun B hB' hB => by
    have := Lagrange.degree_interpolate_lt y (s := B) (hc.inj (hB'.trans hs))
    by_cases h0 : Lagrange.interpolate B c.point y = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).2 this; omega
  by_cases hn : #J₀ ≤ c.f + 1
  · exact ⟨_, low J₀ subset_rfl hn, fun j hj => Lagrange.eval_interpolate_at_node y (hc.inj hs) hj⟩
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (s := J₀) (n := c.f + 1) (by omega)
  refine ⟨_, low B hB hcard.le, fun j hj => ?_⟩
  by_cases hjB : j ∈ B
  · exact Lagrange.eval_interpolate_at_node y (hc.inj (hB.trans hs)) hjB
  obtain ⟨P, hP, hy⟩ := h (insert j B) (insert_subset hj hB) (by rw [card_insert_of_notMem hjB, hcard])
  have : P = Lagrange.interpolate B c.point y := Lagrange.eq_interpolate_of_eval_eq y (hc.inj (hB.trans hs))
    (degree_le_natDegree.trans_lt (by rw [hcard]; exact_mod_cast by omega)) fun i hi => hy i (mem_insert_of_mem hi)
  rw [← this]; exact hy j (mem_insert_self _ _)
/-- If some polynomial of the committee's degree meets the points, then the interpolant is of that degree and meets them. -/
theorem interpolate_meets {c : Committee p} (hc : c.Ok) {S : Finset (Party p)} (hs : S ⊆ c.members) (y : Party p → Fq)
    (h : ∃ P : Fq[X], P.natDegree ≤ c.f ∧ ∀ j ∈ S, P.eval (c.point j) = y j) :
    (Lagrange.interpolate S c.point y).natDegree ≤ c.f ∧ ∀ j ∈ S, (Lagrange.interpolate S c.point y).eval (c.point j) = y j := by
  have inj := hc.inj hs
  refine ⟨?_, fun j hj => Lagrange.eval_interpolate_at_node y inj hj⟩
  obtain ⟨P, hP, hy⟩ := h
  by_cases hn : #S ≤ c.f + 1
  · have h2 : (Lagrange.interpolate S c.point y).degree < ((c.f + 1 : ℕ) : WithBot ℕ) :=
      (Lagrange.degree_interpolate_lt y inj).trans_le (by exact_mod_cast hn)
    by_cases h0 : Lagrange.interpolate S c.point y = 0
    · rw [h0]; simp
    · exact Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h0).2 h2)
  · have hd : P.degree < #S := lt_of_le_of_lt (degree_le_of_natDegree_le hP) (by exact_mod_cast (by omega : c.f < #S))
    rw [← Lagrange.eq_interpolate_of_eval_eq y inj hd hy]; exact hP
theorem passing_subset {sid : Sid p} (hM : ∀ j, (sid.2 j).isSome → j ∈ sid.1.com.members) (k v) :
    passing sid k v ⊆ sid.1.com.members := fun j hj => hM j (mem_filter.1 hj).2.2.1
/-- At a value of `γ` that is not bad, the passing points lie on polynomials of the committee's degree. -/
theorem onDegree_of_not_bad {sid : Sid p} (hc : sid.1.com.Ok) (hM : ∀ j, (sid.2 j).isSome → j ∈ sid.1.com.members) {k : Header p} {v}
    (hcut : sid.1.com.cut k.sigma = k.sigma) (hγ : k.gamma ∉ badDeal sid v) : sid.1.com.OnDegree (passing sid k v) v := fun t => by
  have hs := passing_subset hM k v
  refine fits_of_subsets hc _ hs _ fun J hJ hn => ?_
  by_contra hno
  exact hγ ⟨hc, J, hJ.trans hs, hn, fun hall => hno (hall t), k.sigma, hcut, fun j hj => (mem_filter.1 (hJ hj)).2.2.2⟩
/-- Passing points on polynomials of the committee's degree lie on the rows' polynomials. -/
theorem dealSound (ω : Coins p) (sid : Sid p) (hc : sid.1.com.Ok) (hM : ∀ j, (sid.2 j).isSome → j ∈ sid.1.com.members)
    {h : Party p → Option (Header p)} {i k v} (hi : h i = some k) (hv : k.points = some v)
    (hon : sid.1.com.OnDegree (passing sid k v) v) (t) : (rowPoly ω sid h i t).natDegree ≤ sid.1.com.f ∧
      ∀ j ∈ passing sid k v, (rowPoly ω sid h i t).eval (sid.1.com.point j) = v j t := by
  have e : rowPoly ω sid h i t = Lagrange.interpolate (passing sid k v) sid.1.com.point (v · t) := by
    simp only [rowPoly, hi, hv, Option.bind_some, Option.map_some]
  rw [e]
  exact interpolate_meets hc (passing_subset hM k v) _ (hon t)
/-- The row of a dealer whose header shows no points. -/
theorem rowPoly_own (ω : Coins p) (sid : Sid p) {h : Party p → Option (Header p)} {i} (hi : (h i).bind (·.points) = none) (t) :
    rowPoly ω sid h i t = (trim (rowsOf sid) (dealt ω sid.1.com ((sid.2 i).getD 0)) t).poly := by
  unfold rowPoly
  cases hk : h i with
  | none => rfl
  | some k =>
    have : k.points = none := by simpa [hk] using hi
    simp [this]
end Gyre.Reshare
