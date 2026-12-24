import Gyre.Async.Statement.Model.Lagrange

set_option linter.unusedSectionVars false

namespace Gyre.Async.Hiding

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

def part (G : List ℕ) (y : ℕ → V) (p : ℕ → ℕ → V) (h : ℕ) : V :=
  y h + ((G.filter fun l => h < l).map fun l => p h l).sum - ((G.filter fun l => l < h).map fun l => p l h).sum

theorem part_add (G : List ℕ) (y y' : ℕ → V) (p p' : ℕ → ℕ → V) (h : ℕ) :
    part G (y + y') (p + p') h = part G y p h + part G y' p' h := by
  simp only [part, Pi.add_apply, List.sum_map_add]
  abel

theorem sum_filter_set {G : List ℕ} (hG : G.Nodup) (P : ℕ → Bool) (g : ℕ → V) :
    ((G.filter P).map g).sum = ∑ l ∈ G.toFinset, if P l = true then g l else 0 := by
  classical
  rw [← List.sum_toFinset _ (hG.filter _), List.toFinset_filter, Finset.sum_filter]

theorem part_eq {G : List ℕ} (hG : G.Nodup) (y : ℕ → V) (p : ℕ → ℕ → V) (h : ℕ) :
    part G y p h = y h + ∑ l ∈ G.toFinset, (if h < l then p h l else 0) -
      ∑ l ∈ G.toFinset, (if l < h then p l h else 0) := by
  rw [part, sum_filter_set hG, sum_filter_set hG]
  simp only [decide_eq_true_eq]

theorem parts_hidden {G H : List ℕ} (hG : G.Nodup) (hHG : ∀ h ∈ H, h ∈ G) (hH : H.Nodup) (Δ : ℕ → V)
    (hΔ : ∀ h, h ∉ H → Δ h = 0) (hsum : (H.map Δ).sum = 0) :
    ∃ π : ℕ → ℕ → V, (∀ i l, ¬ (i ∈ H ∧ l ∈ H) → π i l = 0) ∧
      ∀ (y : ℕ → V) (p : ℕ → ℕ → V), ∀ h ∈ G, part G (y + Δ) (p + π) h = part G y p h := by
  classical
  rcases H with _ | ⟨h0, H'⟩
  · have hz : Δ = 0 := funext fun h => hΔ h List.not_mem_nil
    refine ⟨0, fun _ _ _ => rfl, fun y p h _ => ?_⟩
    rw [hz, add_zero, add_zero]
  have h0G : h0 ∈ G := hHG h0 (List.mem_cons_self ..)
  let π : ℕ → ℕ → V := fun i l => (if i = h0 then Δ l else 0) - (if l = h0 then Δ i else 0)
  refine ⟨π, fun i l hil => ?_, fun y p h hh => ?_⟩
  · simp only [π]
    by_cases hi : i = h0
    · by_cases hl : l = h0
      · subst hi hl; simp
      · have : l ∉ h0 :: H' := fun hl' => hil ⟨hi ▸ List.mem_cons_self .., hl'⟩
        simp [hi, hl, hΔ l this]
    · by_cases hl : l = h0
      · have : i ∉ h0 :: H' := fun hi' => hil ⟨hi', hl ▸ List.mem_cons_self ..⟩
        simp [hi, hl, hΔ i this]
      · simp [hi, hl]
  suffices e : part G Δ π h = 0 by rw [part_add, e, add_zero]
  rw [part_eq hG]
  have hG' : h0 ∈ G.toFinset := List.mem_toFinset.2 h0G
  by_cases hh0 : h = h0
  · subst hh0
    have e1 : ∀ l, (if h < l then π h l else 0) = if h < l then Δ l else 0 := fun l => by
      by_cases hl : h < l
      · simp [π, hl, Nat.ne_of_gt hl]
      · simp [hl]
    have e2 : ∀ l, (if l < h then π l h else 0) = -(if l < h then Δ l else 0) := fun l => by
      by_cases hl : l < h
      · simp [π, hl, Nat.ne_of_lt hl]
      · simp [hl]
    simp only [e1, e2, Finset.sum_neg_distrib, sub_neg_eq_add]
    have split : ∀ l, Δ l = (if h < l then Δ l else 0) + (if l < h then Δ l else 0) + (if l = h then Δ l else 0) :=
      fun l => by
        rcases lt_trichotomy h l with hl | hl | hl
        · simp [hl, Nat.ne_of_gt hl, not_lt.2 hl.le]
        · subst hl; simp
        · simp [hl, Nat.ne_of_lt hl, not_lt.2 hl.le]
    have hall : ∑ l ∈ G.toFinset, Δ l = 0 := by
      rw [← hsum, ← List.sum_toFinset _ hH]
      refine (Finset.sum_subset (fun l hl => List.mem_toFinset.2 (hHG l (List.mem_toFinset.1 hl)))
        fun l _ hl => hΔ l fun h' => hl (List.mem_toFinset.2 h')).symm
    rw [Finset.sum_congr rfl fun l _ => split l, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq' G.toFinset h, if_pos hG'] at hall
    abel_nf at hall ⊢
    exact hall
  · have e1 : ∀ l, (if h < l then π h l else 0) = if l = h0 then (if h < h0 then -Δ h else 0) else 0 := fun l => by
      by_cases hl : l = h0
      · subst hl; simp [π, hh0]
      · simp [π, hh0, hl]
    have e2 : ∀ l, (if l < h then π l h else 0) = if l = h0 then (if h0 < h then Δ h else 0) else 0 := fun l => by
      by_cases hl : l = h0
      · subst hl; simp [π, hh0]
      · simp [π, hh0, hl]
    simp only [e1, e2, Finset.sum_ite_eq' G.toFinset h0, if_pos hG']
    rcases lt_trichotomy h h0 with hl | hl | hl
    · simp [hl, not_lt.2 hl.le]
    · exact absurd hl hh0
    · simp [hl, not_lt.2 hl.le]

def check (f : ℕ) (p : ℕ → V) (ν : ℕ → ℕ → V) (j : ℕ) : V :=
  p j + ∑ i ∈ Finset.range f, (j ^ (i + 1)) • ν (i + 1) j

theorem check_eq (f : ℕ) (p : ℕ → V) (ν : ℕ → ℕ → V) (j : ℕ) :
    check f p ν j = p j + ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ν (i + 1) j := by
  simp only [check, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem check_hidden (I : Nodes K) {C : List ℕ} (hC : Positions I.N C) {f : ℕ} (hf : C.length = f) (δ : ℕ → V)
    (hδ : IsPoly K (2 * f) δ) (hδ0 : δ 0 = 0) (hδC : ∀ c ∈ C, δ c = 0) :
    ∃ ζ : ℕ → ℕ → V, (∀ i, IsPoly K f (ζ i)) ∧ (∀ i, ∀ c ∈ C, ζ i c = 0) ∧
      ∀ (p : ℕ → V) (ν : ℕ → ℕ → V) (j : ℕ), check f (p + δ) (ν + ζ) j = check f p ν j := by
  classical
  have hfac : ∃ r : ℕ → V, ∀ j : ℕ,
      δ j + ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ((C.map fun l : ℕ => (j : K) - (l : K)).prod • r i) = 0 := by
    rcases Nat.eq_zero_or_pos f with h0 | hpos
    · subst h0
      refine ⟨0, fun j => ?_⟩
      obtain ⟨a, ha⟩ := hδ
      have h0' := ha 0
      rw [hδ0] at h0'
      rw [ha j]
      simpa using h0'.symm
    · have hnd : (0 :: C).Nodup := List.nodup_cons.2 ⟨hC.zero_notMem, hC.nodup⟩
      have hN : ∀ l ∈ 0 :: C, l ≤ I.N := hC.le_zero
      have hdeg : IsPoly K ((f - 1) + (0 :: C).length) (fun j => -δ j) := by
        rw [List.length_cons, hf, show f - 1 + (f + 1) = 2 * f by omega]
        exact hδ.neg
      have hz : ∀ l ∈ 0 :: C, (fun j => -δ j) l = 0 := by
        intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · simp [hδ0]
        · simp [hδC l hl]
      obtain ⟨G, hG, hGe⟩ := factor_zeros I (0 :: C) hnd hN hdeg hz
      obtain ⟨r, hr⟩ := hG
      refine ⟨r, fun j => ?_⟩
      have h1 := hGe j
      rw [hr j, show f - 1 + 1 = f by omega, Finset.smul_sum] at h1
      have h2 : ∑ i ∈ Finset.range f, ((j : K) ^ (i + 1)) • ((C.map fun l : ℕ => (j : K) - (l : K)).prod • r i) =
          -δ j := by
        rw [h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.map_cons, List.prod_cons, Nat.cast_zero, sub_zero, smul_smul]
        ring_nf
      rw [h2, add_neg_cancel]
  obtain ⟨r, hr⟩ := hfac
  refine ⟨fun i j => (C.map fun l : ℕ => (j : K) - (l : K)).prod • r (i - 1), fun i => ?_, fun i c hc => ?_,
    fun p ν j => ?_⟩
  · have := Alg.isPoly_prod_smul (R := K) C (fun _ => 1) (r (i - 1))
    simp only [mul_one, hf] at this
    exact this
  · have : (C.map fun l : ℕ => (c : K) - (l : K)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨c, hc, sub_self _⟩)
    simp only [this, zero_smul]
  · rw [← sub_eq_zero, check_eq (K := K), check_eq (K := K)]
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Nat.add_sub_cancel]
    rw [← hr j]
    abel

end Gyre.Async.Hiding
