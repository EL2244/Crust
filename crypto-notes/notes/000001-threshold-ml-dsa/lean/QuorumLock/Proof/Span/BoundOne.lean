import QuorumLock.Proof.Span.Patterns
/-! # The first bound on a relation, and both bounds together -/
open Polynomial Finset
open scoped BigOperators

namespace QuorumLock.Poles

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G]
  [DecidableEq G]

theorem card_Sπ_le (π : G × (ι → Option G)) : (Sπ π).card ≤ Fintype.card ι + 1 := by
  unfold Sπ
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

theorem none_mem_Sπ (π : G × (ι → Option G)) : none ∈ Sπ π := by
  unfold Sπ; exact Finset.mem_insert_self _ _

theorem bucket_bound {K D n g : ℕ} (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (π : G × (ι → Option G)) (hcover : ∀ g, ∃ a ∈ Sπ π, grpπ π a = g) (e : Fin K → ℕ)
    (hN : (Sπ π).card ≤ 2 * D) (hng : (Sπ π).card ≤ n - g + 1)
    (B : Finset (G → Fin K → F))
    (hB : ∀ H ∈ B, ∃ w : Wit K D x H (Sπ π) (grpπ π), prof w = e) (hne : B.Nonempty) :
    B.card * Fintype.card F ^ codim K (Fintype.card G) n g D ≤ Fintype.card F ^ (Fintype.card G * K) := by
  classical
  set S := Sπ π
  set r := Fintype.card G
  have hS : S.Nonempty := ⟨none, none_mem_Sπ π⟩
  have hS0 : 0 < S.card := Finset.card_pos.2 hS
  have hinj := point_injOn x hx h0 (S : Set (Option ι))
  choose Gs hGcard hGs using fun j : Fin K => exists_heavy_groups S (grpπ π) hS0 e j
  have hinjB : B.card ≤ Fintype.card ((j : Fin K) → (Gs j) → F) := by
    refine Finset.card_le_card_of_injOn (fun H => fun j g => H g j) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      ?_
    intro H hH H' hH' heq
    obtain ⟨w, hw⟩ := hB H hH
    obtain ⟨w', hw'⟩ := hB H' hH'
    exact inj_bucket w w' hinj hS hN hcover e hw hw' Gs hGs fun j g hg => by
      have := congrFun (congrFun heq j) ⟨g, hg⟩
      simpa using this
  have hcardV : Fintype.card ((j : Fin K) → (Gs j) → F) = Fintype.card F ^ (∑ j, needed r S.card e j) := by
    rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.card_fun, Fintype.card_coe, hGcard j]
  obtain ⟨H0, hH0⟩ := hne
  obtain ⟨w0, hw0⟩ := hB H0 hH0
  have hrN : r ≤ S.card := by
    have := Finset.card_le_card_of_surjOn (grpπ π) (s := S) (t := univ) (fun g _ => by
      obtain ⟨a, ha, hg⟩ := hcover g; exact ⟨a, ha, hg⟩)
    simpa using this
  have hdd := w0.dd_le hS
  have hdK : totalSum e = dd w0.φ K := by rw [← hw0]; exact totalSum_profile w0.φ
  have hadm : Admissible r n g D S.card e := ⟨hrN, hng, by omega, by omega⟩
  have hcr := codim_le hadm
  have hsum : ∑ j, needed r S.card e j + fixedCount r S.card e = r * K := by
    unfold fixedCount
    rw [← Finset.sum_add_distrib]
    have : ∀ j, needed r S.card e j + (r - needed r S.card e j) = r := fun j => by
      have : needed r S.card e j ≤ r := min_le_left _ _
      omega
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hQ : 1 ≤ Fintype.card F := Fintype.card_pos
  calc B.card * Fintype.card F ^ codim K r n g D
      ≤ Fintype.card F ^ (∑ j, needed r S.card e j) * Fintype.card F ^ fixedCount r S.card e := by
        rw [← hcardV]
        exact Nat.mul_le_mul hinjB (Nat.pow_le_pow_right hQ hcr)
    _ = Fintype.card F ^ (r * K) := by rw [← pow_add, hsum]

theorem small_relation_boundOne [Nonempty G] (x : ι → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) (n f g K : ℕ)
    (hn : 3 * f + 1 ≤ n) (hg : g ≤ f) (hι : Fintype.card ι ≤ n - g) :
    tableProb K (SmallRelation (G := G) K (n - f - g) x) ≤
      boundOne (Fintype.card F) K (Fintype.card G) n f g (n - f - g) := by
  classical
  set D := n - f - g
  set r := Fintype.card G
  set Qf := Fintype.card F
  have hN2 : ∀ π : G × (ι → Option G), (Sπ π).card ≤ 2 * D := fun π => by
    have := card_Sπ_le π; omega
  have hNg : ∀ π : G × (ι → Option G), (Sπ π).card ≤ n - g + 1 := fun π => by
    have := card_Sπ_le π; omega
  have hw := fun (H : G → Fin K → F) (h : SmallRelation K D x H) => small_relation_fractions x hx h0 H h
  let Key := (G × (ι → Option G)) × (Fin K → Fin (f + 1))
  have hprof : ∀ (H : G → Fin K → F) (π : G × (ι → Option G)) (w : Wit K D x H (Sπ π) (grpπ π)) (j : Fin K),
      prof w j < f + 1 := by
    intro H π w j
    have h1 := w.dd_le ⟨none, none_mem_Sπ π⟩
    have h2 := dd_mono w.φ (show (j : ℕ) + 1 ≤ K by omega)
    have h3 := hNg π
    simp only [prof]; omega
  haveI : Nonempty Key := inferInstance
  let keyOf : (G → Fin K → F) → Key := fun H =>
    if h : SmallRelation K D x H then
      ((hw H h).choose, fun j => ⟨prof (Classical.choice (hw H h).choose_spec.2) j, hprof _ _ _ j⟩)
    else Classical.arbitrary _
  set E := univ.filter (fun H : G → Fin K → F => SmallRelation K D x H)
  have hfib : ∀ b ∈ E.image keyOf, (E.filter (fun H => keyOf H = b)).card * Qf ^ codim K r n g D ≤ Qf ^ (r * K) := by
    intro b hb
    obtain ⟨H1, hH1, hb1⟩ := Finset.mem_image.1 hb
    have hE1 : SmallRelation K D x H1 := (Finset.mem_filter.1 hH1).2
    refine bucket_bound x hx h0 b.1 ?_ (fun j => (b.2 j : ℕ)) (hN2 b.1) (hNg b.1) _ ?_ ⟨H1, ?_⟩
    · rw [← hb1]; simp only [keyOf, dif_pos hE1]; exact (hw H1 hE1).choose_spec.1
    · intro H hH
      obtain ⟨hHE, hk⟩ := Finset.mem_filter.1 hH
      have hE : SmallRelation K D x H := (Finset.mem_filter.1 hHE).2
      have hk1 : keyOf H = b := hk
      simp only [keyOf, dif_pos hE] at hk1
      subst hk1
      exact ⟨Classical.choice (hw H hE).choose_spec.2, rfl⟩
    · exact Finset.mem_filter.2 ⟨hH1, hb1⟩
  have hcnt : E.card * Qf ^ codim K r n g D ≤ (r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K) * Qf ^ (r * K) := by
    have h1 : E.card ≤ ∑ b ∈ E.image keyOf, (E.filter (fun H => keyOf H = b)).card :=
      (Finset.card_eq_sum_card_image keyOf E).le
    have h2 : (E.image keyOf).card ≤ r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K := by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp only [Key, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
      rfl
    calc E.card * Qf ^ codim K r n g D ≤ (∑ b ∈ E.image keyOf, (E.filter (fun H => keyOf H = b)).card) *
          Qf ^ codim K r n g D := Nat.mul_le_mul_right _ h1
      _ = ∑ b ∈ E.image keyOf, (E.filter (fun H => keyOf H = b)).card * Qf ^ codim K r n g D := Finset.sum_mul _ _ _
      _ ≤ ∑ b ∈ E.image keyOf, Qf ^ (r * K) := Finset.sum_le_sum hfib
      _ = (E.image keyOf).card * Qf ^ (r * K) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ h2
  have hQ : (0 : ℝ) < Qf := by have : 0 < Qf := Fintype.card_pos; exact_mod_cast this
  have hcard : (Nat.card (G → Fin K → F) : ℝ) = (Qf : ℝ) ^ (r * K) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := G),
      Nat.card_eq_fintype_card (α := Fin K), Fintype.card_fin]
    push_cast; rw [← pow_mul, mul_comm]
  unfold tableProb boundOne
  rw [Fintype.card_eq_nat_card, hcard, div_le_iff₀ (by positivity)]
  have hc : (E.card : ℝ) * (Qf : ℝ) ^ codim K r n g D ≤ (r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K : ℕ) * (Qf : ℝ) ^ (r * K) := by
    exact_mod_cast hcnt
  refine le_trans (le_of_eq (show _ = (E.card : ℝ) by congr 2; ext H; simp [E])) ?_
  have hpos : (0 : ℝ) < (Qf : ℝ) ^ codim K r n g D := by positivity
  have h1 : (E.card : ℝ) ≤ (r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K : ℕ) * (Qf : ℝ) ^ (r * K) /
      (Qf : ℝ) ^ codim K r n g D := by rw [le_div_iff₀ hpos]; exact hc
  refine h1.trans ?_
  rw [div_eq_mul_inv, ← zpow_natCast (n := codim K r n g D), ← zpow_neg]
  have hm : ((r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K : ℕ) : ℝ) ≤ r * ((r : ℝ) + 2) ^ n * ((f : ℝ) + 1) ^ (K + 1) := by
    push_cast
    have a1 : ((r : ℝ) + 1) ^ Fintype.card ι ≤ ((r : ℝ) + 2) ^ n :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have a2 : ((f : ℝ) + 1) ^ K ≤ ((f : ℝ) + 1) ^ (K + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have a3 : (0 : ℝ) ≤ r := by positivity
    calc (r : ℝ) * ((r : ℝ) + 1) ^ Fintype.card ι * ((f : ℝ) + 1) ^ K
        ≤ r * ((r : ℝ) + 2) ^ n * ((f : ℝ) + 1) ^ K := by gcongr
      _ ≤ r * ((r : ℝ) + 2) ^ n * ((f : ℝ) + 1) ^ (K + 1) := by gcongr
  have hz : (0 : ℝ) ≤ (Qf : ℝ) ^ (-(codim K r n g D : ℤ)) := by positivity
  calc ((r * (r + 1) ^ Fintype.card ι * (f + 1) ^ K : ℕ) : ℝ) * (Qf : ℝ) ^ (r * K) * (Qf : ℝ) ^ (-(codim K r n g D : ℤ))
      ≤ r * ((r : ℝ) + 2) ^ n * ((f : ℝ) + 1) ^ (K + 1) * (Qf : ℝ) ^ (r * K) * (Qf : ℝ) ^ (-(codim K r n g D : ℤ)) := by
        gcongr
    _ = _ := by ring

end QuorumLock.Poles

namespace QuorumLock

theorem small_relation_bound : SmallRelationBound := by
  intro F _ _ _ ι G _ _ _ _ x n f g K hx h0 hF hn hg hι hr
  unfold spanBound
  split_ifs with hlarge
  · have : ∀ H : G → Fin K → F, ¬ SmallRelation K (n - f - g) x H := fun H =>
      no_large_relation F ι G x K (n - f - g) H (by omega)
    unfold tableProb
    simp [this]
  have : Nonempty G := Fintype.card_pos_iff.1 (by omega)
  refine le_min (Poles.small_relation_boundOne x hx h0 n f g K hn hg hι) ?_
  exact small_relation_boundTwo x hx h0 K (n - f - g) hF (by omega) (by omega)

end QuorumLock
