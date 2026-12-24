import Common.Smoothing.Proof.Negacyclic
import Rime.Proof.Lemmas.Fips
open Common Common.Smoothing Mldsa

open Matrix Finset Polynomial

namespace Rime.Lemmas.GadgetBinding.Fresh

theorem exists_onto_rows {F m n : Type} [Field F] [Fintype m] [Fintype n]
    (M : Matrix m n F) (k : ℕ) (hk : k ≤ M.rank) :
    ∃ a : Fin k → m, Function.Injective a ∧
      ∀ t : Fin k → F, ∃ x : n → F, ∀ i, (M *ᵥ x) (a i) = t i := by
  classical
  obtain ⟨κ, b, hb, hsp, hli⟩ := exists_linearIndependent' F M.row
  have : Finite κ := Finite.of_injective b hb
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli]
  obtain ⟨e⟩ : Nonempty (Fin k ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard]; exact hk)
  refine ⟨b ∘ e, hb.comp e.injective, fun t => ?_⟩
  let M' : Matrix (Fin k) n F := M.submatrix (b ∘ e) id
  have hli' : LinearIndependent F M'.row := hli.comp e e.injective
  have hr := hli'.rank_matrix
  have htop : LinearMap.range M'.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hr
  obtain ⟨x, hx⟩ := (LinearMap.range_eq_top.mp htop) t
  refine ⟨x, fun i => ?_⟩
  have := congrFun hx i
  simpa [M', Matrix.mulVec, dotProduct] using this

theorem card_preimage_mul {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (T : Finset H) :
    #{g | f g ∈ T} * Fintype.card H = #T * Fintype.card G := by
  classical
  have hfib : ∀ y : H, #{g | f g = y} = #{g | f g = 0} := fun y =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf 0)
  have h1 : ∀ T : Finset H, #{g | f g ∈ T} = #T * #{g | f g = 0} := by
    intro T
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T)
      (by intro g hg; simpa using hg)]
    rw [Finset.sum_congr rfl (g := fun _ => #{g | f g = 0})]
    · simp
    · intro y hy
      rw [← hfib y]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hy, h⟩
  have h2 := h1 Finset.univ
  simp only [mem_univ, filter_true, card_univ] at h2
  rw [h1, h2]; ring

theorem card_mostly_in {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    (S : Finset F) (e : ℕ) (he : e ≤ Fintype.card ι) :
    #{t : ι → F | #{i | t i ∉ S} ≤ e} ≤
      (Fintype.card ι).choose e * (Fintype.card F ^ e * #S ^ (Fintype.card ι - e)) := by
  classical
  have hsub : ({t : ι → F | #{i | t i ∉ S} ≤ e} : Finset (ι → F)) ⊆
      (powersetCard e (univ : Finset ι)).biUnion
        (fun E => Fintype.piFinset fun i => if i ∈ E then univ else S) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨E, hE, hEc⟩ := Finset.exists_superset_card_eq ht he
    simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and, Fintype.mem_piFinset]
    refine ⟨E, hEc, fun i => ?_⟩
    split_ifs with h
    · exact mem_univ _
    · by_contra hn
      exact h (hE (by simpa using hn))
  refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
  rw [Finset.sum_congr rfl (g := fun _ => Fintype.card F ^ e * #S ^ (Fintype.card ι - e))]
  · simp
  · intro E hE
    rw [mem_powersetCard] at hE
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_univ]
    rw [Finset.prod_ite]
    simp only [prod_const, filter_mem_eq_inter, univ_inter]
    rw [hE.2]
    congr 2
    rw [← hE.2, ← Finset.card_compl]
    congr 1
    ext i; simp

def ternary (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) : Finset (ι → ℤ) :=
  {y ∈ Fintype.piFinset fun _ : ι => ({-1, 0, 1} : Finset ℤ) | #{i | y i ≠ 0} = w}

theorem mem_ternary {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {y : ι → ℤ} :
    y ∈ ternary ι w ↔ (∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) ∧ #{i | y i ≠ 0} = w := by
  simp [ternary]

theorem card_ternary (ι : Type*) [Fintype ι] [DecidableEq ι] (w : ℕ) :
    #(ternary ι w) = (Fintype.card ι).choose w * 2 ^ w := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun y : ι → ℤ => ({i | y i ≠ 0} : Finset ι))
    (t := powersetCard w univ) (by
      intro y hy
      have := (mem_ternary.mp hy).2
      simpa [mem_powersetCard] using this)]
  rw [Finset.sum_congr rfl (g := fun _ => 2 ^ w)]
  · simp
  · intro E hE
    rw [mem_powersetCard] at hE
    have : {y ∈ ternary ι w | ({i | y i ≠ 0} : Finset ι) = E} =
        Fintype.piFinset fun i => if i ∈ E then ({-1, 1} : Finset ℤ) else {0} := by
      ext y
      simp only [mem_filter, mem_ternary, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩ i
        subst h2
        have := h1 i
        split_ifs with h
        · simp at h ⊢; omega
        · simp at h ⊢; omega
      · intro h
        have h2 : ({i | y i ≠ 0} : Finset ι) = E := by
          ext i
          have := h i
          split_ifs at this with hi
          · simp at this; simp [hi]; omega
          · simp at this; simp [hi, this]
        refine ⟨⟨fun i => ?_, by rw [h2, hE.2]⟩, h2⟩
        have := h i
        split_ifs at this
        · simp at this; omega
        · simp at this; omega
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [Finset.prod_ite]
    simp [hE.2]

theorem sum_sq_ternary {ι : Type*} [Fintype ι] {w : ℕ} {y : ι → ℤ}
    (h1 : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) (h2 : #{i | y i ≠ 0} = w) : ∑ i, y i ^ 2 = w := by
  rw [← h2, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h1 i with h | h | h <;> simp [h]

theorem ncard_mostly_in_le {G ι F : Type*} [AddGroup G] [Finite G] [Fintype ι] [AddGroup F]
    [Finite F] (Φ : G →+ (ι → F)) (hΦ : Function.Surjective Φ) (S : Set F) (s e : ℕ)
    (hS : S.ncard ≤ s) (he : e ≤ Fintype.card ι) (P : Set G)
    (hP : ∀ g ∈ P, {i | Φ g i ∉ S}.ncard ≤ e) :
    P.ncard * Nat.card F ^ Fintype.card ι ≤
      (Fintype.card ι).choose e * (Nat.card F ^ e * s ^ (Fintype.card ι - e)) * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite F
  set T : Finset (ι → F) := {t | #{i | t i ∉ S.toFinset} ≤ e} with hT
  have hTc := card_mostly_in (ι := ι) S.toFinset e he
  have hpre := card_preimage_mul Φ hΦ T
  rw [Fintype.card_fun] at hpre
  rw [Set.ncard_eq_toFinset_card'] at hS
  have hsub : P.ncard ≤ #{g | Φ g ∈ T} := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun g hg => ?_) (Set.toFinite _)
    have := hP g hg
    rw [Set.ncard_eq_toFinset_card'] at this
    simpa [hT] using this
  simp only [Nat.card_eq_fintype_card]
  calc P.ncard * Fintype.card F ^ Fintype.card ι
      ≤ #{g | Φ g ∈ T} * Fintype.card F ^ Fintype.card ι := Nat.mul_le_mul_right _ hsub
    _ = #T * Fintype.card G := hpre
    _ ≤ _ := Nat.mul_le_mul_right _ (hTc.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))))

theorem union_pairs {α G : Type*} [Finite G] (Y : Finset α) (C : α → α → G → Prop) (m K : ℕ)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → {g | C y y' g}.ncard * m ≤ K) :
    {g | ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ C y y' g}.ncard * m ≤ #Y ^ 2 * K := by
  classical
  have hsub : {g | ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ C y y' g} ⊆ ⋃ y ∈ Y.offDiag, {g | C y.1 y.2 g} := by
    rintro g ⟨y, hy, y', hy', hne, hc⟩
    simp only [Set.mem_iUnion]
    exact ⟨(y, y'), mem_offDiag.mpr ⟨hy, hy', hne⟩, hc⟩
  have hod : #Y.offDiag ≤ #Y ^ 2 := by
    rw [Finset.offDiag_card, sq]; omega
  calc _ ≤ (∑ y ∈ Y.offDiag, {g | C y.1 y.2 g}.ncard) * m :=
        Nat.mul_le_mul_right _ ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (Finset.set_ncard_biUnion_le _ _))
    _ = ∑ y ∈ Y.offDiag, {g | C y.1 y.2 g}.ncard * m := Finset.sum_mul _ _ _
    _ ≤ ∑ _y ∈ Y.offDiag, K :=
        Finset.sum_le_sum fun y hy => by
          obtain ⟨h', h'', hne⟩ := mem_offDiag.mp hy
          exact h _ h' _ h'' hne
    _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hod

theorem Q_eq_q : (Common.q : ℤ) = _root_.Mldsa.q := rfl

instance : Fact Common.q.Prime := ⟨by norm_num [Common.q]⟩

def nq (z : Fq) : ℤ := normq z.val

theorem rank_nega_ge (D : Fin 256 → ℤ) (hD : D ≠ 0) (s j : ℕ) (hs : ∑ k, D k ^ 2 ≤ s)
    (hj : s ^ 256 < Common.q ^ (2 * (j + 1))) :
    256 - j ≤ (nega (fun i => (D i : Fq))).rank := by
  have h1 := pow_corank_le_det Common.q (nega D) (det_nega_ne_zero D hD)
  rw [nega_map, Fintype.card_fin] at h1
  simp only [eq_intCast] at h1
  have h2 := det_nega_sq_le D
  have h3 : (nega D).det ^ 2 ≤ (s : ℤ) ^ 256 :=
    h2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs _)
  have h4 : (nega D).det.natAbs ^ 2 ≤ s ^ 256 := by
    have : (((nega D).det.natAbs ^ 2 : ℕ) : ℤ) ≤ ((s ^ 256 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact h3
    exact_mod_cast this
  by_contra hlt
  have h5 : Common.q ^ (j + 1) ≤ (nega D).det.natAbs :=
    (Nat.pow_le_pow_right (by norm_num [Common.q]) (by omega)).trans h1
  have h6 : Common.q ^ (2 * (j + 1)) ≤ s ^ 256 := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left h5 2).trans h4
  omega

theorem card_small (B : ℕ) : {z : Fq | nq z ≤ B}.ncard ≤ 2 * B + 1 := by
  have hsub : {z : Fq | nq z ≤ B} ⊆
      (fun x : ℤ => (x : Fq)) '' (Finset.Icc (-(B : ℤ)) B : Finset ℤ) := by
    intro z hz
    have hz' : |_root_.Mldsa.modpm z.val _root_.Mldsa.q| ≤ B := hz
    refine ⟨_root_.Mldsa.modpm z.val _root_.Mldsa.q, Finset.mem_coe.mpr (mem_Icc.mpr (abs_le.mp hz')), ?_⟩
    obtain ⟨-, -, h⟩ := modpm_spec z.val _root_.Mldsa.q (by decide)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Common.q).mpr h
    push_cast at this
    rw [ZMod.natCast_zmod_val] at this
    exact (sub_eq_zero.mp this).symm
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_image_le (Finset.finite_toSet _)).trans ?_)
  rw [Set.ncard_coe_finset, Int.card_Icc]
  omega

theorem cancel_bound {X m K N c : ℕ} (hm : 0 < m) (h1 : X * m ≤ K * N) (h2 : K * c ≤ m) :
    X * c ≤ N := by
  refine Nat.le_of_mul_le_mul_right ?_ hm
  calc X * c * m = X * m * c := by ring
    _ ≤ K * N * c := Nat.mul_le_mul_right _ h1
    _ = N * (K * c) := by ring
    _ ≤ N * m := Nat.mul_le_mul_left _ h2

theorem normq_congr {a b : ℤ} (h : (a : Fq) = (b : Fq)) : normq a = normq b := by
  have := (ZMod.intCast_eq_intCast_iff' a b Common.q).mp h
  rw [Q_eq_q] at this
  simp only [normq, _root_.Mldsa.modpm, this]

theorem normq_sub_le (a b : ℤ) : normq (a - b) ≤ normq a + normq b := by
  simp only [normq, _root_.Mldsa.modpm, _root_.Mldsa.q]
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega

theorem nq_sub (a b : Fq) : nq (a - b) = normq ((a.val : ℤ) - b.val) :=
  normq_congr (by simp)

theorem nq_sub_le (a b : Fq) : nq (a - b) ≤ nq a + nq b := by
  rw [nq_sub]; exact normq_sub_le _ _

theorem union_cancel {α G : Type*} [Finite G] (Y : Finset α) (C : α → α → G → Prop) (m K c : ℕ)
    (hm : 0 < m) (h : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → {g | C y y' g}.ncard * m ≤ K * Nat.card G)
    (hnum : #Y ^ 2 * K * c ≤ m) :
    {g | ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ C y y' g}.ncard * c ≤ Nat.card G := by
  have := union_pairs Y C _ _ h
  rw [← mul_assoc] at this
  exact cancel_bound hm this hnum

end Rime.Lemmas.GadgetBinding.Fresh
