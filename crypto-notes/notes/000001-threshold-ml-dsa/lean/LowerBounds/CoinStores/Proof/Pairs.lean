import LowerBounds.CoinStores.Statement.Pairs
import LowerBounds.CoinStores.Proof.Private

/-! # Stores of pair products hold `T` residues

Partners are taken in turn. Given the stores of the earlier ones, the secret of `h` and its share toward the next partner
are uniform on pairs. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores

open Finset LowerBounds.Entropy
open scoped Classical

section
variable {Ω : Type} [Fintype Ω] {w : Ω → ℝ}

/-- The weight of an event. -/
def wt (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ ω, if E ω then w ω else 0

theorem mass_eq_wt {α : Type} (X : Ω → α) (a : α) : mass w X a = wt w fun ω => X ω = a := mass_eq_sum w X a

theorem wt_congr {E E' : Ω → Prop} (h : ∀ ω, w ω ≠ 0 → (E ω ↔ E' ω)) : wt w E = wt w E' :=
  sum_congr rfl fun ω _ => by
    by_cases h0 : w ω = 0
    · simp [h0]
    · simp only [h ω h0]

/-- An event splits along the values of a variable. -/
theorem wt_split {α : Type} (X : Ω → α) (E : Ω → Prop) :
    wt w E = ∑ a ∈ univ.image X, wt w fun ω => E ω ∧ X ω = a := by
  unfold wt
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : E ω
  · simp only [h, true_and, if_true]
    rw [sum_ite_eq, if_pos (mem_image_of_mem X (mem_univ ω))]
  · simp [h]

theorem wt_split_fintype {α : Type} [Fintype α] (X : Ω → α) (E : Ω → Prop) :
    wt w E = ∑ a, wt w fun ω => E ω ∧ X ω = a := by
  rw [wt_split X]
  refine sum_subset (subset_univ _) fun a _ ha => sum_eq_zero fun ω _ => if_neg fun h => ha ?_
  exact h.2 ▸ mem_image_of_mem X (mem_univ ω)

/-- If `X` is uniform given `K`, it is uniform given each event that `K` fixes. -/
theorem uniform_of_fixed {R α : Type} [Fintype R] {X : Ω → R} {K : Ω → α}
    (h : ∀ a k, wt w (fun ω => X ω = a ∧ K ω = k) = wt w (fun ω => K ω = k) / Fintype.card R) (E : Ω → Prop)
    (hE : ∀ ω ω', K ω = K ω' → E ω → E ω') (a : R) : wt w (fun ω => X ω = a ∧ E ω) = wt w E / Fintype.card R := by
  rw [wt_split K, wt_split K E, sum_div]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨ω₀, -, rfl⟩ := mem_image.1 hk
  by_cases h0 : E ω₀
  · rw [wt_congr (E' := fun ω => X ω = a ∧ K ω = K ω₀) fun ω _ =>
      ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, hE _ _ e.2.symm h0⟩, e.2⟩⟩, h,
      wt_congr (E := fun ω => E ω ∧ K ω = K ω₀) (E' := fun ω => K ω = K ω₀) fun ω _ =>
      ⟨fun e => e.2, fun e => ⟨hE _ _ e.symm h0, e⟩⟩]
  · rw [wt_congr (E' := fun _ => False) fun ω _ => ⟨fun e => h0 (hE _ _ e.2 e.1.2), False.elim⟩,
      wt_congr (E := fun ω => E ω ∧ K ω = K ω₀) (E' := fun _ => False) fun ω _ =>
        ⟨fun e => h0 (hE _ _ e.2 e.1), False.elim⟩]
    simp [wt]

end

namespace PairStore

variable {R : Type} [CommRing R] [Fintype R] {N T : ℕ} {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (s : PairStore R N w)

/-- The stores of `C` fix the event. -/
def Fixes (C : Finset (Fin N)) (E : Ω → Prop) : Prop := ∀ ω ω', (∀ i ∈ C, s.store ω i = s.store ω' i) → E ω → E ω'

theorem hides_event (hN : T ≤ N) (hT : 1 ≤ T) (hs : s.Hides (T - 1)) (h : Fin N) (C : Finset (Fin N)) (hC : h ∉ C)
    (hc : C.card ≤ T - 1) (E : Ω → Prop) (hE : s.Fixes C E) (a : R) :
    wt w (fun ω => s.secret h (s.store ω h) = a ∧ E ω) = wt w E / Fintype.card R := by
  obtain ⟨D, hCD, hD, hd⟩ := exists_subsuperset_card_eq (s := C) (t := ({h} : Finset (Fin N))ᶜ) (n := T - 1)
    (fun i hi => mem_compl.2 fun e => hC (mem_singleton.1 e ▸ hi)) hc
    (by rw [card_compl, Fintype.card_fin, card_singleton]; omega)
  refine uniform_of_fixed (K := fun ω (i : D) => s.store ω i) (fun a k => ?_) E
    (fun ω ω' e => hE ω ω' fun i hi => congrFun e ⟨i, hCD hi⟩) a
  have := hs h D (fun hh => mem_compl.1 (hD hh) (mem_singleton_self h)) hd a k
  rw [mass_eq_wt, mass_eq_wt] at this
  rw [← this]
  exact wt_congr fun ω _ => by simp only [Prod.mk.injEq]

/-- One more partner: given an event that the earlier stores fix, secret and share are uniform on pairs. -/
theorem next_partner (hN : T ≤ N) (hT : 1 ≤ T) (hs : s.Hides (T - 1)) {h j : Fin N} (hj : h ≠ j) (C : Finset (Fin N))
    (hC : h ∉ C) (hC' : j ∉ C) (hc : C.card + 1 ≤ T - 1) (E : Ω → Prop) (hE : s.Fixes C E) (a z : R) :
    wt w (fun ω => s.secret h (s.store ω h) = a ∧ s.share h j (s.store ω h) = z ∧ E ω) = wt w E / Fintype.card R ^ 2 := by
  let p := fun a z => wt w fun ω => s.secret h (s.store ω h) = a ∧ s.share h j (s.store ω h) = z ∧ E ω
  let p' := fun b z => wt w fun ω => s.secret j (s.store ω j) = b ∧ s.share j h (s.store ω j) = z ∧ E ω
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have both : ∀ a z b, p a z = p' b (a * b - z) := by
    intro a z b
    have e1 := s.hides_event hN hT hs j (insert h C) (by simp [hj.symm, hC']) ((card_insert_le _ _).trans hc)
      (fun ω => s.secret h (s.store ω h) = a ∧ s.share h j (s.store ω h) = z ∧ E ω)
      (fun ω ω' e he => by
        beta_reduce
        rw [← e h (mem_insert_self _ _)]
        exact ⟨he.1, he.2.1, hE ω ω' (fun i hi => e i (mem_insert_of_mem hi)) he.2.2⟩) b
    have e2 := s.hides_event hN hT hs h (insert j C) (by simp [hj, hC]) ((card_insert_le _ _).trans hc)
      (fun ω => s.secret j (s.store ω j) = b ∧ s.share j h (s.store ω j) = a * b - z ∧ E ω)
      (fun ω ω' e he => by
        beta_reduce
        rw [← e j (mem_insert_self _ _)]
        exact ⟨he.1, he.2.1, hE ω ω' (fun i hi => e i (mem_insert_of_mem hi)) he.2.2⟩) a
    refine (div_left_inj' hR).1 (e1.symm.trans (Eq.trans (wt_congr fun ω h0 => ?_) e2))
    have := s.products ω h0 h j hj
    constructor
    · rintro ⟨rfl, rfl, rfl, he⟩
      exact ⟨rfl, rfl, by linear_combination this, he⟩
    · rintro ⟨rfl, rfl, e, he⟩
      exact ⟨rfl, rfl, by linear_combination this - e, he⟩
  have const : ∀ a z, p a z = p 0 0 := fun a z => by
    have e1 : p a z = p z z := by rw [both a z 0, both z z 0, mul_zero, mul_zero]
    rw [e1, both z z 1, both 0 0 1]
    simp
  have total : wt w E = Fintype.card R ^ 2 * p 0 0 := by
    rw [wt_split_fintype (fun ω => (s.secret h (s.store ω h), s.share h j (s.store ω h))) E,
      sum_congr rfl (g := fun _ => p 0 0) fun x _ => (wt_congr fun ω _ => by
        rw [Prod.ext_iff]; tauto).trans (const x.1 x.2), sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    ring
  rw [total, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR)]
  exact const a z

theorem uniform_shares (hw : IsProb w) (hN : T ≤ N) (hT : 1 ≤ T) (hs : s.Hides (T - 1)) (h : Fin N)
    (D : Finset (Fin N)) (hD : h ∉ D) (hd : D.card ≤ T - 1) (a : R) (z : Fin N → R) :
    wt w (fun ω => s.secret h (s.store ω h) = a ∧ ∀ j ∈ D, s.share h j (s.store ω h) = z j) =
      1 / (Fintype.card R : ℝ) ^ (D.card + 1) := by
  induction D using Finset.induction_on with
  | empty =>
    have := s.hides_event hN hT hs h ∅ hD hd (fun _ => True) (fun _ _ _ _ => trivial) a
    rw [show wt w (fun _ => True) = 1 from by simp [wt, hw.sum_one]] at this
    simpa using this
  | insert j D hj ih =>
    have hh : h ∉ D := fun e => hD (mem_insert_of_mem e)
    have hne : h ≠ j := fun e => hD (e ▸ mem_insert_self _ _)
    rw [card_insert_of_notMem hj] at hd ⊢
    let E := fun ω => ∀ k ∈ D, a * s.secret k (s.store ω k) - s.share k h (s.store ω k) = z k
    have hE : s.Fixes D E := fun ω ω' e he k hk => e k hk ▸ he k hk
    have key : ∀ ω, w ω ≠ 0 → s.secret h (s.store ω h) = a → ((∀ k ∈ D, s.share h k (s.store ω h) = z k) ↔ E ω) :=
      fun ω h0 ha => forall₂_congr fun k hk => by
        rw [← ha, ← s.products ω h0 h k fun e => hh (e ▸ hk), add_sub_cancel_right]
    have e1 := s.hides_event hN hT hs h D hh (by omega) E hE a
    have e2 := s.next_partner hN hT hs hne D hh hj hd E hE a (z j)
    rw [← wt_congr fun ω h0 => and_congr_right fun ha => key ω h0 ha, ih hh (by omega)] at e1
    rw [wt_congr (E' := fun ω => s.secret h (s.store ω h) = a ∧ s.share h j (s.store ω h) = z j ∧ E ω) fun ω h0 =>
      and_congr_right fun ha => by rw [forall_mem_insert, key ω h0 ha], e2, sq, ← div_div, ← e1, div_div, ← pow_succ]

end PairStore

theorem pairsClaim : PairsClaim := by
  intro R _ _ N T Ω _ w s hw hT hN hs h
  have first : ∀ D : Finset (Fin N), h ∉ D → D.card = T - 1 → ∀ (a : R) (z : D → R),
      mass w (fun ω => (s.secret h (s.store ω h), fun j : D => s.share h j (s.store ω h))) (a, z) =
        1 / (Fintype.card R : ℝ) ^ T := by
    intro D hD hd a z
    have := s.uniform_shares hw hN hT hs h D hD hd.le a fun j => if hj : j ∈ D then z ⟨j, hj⟩ else 0
    rw [hd, Nat.sub_add_cancel hT] at this
    rw [mass_eq_wt, ← this]
    refine wt_congr fun ω _ => ?_
    rw [Prod.mk.injEq, funext_iff]
    exact and_congr_right fun _ => ⟨fun e j hj => by rw [dif_pos hj]; exact e ⟨j, hj⟩, fun e j => by
      rw [e j j.2, dif_pos j.2]⟩
  obtain ⟨D, hD, hd⟩ := exists_subset_card_eq (s := ({h} : Finset (Fin N))ᶜ) (n := T - 1) (by
    rw [card_compl, Fintype.card_fin, card_singleton]; omega)
  have hD' : h ∉ D := fun e => mem_compl.1 (hD e) (mem_singleton_self h)
  have top : ∀ k, mass w (fun ω => s.store ω h) k ≤ 1 / (Fintype.card R : ℝ) ^ T := fun k => by
    rw [← first D hD' hd (s.secret h k) fun j => s.share h j k, mass_eq_sum, mass_eq_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases e : s.store ω h = k
    · simp [e]
    · rw [if_neg e]
      split_ifs
      · exact hw.nonneg ω
      · exact le_rfl
  refine ⟨first, ?_, top⟩
  unfold H
  rw [← one_mul (T * Real.log _), ← hw.sum_one, sum_mul]
  refine sum_le_sum fun ω _ => ?_
  rcases (hw.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h0.le
    have := Real.log_le_log (pa_pos hw (fun ω => s.store ω h) h0) (top _)
    rw [one_div, Real.log_inv, Real.log_pow] at this
    linarith

end LowerBounds.CoinStores

end
