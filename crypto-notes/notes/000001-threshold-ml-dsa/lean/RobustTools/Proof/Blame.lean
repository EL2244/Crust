import RobustTools.Statement.Blame
import RobustTools.Proof.Keys
import RobustTools.Proof.WordsSpan
import RobustTools.Proof.EntriesForm
import SeedEngine.Proof.Pads
import SeedEngine.Proof.CoversWords
/-! The steps of the search after a check that fails. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets Slots Triple signed lag)
open SeedEngine.Proof

namespace Blame
variable {H K B : Type} [CommRing K] {π : Points H K} {f : ℕ} {C P : Finset H} {pt : B → H → K} {said : List ℕ → H → K}

theorem lies_sum {I : Type} {S : Set H} (T : Finset I) (e : K) (c : I → K) {y : I → H → K} (h : ∀ i, Lies π S f (y i)) :
    Lies π S f fun l => e + ∑ i ∈ T, c i * y i l := by
  induction T using Finset.induction_on with
  | empty => simpa using Lies.const π S f e
  | insert a T ha ih => exact (ih.add ((h a).const_mul (c a))).congr fun l _ => by rw [sum_insert ha]; ring

theorem lies_cut (h : ∀ b, Lies π Set.univ f (pt b)) (w : Cut K B) : Lies π Set.univ f (w.point pt) := by
  induction w with
  | basic b => exact h b
  | sum e n c part ih => exact lies_sum univ e c ih

theorem root {w : Cut K B} {path : List ℕ} (t : w.Truthful C pt said path) {l : H} (hl : l ∉ C) : said path l = w.point pt l := by
  cases w
  exacts [t l hl, t.1 l hl]

theorem names (h : ∀ b, Lies π Set.univ f (pt b)) (w : Cut K B) (path : List ℕ) (t : w.Truthful C pt said path)
    (no : ¬ Lies π P f (said path)) : ∃ l ∈ P ∩ C, w.blame π f P pt said path = some l := by
  induction w generalizing path with
  | basic b =>
    have k : ∃ l ∈ P, said path l ≠ pt b l := by
      by_contra c
      push Not at c
      exact no (((h b).subset (Set.subset_univ _)).congr fun l hl => (c l hl).symm)
    exact ⟨k.choose, mem_inter.2 ⟨k.choose_spec.1, by_contra fun c => k.choose_spec.2 (t _ c)⟩, dif_pos k⟩
  | sum e n c part ih =>
    by_cases k : ∃ l ∈ P, said path l ≠ e + ∑ i, c i * said (i.val :: path) l
    · refine ⟨k.choose, mem_inter.2 ⟨k.choose_spec.1, by_contra fun a => k.choose_spec.2 ?_⟩, dif_pos k⟩
      rw [t.1 _ a, Cut.point]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [root (t.2 i) a])
    · have k' : ∃ i : Fin n, ¬ Lies π P f (said (i.val :: path)) := by
        by_contra a
        push Not at a k
        exact no ((lies_sum univ e c a).congr fun l hl => (k l hl).symm)
      obtain ⟨l, a, b⟩ := ih k'.choose _ (t.2 _) k'.choose_spec
      exact ⟨l, a, (dif_neg k).trans ((dif_pos k').trans b)⟩

/-- The values of the polynomial with zeros on all slots and outside a set of more than `κ` senders form a word. -/
theorem decode_word {R σ : Type} [CommRing R] [Fintype σ] {π : Points H R} (S : Slots π σ) {M B : Finset H} (hB : B ⊆ M)
    (hc : Fintype.card σ < #B) : S.decode M (S.word M B) = 0 := funext fun s => by
  let z : R[X] := (∏ s, (X - Polynomial.C (S.a s))) * ∏ l ∈ M \ B, (X - Polynomial.C (π.x l))
  have hz : S.word M B = fun j => z.eval (π.x j) := funext fun j => by simp [z, Slots.word, eval_prod]
  have hd : z.degree < #M := by
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
    have := card_sdiff_add_card_eq_card hB
    have a := (natDegree_prod_le (univ : Finset σ) _).trans (sum_le_card_nsmul _ _ 1 fun s _ => natDegree_X_sub_C_le (S.a s))
    have b := (natDegree_prod_le (M \ B) _).trans (sum_le_card_nsmul _ _ 1 fun l _ => natDegree_X_sub_C_le (π.x l))
    rw [card_univ, smul_eq_mul] at a
    rw [smul_eq_mul] at b
    omega
  rw [Cover.decode_eq, hz, Cover.through_eval π hd, eval_mul, eval_prod, prod_eq_zero (mem_univ s) (by simp), zero_mul, Pi.zero_apply]

section Levels
variable {σ Λ : Type} [Fintype σ] [CommRing Λ] {ν : ℕ → Λ} {s₀ : σ}
/-- One level multiplies the difference of the summed claims and `Z` by the weight of node 0. -/
theorem level (c : Triple σ Λ) {b : ℕ} (B : ℕ) (hb : 1 ≤ b) (g γ : ℕ → Λ) (z : Λ) (h : ∀ m ∈ Ico 1 (2 * b - 1), γ m = g m) :
    ∑ m ∈ range (2 * b - 1), lag ν (2 * b - 1) m z * γ m - ∑ s, (c.next ν b B s₀ g z).Z s =
      lag ν (2 * b - 1) 0 z * (∑ m ∈ range b, γ m - ∑ s, c.Z s) := by
  have e₁ : ∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * γ m = ∑ m ∈ Ico 1 (2 * b - 1), lag ν (2 * b - 1) m z * g m :=
    sum_congr rfl fun m hm => by rw [h m hm]
  have e₂ : ∑ m ∈ Ico 1 b, γ m = ∑ m ∈ Ico 1 b, g m := sum_congr rfl fun m hm => h m (by simp only [mem_Ico] at hm ⊢; omega)
  simp only [Triple.next, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
  rw [range_eq_Ico, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * b - 1), sum_eq_sum_Ico_succ_bot (by omega : 0 < b), e₁, e₂]
  ring

theorem levels (bs : List ℕ) (b₀ : ℕ) (hb : ∀ b ∈ b₀ :: bs, 1 ≤ b) (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ) (Γ : ℕ → ℕ → Λ)
    (kept : ∀ i < bs.length + 1, ∀ m ∈ Ico 1 (2 * (b₀ :: bs).getD i 0 - 1), Γ i m = (step i).1 m)
    (link : ∀ i, i + 1 < bs.length + 1 → ∑ m ∈ range ((b₀ :: bs).getD (i + 1) 0), Γ (i + 1) m =
      ∑ m ∈ range (2 * (b₀ :: bs).getD i 0 - 1), lag ν (2 * (b₀ :: bs).getD i 0 - 1) m (step i).2 * Γ i m)
    (zero : ∑ m ∈ range b₀, Γ 0 m - ∑ s, c.Z s = 0) :
    ∑ m ∈ range (2 * (b₀ :: bs).getD bs.length 0 - 1), lag ν (2 * (b₀ :: bs).getD bs.length 0 - 1) m (step bs.length).2 * Γ bs.length m =
      ∑ s, (Triple.levels ν s₀ (b₀ :: bs) c step).Z s := by
  induction bs generalizing b₀ c step Γ with
  | nil =>
    have := level (ν := ν) (s₀ := s₀) c 1 (hb b₀ (by simp)) (step 0).1 (Γ 0) (step 0).2 (kept 0 one_pos)
    rw [zero, mul_zero, sub_eq_zero] at this
    exact this
  | cons b₁ bs ih =>
    have := level (ν := ν) (s₀ := s₀) c (b₁ :: bs).prod (hb b₀ (by simp)) (step 0).1 (Γ 0) (step 0).2 (kept 0 (by omega))
    rw [zero, mul_zero] at this
    exact ih b₁ (fun b h => hb b (List.mem_cons_of_mem _ h)) _ (fun i => step (i + 1)) (fun i => Γ (i + 1))
      (fun i hi => kept (i + 1) (by simpa using hi)) (fun i hi => link (i + 1) (by simpa using hi))
      ((congrArg (· - _) (link 0 (by simp))).trans this)
end Levels
end Blame
open Blame

theorem fitNames : FitNames := fun H K B _ π f C P pt said w path hC hP h t => by
  refine ⟨fun ⟨g, h1, h2⟩ l hl => ?_, names h w path t⟩
  obtain ⟨g₀, k1, k2⟩ := lies_cut h w
  obtain rfl := fit_eq π hC hP h1 k1 fun l hl hl' => by rw [h2 l hl, k2 l trivial, root t hl']
  rw [← h2 l hl, k2 l trivial]

theorem partsName : PartsName := fun I J A _ _ S q x h => by
  by_contra c
  push Not at c
  exact h ((sum_fiberwise S q x).symm.trans (sum_eq_zero fun j _ => c j))

theorem padsName : PadsName := fun H A _ _ S m t pad h => by
  by_contra c
  push Not at c
  refine h ((sum_congr rfl c.1).trans ?_)
  let w : Sym2 H → A := Sym2.lift ⟨fun j l => if j ∈ S ∧ l ∈ S then pad j l else 0, fun j l => by
    by_cases k : j ∈ S ∧ l ∈ S
    · simp only [k, and_self, if_true, c.2 j k.1 l k.2]
    · exact (if_neg k).trans (if_neg fun a => k a.symm).symm⟩
  rw [sum_add_distrib, add_eq_left, ← Pad.sum_signed S w]
  exact sum_congr rfl fun j hj => sum_congr rfl fun l hl => by simp [w, hj, mem_of_mem_erase hl]

theorem coversName : CoversName := fun H R σ _ _ π T M family m t w s hF h => by
  by_contra c
  push Not at c
  let v (B : Finset H) : R := if k : B.Nonempty then w k.choose B else 0
  have e (j) (_ : j ∈ M) : T.cover M family (w j) j = T.cover M family v j := sum_congr rfl fun B hB => by
    have k : B.Nonempty := ⟨j, (mem_filter.1 hB).2⟩
    simp only [v, dif_pos k, c.2 B (mem_filter.1 hB).1 j (mem_filter.1 hB).2 _ k.choose_spec]
  have z : T.decode M (T.cover M family v) = 0 := (Cover.decode_congr T fun _ hj => Cover.cover_eq T v hj).trans
    (Cover.decode_sum T family v fun B hB => decode_word T (hF B hB).1 (hF B hB).2)
  refine h ?_
  rw [Cover.decode_congr T fun j hj => (c.1 j hj).trans (congrArg _ (e j hj)), Cover.decode_add, z, add_zero]

theorem tallyNames : TallyNames := fun H K S I _ _ _ _ π T f d s₁ P b Δ Δ₀ r w => by
  refine ⟨fun h => by_contra fun c => ?_, fun hd hΔ h => by_contra fun c => ?_⟩
  · push Not at c
    exact h ((sum_congr rfl c).trans ((wordForm H K S π T f P {s₁} r r).2.1.1 s₁ (mem_singleton_self _)))
  · push Not at c
    obtain ⟨U, -, hU⟩ := exists_between (f := f) (D := ∅) (W := P) (empty_subset _) (Nat.zero_le _) (by omega)
    rw [((entryForm_of wordForm H K S I π T f d s₁ ∅ P U ∅ b Δ Δ₀ r).2 hd hΔ).2] at h
    exact h (sum_eq_zero fun i _ => by rw [c i, mul_zero])

theorem levelsName : LevelsName := fun σ Λ _ _ ν s₀ bs c step Γ ne hb => by
  obtain ⟨b₀, bs, rfl⟩ := List.exists_cons_of_ne_nil ne
  intro d b out kept link last h zero
  refine h ?_
  rw [sum_sub_distrib, ← last, sub_eq_zero]
  exact levels bs b₀ hb c step Γ kept link zero

end RobustTools.Proof
