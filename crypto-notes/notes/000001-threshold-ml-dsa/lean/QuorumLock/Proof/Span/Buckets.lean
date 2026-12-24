import QuorumLock.Proof.Span.Fractions
import QuorumLock.Proof.Span.RankCount
/-! # Few multipliers fix all others -/
open Polynomial Finset
open scoped BigOperators

namespace QuorumLock.Poles

theorem exists_top_aux {G : Type} [DecidableEq G] (c : G → ℕ) :
    ∀ (k : ℕ) (U : Finset G), U.card = k → ∀ t ≤ k,
      ∃ Gs ⊆ U, Gs.card = t ∧ t * ∑ g ∈ U, c g ≤ k * ∑ g ∈ Gs, c g := by
  intro k
  induction k with
  | zero =>
    intro U hU t ht
    refine ⟨∅, Finset.empty_subset _, by simp; omega, by simp; omega⟩
  | succ k ih =>
    intro U hU t ht
    by_cases htk : t = k + 1
    · exact ⟨U, subset_rfl, by omega, by rw [htk]⟩
    · have hne : U.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨g0, hg0, hmin⟩ := Finset.exists_min_image U c hne
      have hU' : (U.erase g0).card = k := by rw [Finset.card_erase_of_mem hg0]; omega
      obtain ⟨Gs, hsub, hcard, hle⟩ := ih (U.erase g0) hU' t (by omega)
      refine ⟨Gs, hsub.trans (Finset.erase_subset _ _), hcard, ?_⟩
      have hsplit : ∑ g ∈ U, c g = c g0 + ∑ g ∈ U.erase g0, c g := (Finset.add_sum_erase _ _ hg0).symm
      have hlow : t * c g0 ≤ ∑ g ∈ Gs, c g := by
        rw [← hcard, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun g hg => hmin g (Finset.mem_of_mem_erase (hsub hg))
      rw [hsplit]; nlinarith

theorem exists_top {G : Type} [Fintype G] [DecidableEq G] (c : G → ℕ) (t : ℕ) (ht : t ≤ Fintype.card G) :
    ∃ Gs : Finset G, Gs.card = t ∧ t * ∑ g, c g ≤ Fintype.card G * ∑ g ∈ Gs, c g := by
  obtain ⟨Gs, _, h1, h2⟩ := exists_top_aux c _ univ rfl t ht
  exact ⟨Gs, h1, h2⟩

variable {F : Type} [Field F] [DecidableEq F]

theorem Lm_congr {K : ℕ} {φ φ' : Fin K → RatFunc F} {m : ℕ} (h : ∀ i : Fin K, (i : ℕ) < m → φ i = φ' i) :
    Lm φ m = Lm φ' m := by
  unfold Lm
  exact Finset.lcm_congr rfl fun i hi => by rw [h i (by simpa using hi)]

noncomputable def prof {ι G : Type} {K D : ℕ} {x : ι → F} {H : G → Fin K → F} {S : Finset (Option ι)}
    {grp : Option ι → G} (w : Wit K D x H S grp) : Fin K → ℕ := fun j => dd w.φ (j + 1) - dd w.φ j

variable [Fintype F] {ι G : Type} [DecidableEq ι] {K D : ℕ} {x : ι → F} {S : Finset (Option ι)} {grp : Option ι → G}

theorem inj_bucket [Fintype G] [DecidableEq G] {H H' : G → Fin K → F} (w : Wit K D x H S grp) (w' : Wit K D x H' S grp)
    (hinj : Set.InjOn (point x) S) (hS : S.Nonempty) (hN : S.card ≤ 2 * D)
    (hcover : ∀ g, ∃ a ∈ S, grp a = g) (e : Fin K → ℕ) (he : prof w = e) (he' : prof w' = e)
    (Gs : Fin K → Finset G)
    (hGs : ∀ j, Gs j = univ ∨ partialSum e j + e j + 1 ≤ (S.filter (fun a => grp a ∈ Gs j)).card)
    (hag : ∀ j, ∀ g ∈ Gs j, H g j = H' g j) : H = H' := by
  have key : ∀ m, ∀ j : Fin K, (j : ℕ) < m → ∀ g, H g j = H' g j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj g
      by_cases hjm : (j : ℕ) < m
      · exact ih j hjm g
      have hjm' : (j : ℕ) = m := by omega
      have hφ : ∀ i : Fin K, (i : ℕ) < j → w.φ i = w'.φ i := fun i hi =>
        wit_phi_eq w w' hinj hS hN i fun a _ => ih i (by omega) (grp a)
      have hL : Lm w.φ j = Lm w'.φ j := Lm_congr hφ
      rcases hGs j with hu | hcnt
      · exact hag j g (by rw [hu]; exact Finset.mem_univ _)
      obtain ⟨A, ιp, hA, hι, hnz, hval⟩ := w.step hS j
      obtain ⟨A', ιp', hA', hι', hnz', hval'⟩ := w'.step hS j
      have hd : dd w.φ (j + 1) = partialSum e j := by
        rw [← he]; exact (partialSum_profile w.φ j).symm
      have hd' : dd w'.φ (j + 1) = partialSum e j := by
        rw [← he']; exact (partialSum_profile w'.φ j).symm
      have hej : dd w.φ (j + 1) - dd w.φ j = e j := by rw [← he]; rfl
      have hej' : dd w'.φ (j + 1) - dd w'.φ j = e j := by rw [← he']; rfl
      rw [hL] at hnz hval
      have fix := LowRank.fractions_agree (F := F) hinj grp (A := A) (A' := A') (l := Lm w'.φ j) (eps := ιp) (eps' := ιp')
        (Dk := partialSum e j) (e := e j) (by omega) (by omega) (by omega) (by omega)
        (fun g => H g j) (fun g => H' g j)
        (fun a ha => ⟨(hnz' a ha).1, (hnz a ha).2, (hnz' a ha).2⟩) hval hval' (Gs j) (hag j) hcnt
      obtain ⟨a, ha, rfl⟩ := hcover g
      exact fix a ha
  funext g j
  exact key (j + 1) j (by omega) g

end QuorumLock.Poles
