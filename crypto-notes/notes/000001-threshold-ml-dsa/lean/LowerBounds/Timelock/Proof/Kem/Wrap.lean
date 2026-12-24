import LowerBounds.Timelock.Proof.Kem.Coins
/-! A decryption that touches no authorized set breaks the wrap. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

variable {K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr O : Type*}


theorem sim_atMost (cts : Pb → Option Ct) : ∀ (P : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O) (n : ℕ), AtMost P n → AtMost (sim cts P) (2 * n)
  | .ret _, _, _ => trivial
  | .ask (.gen _) k, n, h => ⟨by have := h.1; omega, fun a => (sim_atMost cts (k a) _ (h.2 a)).mono (by omega)⟩
  | .ask (.cipher _ _) k, n, h => ⟨by have := h.1; omega, fun a => (sim_atMost cts (k a) _ (h.2 a)).mono (by omega)⟩
  | .ask (.session _ _) k, n, h => ⟨by have := h.1; omega, fun a => (sim_atMost cts (k a) _ (h.2 a)).mono (by omega)⟩
  | .ask (.dec x c) k, n, h => by
    have h0 := h.1
    rw [sim]
    refine ⟨by omega, fun a => ?_⟩
    cases a with
    | pk ek =>
      dsimp only
      split_ifs
      · exact ⟨by omega, fun a' => (sim_atMost cts (k a') _ (h.2 a')).mono (by omega)⟩
      · exact ⟨by omega, fun a' => (sim_atMost cts (k a') _ (h.2 a')).mono (by omega)⟩
    | ct _ => exact (sim_atMost cts (k _) _ (h.2 _)).mono (by omega)
    | key _ => exact (sim_atMost cts (k _) _ (h.2 _)).mono (by omega)
    | refused => exact (sim_atMost cts (k _) _ (h.2 _)).mono (by omega)

theorem sim_spec (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk) (ρ : Pb → Rho) (l : List Pb) :
    ∀ P : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O, (∀ q ∈ Tree.calls (answer Γ θ) P, ∀ ek, coinsOf q ≠ some (ek, ρ ek)) →
      Tree.run (answerWrap Γ θ ρ l) (sim (restrict l.toFinset (encapsulated (θ, ρ)).1) P) = Tree.run (answer Γ θ) P ∧
      ∀ ek, .inr ek ∈ Tree.calls (answerWrap Γ θ ρ l) (sim (restrict l.toFinset (encapsulated (θ, ρ)).1) P) →
        ∃ x ∈ xs (Tree.calls (answer Γ θ) P), Γ x = ek
  | .ret _, _ => ⟨rfl, fun _ h => by simp [sim, Tree.calls] at h⟩
  | .ask q k, h => by
    have ih := sim_spec Γ θ ρ l (k (answer Γ θ q)) fun q' hq' => h q' (by simp [Tree.calls, hq'])
    have hq := h q (by simp [Tree.calls])
    have hsub : ∀ x ∈ xs (Tree.calls (answer Γ θ) (k (answer Γ θ q))), x ∈ xs (Tree.calls (answer Γ θ) (.ask q k)) := fun x hx => by
      simp only [xs, Tree.calls, List.mem_filterMap, List.mem_cons] at hx ⊢
      obtain ⟨a, ha, hx⟩ := hx; exact ⟨a, Or.inr ha, hx⟩
    have hgam : ∀ x, answerWrap Γ θ ρ l (.inl (.gen x)) = .pk (Γ x) := fun x => by simp [answerWrap, Refused, coinsOf, answer]
    have easy : ¬ Refused Γ θ ρ l q → (∀ x c, q ≠ .dec x c) →
        sim (restrict l.toFinset (encapsulated (θ, ρ)).1) (.ask q k) = .ask (.inl q) (fun a => sim (restrict l.toFinset (encapsulated (θ, ρ)).1) (k a)) →
        Tree.run (answerWrap Γ θ ρ l) (sim (restrict l.toFinset (encapsulated (θ, ρ)).1) (.ask q k)) = Tree.run (answer Γ θ) (.ask q k) ∧
        ∀ ek, .inr ek ∈ Tree.calls (answerWrap Γ θ ρ l) (sim (restrict l.toFinset (encapsulated (θ, ρ)).1) (.ask q k)) →
          ∃ x ∈ xs (Tree.calls (answer Γ θ) (.ask q k)), Γ x = ek := fun hR _ e => by
      have ha : answerWrap Γ θ ρ l (.inl q) = answer Γ θ q := by simp [answerWrap, hR]
      rw [e]
      simp only [Tree.run, Tree.calls, ha, List.mem_cons, reduceCtorEq, false_or]
      exact ⟨ih.1, fun ek hek => by obtain ⟨x, hx, e⟩ := ih.2 ek hek; exact ⟨x, hsub x hx, e⟩⟩
    cases q with
    | gen x => exact easy (by simp [Refused, coinsOf]) (by simp) rfl
    | cipher e z => exact easy (by rintro (⟨ek, -, h⟩ | ⟨x, -, h⟩); exacts [hq ek h, by cases h]) (by simp) rfl
    | session e z => exact easy (by rintro (⟨ek, -, h⟩ | ⟨x, -, h⟩); exacts [hq ek h, by cases h]) (by simp) rfl
    | dec x c =>
      have hx : x ∈ xs (Tree.calls (answer Γ θ) (.ask (.dec x c) k)) := by simp [xs, Tree.calls, xOf]
      by_cases hc : restrict l.toFinset (encapsulated (θ, ρ)).1 (Γ x) = some c
      · have hl : Γ x ∈ l ∧ θ.1 (Γ x) (ρ (Γ x)) = c := by
          unfold restrict at hc; split_ifs at hc with h1
          exact ⟨List.mem_toFinset.1 h1, Option.some.inj hc⟩
        have ha : answerWrap Γ θ ρ l (.inr (Γ x)) = answer Γ θ (.dec x c) := by
          simp only [answerWrap, hl.1, if_true, answer, ← hl.2, decaps_enc]
        simp only [sim, Tree.run, Tree.calls, hgam, hc, if_true, ha, List.mem_cons, reduceCtorEq, false_or, Sum.inr.injEq]
        refine ⟨ih.1, fun ek hek => ?_⟩
        rcases hek with rfl | hek
        · exact ⟨x, hx, rfl⟩
        · obtain ⟨x', hx', e⟩ := ih.2 ek hek; exact ⟨x', hsub x' hx', e⟩
      · have hR : ¬ Refused Γ θ ρ l (.dec x c) := by
          rintro (⟨ek, -, h⟩ | ⟨x', h1, h2⟩)
          · simp [coinsOf] at h
          · cases h2; exact hc (by simp [restrict, encapsulated, h1])
        have ha : answerWrap Γ θ ρ l (.inl (.dec x c)) = answer Γ θ (.dec x c) := by simp [answerWrap, hR]
        simp only [sim, Tree.run, Tree.calls, hgam, hc, if_false, ha, List.mem_cons, reduceCtorEq, false_or]
        exact ⟨ih.1, fun ek hek => by obtain ⟨x', hx', e⟩ := ih.2 ek hek; exact ⟨x', hsub x' hx', e⟩⟩

namespace Scheme
variable (Z : Scheme K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr)

noncomputable def Pc (v : ℕ) (s : Θs) (mr : Msg × Rw) (d : (Pb → Ct) × (Pb → Sk)) : Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) Msg :=
  bind (Z.setupDerive s) fun po => Z.decrypt v po.1.1 (upTo po.1.2 v) (Z.keys v po.1.1 po.2) (Z.enc v po.1.1 (Z.keys v po.1.1 po.2) d mr)

theorem eta_cover (hmono : ∀ v p l s t, s ⊆ t → Z.auth v p l s → Z.auth v p l t) (v : ℕ) (Γ : K → Pb)
    (θ : Encaps Pb Rho Ct Sk × Θs) (c : (Pb → Rho) × Msg × Rw) (T : Finset Pb)
    (hT : ∀ x ∈ xs (Tree.calls (answer Γ θ.1) (Z.dec v Γ θ c)), Γ x ∈ (Z.list v Γ θ) → Γ x ∈ T)
    (h1 : Tree.run (answer Γ θ.1) (Z.dec v Γ θ c) = c.2.1) (h2 : ¬ Z.auth v (Z.pub Γ θ).1 (Z.list v Γ θ) T) :
    Z.WinsWrap (fun p rs l ct => sim ct.1 (Z.decrypt v p (upTo rs v) l ct)) v Γ θ c ∨ Hit Γ (Z.Pc v θ.2 c.2) (θ.1, c.1) := by
  by_cases hH : Hit Γ (Z.Pc v θ.2 c.2) (θ.1, c.1)
  · exact Or.inr hH
  left
  have hrun : Tree.run (answer Γ θ.1) (Z.setupDerive θ.2) = (Z.pub Γ θ, Z.out Γ θ) := by
    simp only [setupDerive, run_bind, Tree.run]; rfl
  have hno : ∀ q ∈ Tree.calls (answer Γ θ.1) (Z.dec v Γ θ c), ∀ ek, coinsOf q ≠ some (ek, c.1 ek) := fun q hq ek hd => by
    refine hH ⟨q, ?_, ek, hd⟩
    simp only [Pc, calls_bind, hrun]
    exact List.mem_append_right _ hq
  obtain ⟨s1, s2⟩ := sim_spec Γ θ.1 c.1 (Z.list v Γ θ) (Z.dec v Γ θ c) hno
  refine ⟨s1.trans h1, fun ha => h2 (hmono _ _ _ _ _ (fun ek hek => ?_) ha)⟩
  obtain ⟨hl, hq⟩ := mem_filter.1 hek
  obtain ⟨x, hx, rfl⟩ := s2 ek hq
  exact hT x hx (List.mem_toFinset.1 hl)
end Scheme

end LowerBounds.Timelock.Kem
