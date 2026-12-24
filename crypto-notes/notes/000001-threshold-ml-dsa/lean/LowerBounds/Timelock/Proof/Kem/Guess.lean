import LowerBounds.Timelock.Proof.Kem.Horizon
/-! A program seldom names a hidden secret key, and a one-time pad hides the message. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count
open scoped Classical

theorem first_hit {Ω Q A : Type*} [Fintype Ω] [Fintype A] (L : Ω → List Q) (nm : Q → Option A) (sec : Ω → A) (sw : A → Ω → Ω)
    (h1 : ∀ a ω, sw (sec ω) (sw a ω) = ω) (h2 : ∀ a ω, sec (sw a ω) = a)
    (h3 : ∀ ω t a, (∀ q ∈ (L ω).take t, nm q ≠ some (sec ω) ∧ nm q ≠ some a) → (L ω).take (t + 1) = (L (sw a ω)).take (t + 1))
    (N : ℕ) (hN : ∀ ω, (L ω).length ≤ N) (Ev : Ω → Prop) {iE : DecidablePred Ev} (hEv : ∀ ω, Ev ω → ∃ q ∈ L ω, nm q = some (sec ω)) :
    (univ.filter Ev).card * (Fintype.card A - N) ≤ N * Fintype.card Ω := by
  obtain ⟨E, hE'⟩ : ∃ E : ℕ → Finset Ω, ∀ t ω, ω ∈ E t ↔ ((L ω)[t]?).bind nm = some (sec ω) ∧ ∀ q ∈ (L ω).take t, nm q ≠ some (sec ω) :=
    ⟨fun t => univ.filter fun ω => ((L ω)[t]?).bind nm = some (sec ω) ∧ ∀ q ∈ (L ω).take t, nm q ≠ some (sec ω), fun t ω => by simp⟩
  have hsub : univ.filter Ev ⊆ (range N).biUnion E := by
    intro ω hω
    obtain ⟨q, hq, hd⟩ := hEv ω (mem_filter.1 hω).2
    have hex : ∃ i, ∃ h : i < (L ω).length, nm ((L ω)[i]) = some (sec ω) := by
      obtain ⟨i, hi, hqi⟩ := List.getElem_of_mem hq
      exact ⟨i, hi, by rw [hqi]; exact hd⟩
    obtain ⟨hlt, he⟩ := Nat.find_spec hex
    refine mem_biUnion.2 ⟨Nat.find hex, mem_range.2 (lt_of_lt_of_le hlt (hN ω)), (hE' _ _).2 ⟨?_, ?_⟩⟩
    · rw [List.getElem?_eq_getElem hlt]; exact he
    · intro q' hq' hd'
      obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq'
      rw [List.length_take] at hj
      refine Nat.find_min hex (lt_of_lt_of_le hj (min_le_left _ _)) ⟨lt_of_lt_of_le hj (min_le_right _ _), ?_⟩
      have e : (L ω)[j] = q' := by rw [← hqj, List.getElem_take]
      rw [e]; exact hd'
  have hE : ∀ t < N, (E t).card * (Fintype.card A - N) ≤ Fintype.card Ω := by
    intro t ht
    obtain ⟨S, hS⟩ : ∃ S : Finset (Ω × A), ∀ p, p ∈ S ↔ p.1 ∈ E t ∧ ∀ q ∈ (L p.1).take t, nm q ≠ some p.2 :=
      ⟨univ.filter fun p => p.1 ∈ E t ∧ ∀ q ∈ (L p.1).take t, nm q ≠ some p.2, fun p => by simp⟩
    have key : ∀ p ∈ S, ((L (sw p.2 p.1))[t]?).bind nm = some (sec p.1) := by
      intro p hp
      obtain ⟨a, b⟩ := (hS p).1 hp
      obtain ⟨a1, a2⟩ := (hE' _ _).1 a
      have := h3 p.1 t p.2 fun q hq => ⟨a2 q hq, b q hq⟩
      have e1 : (L p.1)[t]? = ((L p.1).take (t + 1))[t]? := by simp
      have e2 : (L (sw p.2 p.1))[t]? = ((L (sw p.2 p.1)).take (t + 1))[t]? := by simp
      rw [e2, ← this, ← e1, a1]
    have hinj : S.card ≤ Fintype.card Ω := by
      rw [← card_univ]
      refine card_le_card_of_injOn (fun p => sw p.2 p.1) (fun _ _ => mem_univ _) fun p hp p' hp' e => ?_
      have a := key p hp
      have b := key p' hp'
      dsimp only at e
      rw [e, b] at a
      refine Prod.ext ?_ (by rw [← h2 p.2 p.1, e, h2])
      rw [← h1 p.2 p.1, e, ← Option.some.inj a, h1]
    refine le_trans ?_ hinj
    have hfib : ∀ ω ∈ E t, Fintype.card A - N ≤ (S.filter fun p => p.1 = ω).card := by
      intro ω hω
      set B : Finset A := (((L ω).take t).filterMap nm).toFinset
      have hB : B.card ≤ N := (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (by rw [List.length_take]; omega))
      have h4 : (univ \ B).card ≤ (S.filter fun p => p.1 = ω).card := by
        refine card_le_card_of_injOn (fun a => (ω, a)) (fun a ha => ?_) fun a _ a' _ h => by simpa using h
        simp only [coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, mem_coe, true_and] at ha
        exact mem_coe.2 (mem_filter.2 ⟨(hS _).2 ⟨hω, fun q hq hd => ha (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨q, hq, hd⟩))⟩, rfl⟩)
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at h4
      omega
    calc _ = ∑ _ω ∈ E t, (Fintype.card A - N) := by simp
      _ ≤ ∑ ω ∈ E t, (S.filter fun p => p.1 = ω).card := sum_le_sum hfib
      _ ≤ ∑ ω, (S.filter fun p => p.1 = ω).card := sum_le_sum_of_subset (subset_univ _)
      _ = S.card := (card_eq_sum_card_fiberwise (f := Prod.fst) fun _ _ => mem_univ _).symm
  calc _ ≤ (∑ t ∈ range N, (E t).card) * (Fintype.card A - N) := Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ t ∈ range N, (E t).card * (Fintype.card A - N) := sum_mul _ _ _
    _ ≤ ∑ _t ∈ range N, Fintype.card Ω := sum_le_sum fun t ht => hE t (mem_range.1 ht)
    _ = _ := by simp

variable {K Pb Rho Ct Sk O : Type*}

theorem touch_count [Fintype K] [Fintype Pb] (θ : Encaps Pb Rho Ct Sk) (P : Pb → Tree (Query K Pb Rho Ct) (Answer Pb Ct Sk) O) (N : ℕ)
    (hN : ∀ y, AtMost (P y) N) :
    (∑ x0 : K, ∑ Γ ∈ Inj K Pb, if x0 ∈ xs (Tree.calls (answer Γ θ) (P (Γ x0))) then (1 : ℝ) else 0) * (Fintype.card K - N : ℕ) ≤
      N * ((Inj K Pb).card * Fintype.card K) := by
  have hmem : ∀ (Γ : Inj K Pb) (x a : K), Γ.1 ∘ Equiv.swap x a ∈ Inj K Pb := fun Γ x a =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 Γ.2).2.comp (Equiv.injective _)⟩
  have h := first_hit (Ω := Inj K Pb × K) (fun ω => Tree.calls (answer ω.1.1 θ) (P (ω.1.1 ω.2))) xOf Prod.snd
    (fun a ω => (⟨ω.1.1 ∘ Equiv.swap ω.2 a, hmem _ _ _⟩, a))
    (fun a ω => Prod.ext (Subtype.ext (funext fun z => by simp [Equiv.swap_comm a])) rfl) (fun _ _ => rfl)
    (fun ω t a hq => by
      have e : (ω.1.1 ∘ Equiv.swap ω.2 a) a = ω.1.1 ω.2 := by simp
      simp only [e]
      refine take_congr _ _ _ t fun q hq' => ?_
      obtain ⟨q1, q2⟩ := hq q hq'
      cases q with
      | gen x =>
        have hx1 : x ≠ ω.2 := fun h => q1 (by rw [h]; rfl)
        have hx2 : x ≠ a := fun h => q2 (by rw [h]; rfl)
        simp only [answer, Function.comp, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      | dec x c =>
        have hx1 : x ≠ ω.2 := fun h => q1 (by rw [h]; rfl)
        have hx2 : x ≠ a := fun h => q2 (by rw [h]; rfl)
        simp only [answer, Function.comp, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      | cipher _ _ => rfl
      | session _ _ => rfl)
    N (fun ω => (hN _).len _) (fun ω => ω.2 ∈ xs (Tree.calls (answer ω.1.1 θ) (P (ω.1.1 ω.2)))) (iE := fun _ => Classical.propDecidable _)
    fun ω h => List.mem_filterMap.1 h
  rw [card_filter, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_coe] at h
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [sum_comm] at h'
  refine le_trans (le_of_eq ?_) h'
  congr 1
  refine sum_congr rfl fun x0 _ => ?_
  exact (sum_coe_sort (Inj K Pb) (fun Γ => if x0 ∈ xs (Tree.calls (answer Γ θ) (P (Γ x0))) then (1 : ℝ) else 0)).symm

theorem otp_count {G : Type*} [AddCommGroup G] [Fintype G] [Fintype Pb] [Fintype Rho] (Γ : K → Pb) (C : Pb → Rho ↪ Ct)
    (ρ : Pb → Rho) (ek : Pb) (B : G → Tree (Query K Pb Rho Ct ⊕ Pb) (Answer Pb Ct G) G) :
    (∑ κ : Pb → Rho → G, ∑ M : G, if Tree.run (answerWrap Γ (C, κ) ρ [ek]) (B (M + κ ek (ρ ek))) = M ∧
      .inr ek ∉ Tree.calls (answerWrap Γ (C, κ) ρ [ek]) (B (M + κ ek (ρ ek))) then (1 : ℝ) else 0) ≤ Fintype.card (Pb → Rho → G) := by
  set sh : (Pb → Rho → G) → G → Pb → Rho → G := fun κ δ => Function.update κ ek (Function.update (κ ek) (ρ ek) (κ ek (ρ ek) + δ))
  have agree : ∀ κ δ (q : Query K Pb Rho Ct ⊕ Pb), q ≠ .inr ek → answerWrap Γ (C, κ) ρ [ek] q = answerWrap Γ (C, sh κ δ) ρ [ek] q := by
    intro κ δ q hq
    have hsh : ∀ e z, ¬ (e = ek ∧ z = ρ ek) → sh κ δ e z = κ e z := fun e z h => by
      by_cases he : e = ek
      · subst he; simp [sh, Function.update_of_ne (show z ≠ ρ e from fun hz => h ⟨rfl, hz⟩)]
      · simp [sh, Function.update_of_ne he]
    rcases q with q | e
    · have hR : Refused Γ (C, sh κ δ) ρ [ek] q ↔ Refused Γ (C, κ) ρ [ek] q := Iff.rfl
      simp only [answerWrap, hR]
      split_ifs with hr
      · rfl
      cases q with
      | gen _ => rfl
      | cipher _ _ => rfl
      | session e z => simp only [answer]; rw [hsh e z fun h => hr (Or.inl ⟨ek, by simp, by simp [coinsOf, h.1, h.2]⟩)]
      | dec x c =>
        simp only [answer]
        by_cases hc : ∃ z, C (Γ x) z = c
        · obtain ⟨z, rfl⟩ := hc
          rw [decaps_enc (C, κ), decaps_enc (C, sh κ δ)]
          exact congrArg (fun s => Answer.key (some s)) (hsh _ z fun h => hr (Or.inr ⟨x, by simp [h.1], by rw [h.2, h.1]⟩)).symm
        · simp only [decaps, dif_neg hc]
    · have : e ≠ ek := fun h => hq (by rw [h])
      simp [answerWrap, this]
  obtain ⟨W, hW⟩ : ∃ W : Finset ((Pb → Rho → G) × G), ∀ p, p ∈ W ↔ Tree.run (answerWrap Γ (C, p.1) ρ [ek]) (B (p.2 + p.1 ek (ρ ek))) = p.2 ∧
      .inr ek ∉ Tree.calls (answerWrap Γ (C, p.1) ρ [ek]) (B (p.2 + p.1 ek (ρ ek))) :=
    ⟨univ.filter fun p => Tree.run (answerWrap Γ (C, p.1) ρ [ek]) (B (p.2 + p.1 ek (ρ ek))) = p.2 ∧
      .inr ek ∉ Tree.calls (answerWrap Γ (C, p.1) ρ [ek]) (B (p.2 + p.1 ek (ρ ek))), fun p => by simp⟩
  have out : ∀ p ∈ W, ∀ δ, Tree.run (answerWrap Γ (C, sh p.1 δ) ρ [ek]) (B (p.2 - δ + sh p.1 δ ek (ρ ek))) = p.2 := by
    intro p hp δ
    obtain ⟨a, b⟩ := (hW p).1 hp
    have e : p.2 - δ + sh p.1 δ ek (ρ ek) = p.2 + p.1 ek (ρ ek) := by simp [sh]
    rw [e, ← (Tree.run_congr _ _ _ fun q hq => agree p.1 δ q fun h => b (h ▸ hq)).1, a]
  have hc : (W ×ˢ (univ : Finset G)).card ≤ Fintype.card ((Pb → Rho → G) × G) := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun r => (sh r.1.1 r.2, r.1.2 - r.2)) (fun _ _ => mem_univ _) fun r hr r' hr' e => ?_
    have a := out r.1 (mem_product.1 hr).1 r.2
    have b := out r'.1 (mem_product.1 hr').1 r'.2
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2, b] at a
    have hδ : r.2 = r'.2 := by have := e.2; rw [← a] at this; exact sub_right_injective this
    refine Prod.ext (Prod.ext (funext fun x => funext fun z => ?_) a.symm) hδ
    have := congrFun (congrFun e.1 x) z
    by_cases hx : x = ek
    · subst hx
      by_cases hz : z = ρ x
      · subst hz; simpa [sh, hδ] using this
      · simpa [sh, Function.update_of_ne hz] using this
    · simpa [sh, Function.update_of_ne hx] using this
  rw [card_product, card_univ, Fintype.card_prod] at hc
  have h2 := Nat.le_of_mul_le_mul_right hc Fintype.card_pos
  have e : (∑ κ : Pb → Rho → G, ∑ M : G, if Tree.run (answerWrap Γ (C, κ) ρ [ek]) (B (M + κ ek (ρ ek))) = M ∧
      .inr ek ∉ Tree.calls (answerWrap Γ (C, κ) ρ [ek]) (B (M + κ ek (ρ ek))) then (1 : ℝ) else 0) = W.card := by
    rw [← Fintype.sum_prod_type', sum_boole]; congr 2; ext p; simp [hW]
  rw [e]; exact_mod_cast h2

end LowerBounds.Timelock.Kem
