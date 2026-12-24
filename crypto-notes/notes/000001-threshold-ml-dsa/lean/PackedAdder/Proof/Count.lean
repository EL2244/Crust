import PackedAdder.Proof.Pads
import Mathlib.Tactic.Linarith

/-! # The count under condition (O) -/

namespace PackedAdder

open Finset

section Triangular

variable {G X : Type} [Fintype G] [Fintype X]

open Classical in
/-- A triangular system: if the choices at `l` read only places of lower rank and number `n l`, the
solutions number `∏ n l`. The count runs over a set `s` of places that is closed downward, with a fixed
value `x₀` elsewhere. -/
theorem triangular_aux (ρ : G → ℕ) (C : G → (G → X) → X → Prop) (n : G → ℕ) (x₀ : G → X)
    (hC : ∀ l f f', (∀ l', ρ l' < ρ l → f l' = f' l') → C l f = C l f')
    (hn : ∀ l f, (univ.filter (C l f)).card = n l) (s : Finset G) :
    (univ.filter fun f : G → X => (∀ l ∈ s, C l f (f l)) ∧ ∀ l ∉ s, f l = x₀ l).card
      = ∏ l ∈ s, n l := by
  induction s using Finset.induction_on_max_value ρ with
  | empty =>
    simp only [notMem_empty, not_false_eq_true, forall_const, prod_empty, IsEmpty.forall_iff]
    rw [card_eq_one]
    exact ⟨x₀, by ext f; simp [funext_iff]⟩
  | insert a s ha hmax ih =>
    have hup : ∀ (f : G → X) (v : X), ∀ l ∈ insert a s, C l (Function.update f a v) = C l f := by
      intro f v l hl
      refine hC l _ _ fun l' hl' => Function.update_of_ne ?_ _ _
      rintro rfl
      rcases mem_insert.1 hl with rfl | h
      · exact lt_irrefl _ hl'
      · exact absurd (hmax l h) (not_le.2 hl')
    rw [prod_insert ha, ← ih, mul_comm, ← smul_eq_mul, ← sum_const,
      card_eq_sum_card_fiberwise (f := fun f => Function.update f a (x₀ a))
        (t := univ.filter fun f : G → X => (∀ l ∈ s, C l f (f l)) ∧ ∀ l ∉ s, f l = x₀ l)]
    · refine sum_congr rfl fun g hg => ?_
      simp only [mem_filter, mem_univ, true_and] at hg
      rw [← hn a g]
      refine card_bij (fun f _ => f a) ?_ ?_ ?_
      · intro f hf
        simp only [mem_filter, mem_univ, true_and] at hf ⊢
        rw [← hf.2, hup f _ a (mem_insert_self _ _)]
        exact hf.1.1 a (mem_insert_self _ _)
      · intro f hf f' hf' e
        simp only [mem_filter, mem_univ, true_and] at hf hf'
        funext l
        by_cases hl : l = a
        · rw [hl, e]
        · have := congrFun (hf.2.trans hf'.2.symm) l
          simpa [Function.update_of_ne hl] using this
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        refine ⟨Function.update g a v, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨⟨fun l hl => ?_, fun l hl => ?_⟩, ?_⟩
        · rw [hup g v l hl]
          rcases mem_insert.1 hl with rfl | h
          · simpa using hv
          · rw [Function.update_of_ne (by rintro rfl; exact ha h)]
            exact hg.1 l h
        · rw [mem_insert, not_or] at hl
          rw [Function.update_of_ne hl.1]
          exact hg.2 l hl.2
        · rw [Function.update_idem, ← hg.2 a ha, Function.update_eq_self]
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      refine ⟨fun l hl => ?_, fun l hl => ?_⟩
      · rw [hup f _ l (mem_insert_of_mem hl), Function.update_of_ne (by rintro rfl; exact ha hl)]
        exact hf.1 l (mem_insert_of_mem hl)
      · by_cases e : l = a
        · rw [e, Function.update_self]
        · rw [Function.update_of_ne e]
          exact hf.2 l (by simp [e, hl])

theorem triangular [Nonempty X] (ρ : G → ℕ) (C : G → (G → X) → X → Prop) (n : G → ℕ)
    (hC : ∀ l f f', (∀ l', ρ l' < ρ l → f l' = f' l') → C l f = C l f')
    (hn : ∀ l f, Nat.card {v // C l f v} = n l) :
    Nat.card {f : G → X // ∀ l, C l f (f l)} = ∏ l, n l := by
  classical
  rw [← triangular_aux ρ C n (fun _ => Classical.arbitrary X) hC (fun l f => by
    rw [← hn l f, Nat.card_eq_fintype_card, Fintype.card_subtype]) univ, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext f
  simp

end Triangular

section Order

variable {S I G : Type} [DecidableEq S] {m : ℕ} {p : Program S I G m} {H : Finset S}

/-- The order of solving: operands come before their gate, and the other summands of an output come
before the gate that serves it. -/
theorem exists_order [Fintype G] (acyclic : ∀ l, ¬ p.Reads l l) (many : Fin m → Prop) (g : Fin m → G)
    (hg : ∀ k, many k → p.Serves H k (g k)) :
    ∃ ρ : G → ℕ, (∀ l l', p.Reads l l' → ρ l' < ρ l) ∧
      ∀ k, many k → ∀ l ∈ (p.out k).gates, l ≠ g k → ρ l < ρ (g k) := by
  classical
  let depth : G → ℕ := fun l => (univ.filter (p.Reads l)).card
  have hdepth : ∀ l l', p.Reads l l' → depth l' < depth l := fun l l' h =>
    card_lt_card ⟨fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h.trans ha, fun hs => acyclic l' (by simpa using hs (by simpa using h))⟩
  have hD : ∀ l, depth l ≤ Fintype.card G := fun l => card_le_univ _
  let A : Fin m → G → Prop := fun k l => ∃ k' ≤ k, ∃ l' ∈ (p.out k').gates, l' = l ∨ p.Reads l' l
  have hA : ∀ k l l', p.Reads l l' → A k l → A k l' := by
    rintro k l l' h ⟨k', hk, a, ha, rfl | e⟩
    · exact ⟨k', hk, a, ha, Or.inr h⟩
    · exact ⟨k', hk, a, ha, Or.inr (e.trans h)⟩
  have hin : ∀ k k', k ≤ k' → ∀ l ∈ (p.out k).gates, A k' l :=
    fun k k' h l hl => ⟨k, h, l, hl, Or.inl rfl⟩
  have hout : ∀ k k', many k → k' < k → ¬ A k' (g k) := by
    rintro k k' hk h ⟨j, hj, a, ha, e⟩
    have := (hg k hk).fresh j (hj.trans_lt h) a ha
    tauto
  have hread : ∀ k l, many k → p.Reads l (g k) → ¬ A k l := by
    rintro k l hk h ⟨j, hj, a, ha, e⟩
    have hr : p.Reads a (g k) := e.elim (fun e => e ▸ h) fun e => e.trans h
    rcases hj.lt_or_eq with hj | rfl
    · exact ((hg k hk).fresh j hj a ha).2 hr
    · by_cases hag : a = g j
      · exact acyclic _ (hag ▸ hr)
      · exact (hg j hk).unread a ha hag hr
  let stage : G → ℕ := fun l => (univ.filter fun k => ¬ A k l).card
  have hle : ∀ l l', (∀ k, A k l → A k l') → stage l' ≤ stage l := fun l l' h =>
    card_le_card fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact fun a => hk (h k a)
  have hlt : ∀ l l', (∀ k, A k l → A k l') → ∀ k, A k l' → ¬ A k l → stage l' < stage l :=
    fun l l' h k h1 h2 => card_lt_card ⟨fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact fun a => hk (h k a), fun hs => by
        have := hs (show k ∈ univ.filter fun k => ¬ A k l by simpa using h2)
        simp only [mem_filter, mem_univ, true_and] at this
        exact this h1⟩
  let last : G → ℕ := fun l => if ∃ k, many k ∧ l = g k then Fintype.card G + 1 else depth l
  have hlast : ∀ l, last l ≤ Fintype.card G + 1 := fun l => by
    have := hD l
    simp only [last]
    split_ifs <;> omega
  have step : ∀ l l', (∀ k, A k l → A k l') → (∀ k, many k → l' = g k → ¬ A k l) →
      depth l' < last l → stage l' * (Fintype.card G + 2) + last l'
        < stage l * (Fintype.card G + 2) + last l := by
    intro l l' h1 h2 h3
    by_cases hs : ∃ k, many k ∧ l' = g k
    · obtain ⟨k, hk, e⟩ := hs
      have := hlt l l' h1 k (hin k k le_rfl l' (e ▸ (hg k hk).summand)) (h2 k hk e)
      have := hlast l'
      nlinarith
    · have e : last l' = depth l' := if_neg hs
      have := Nat.mul_le_mul_right (Fintype.card G + 2) (hle l l' h1)
      omega
  refine ⟨fun l => stage l * (Fintype.card G + 2) + last l, fun l l' h => ?_, fun k hk l hl hne => ?_⟩
  · refine step l l' (fun k => hA k l l' h) (fun k hk e => hread k l hk (e ▸ h)) ?_
    have := hdepth l l' h
    have := hD l
    simp only [last]
    split_ifs <;> omega
  · refine step (g k) l (fun j hj => hin k j (not_lt.1 fun e => hout k j hk e hj) l hl)
      (fun j hj e => hout k j hk ?_) ?_
    · rcases lt_trichotomy j k with h | rfl | h
      · exact h
      · exact absurd e hne
      · exact absurd e ((hg j hj).fresh k h l hl).1
    · have e : last (g k) = Fintype.card G + 1 := if_pos ⟨k, hk, rfl⟩
      have := hD l
      omega

theorem reach_mem {l : G} {i j : S} (hi : i ∈ p.group l ∩ H) (h : (p.graph l H).Reachable i j) :
    j ∈ p.group l ∩ H := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hi
  | tail _ hbc _ =>
    obtain ⟨-, h | h⟩ := joins_adj.1 hbc
    · exact mem_inter.2 ⟨p.holds l (mem_union_right _ (mem_inter.1 h.2).1), (mem_inter.1 h.2).2⟩
    · exact mem_inter.2 ⟨p.holds l (mem_union_left _ (mem_inter.1 h.1).1), (mem_inter.1 h.1).2⟩

theorem Program.Serves.group_eq {k : Fin m} {l : G} (h : p.Serves H k l) :
    p.group l ∩ H = p.owners (p.out k) ∩ H := by
  refine Subset.antisymm (fun a ha => ?_) fun a ha => mem_inter.2 ⟨h.within ha, (mem_inter.1 ha).2⟩
  exact mem_inter.2 ⟨mem_union_right _ (mem_biUnion.2 ⟨l, h.summand, (mem_inter.1 ha).1⟩),
    (mem_inter.1 ha).2⟩

variable [Fintype S] {W : Type} [AddCommGroup W]

theorem members_subset {l : G} {h : S} (hh : h ∈ p.group l ∩ H) :
    members ((p.graph l H).connectedComponentMk h) ⊆ p.group l ∩ H := fun _ ha =>
  reach_mem hh (SimpleGraph.ConnectedComponent.exact (mem_members.1 ha).symm)

theorem Program.Serves.members_eq {k : Fin m} {l : G} (hs : p.Serves H k l) {h : S}
    (hh : h ∈ p.group l ∩ H) :
    members ((p.graph l H).connectedComponentMk h) = p.owners (p.out k) ∩ H := by
  refine Subset.antisymm (hs.group_eq ▸ members_subset hh) fun a ha => mem_members.2 ?_
  exact SimpleGraph.ConnectedComponent.sound (hs.joined a ha h (hs.group_eq ▸ hh))

/-- The bits `v` at the gate `l` have the sums `e` on the components. -/
def Sums (p : Program S I G m) (H : Finset S) (l : G) (e : (p.graph l H).ConnectedComponent → W)
    (v : S → W) : Prop :=
  (∀ h ∉ p.group l ∩ H, v h = 0) ∧ ∀ h ∈ p.group l ∩ H,
    ∑ h' ∈ members ((p.graph l H).connectedComponentMk h), v h'
      = e ((p.graph l H).connectedComponentMk h)

theorem card_sums [Fintype W] (p : Program S I G m) (H : Finset S) (l : G) :
    ∃ N, 0 < N ∧ ∀ e : (p.graph l H).ConnectedComponent → W, Nat.card {v // Sums p H l e v} = N := by
  classical
  obtain ⟨N, hN, h⟩ := fibre (D := S → W) (fun v => ∀ h ∉ p.group l ∩ H, v h = 0)
    (fun v (h : ↥(p.group l ∩ H)) =>
      ∑ h' ∈ members ((p.graph l H).connectedComponentMk h), v h')
    (fun _ _ => rfl) (fun a b ha hb h hh => by simp [ha h hh, hb h hh])
    (fun a ha h hh => by simp [ha h hh]) (fun a b => by funext h; simp [sum_add_distrib])
  refine ⟨N, hN, fun e => ?_⟩
  have := h (fun h => e ((p.graph l H).connectedComponentMk h)) (Sums p H l e) True
    (fun v => and_congr_right fun _ => by simp only [funext_iff, Subtype.forall])
    ⟨fun _ => ⟨fun h => if h ∈ p.group l ∩ H then spread e h else 0, fun h hh => if_neg hh,
      fun h hh => by
        rw [sum_congr rfl fun a ha => if_pos (members_subset hh ha)]
        exact sum_spread e _⟩, fun _ => trivial⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, this, if_pos trivial]

end Order

theorem countUnderO : CountUnderO := by
  intro S I G W _ _ _ _ _ m p H acyclic hO
  classical
  let many : Fin m → Prop := fun k => 2 ≤ (p.owners (p.out k) ∩ H).card
  by_cases hG : Nonempty G
  swap
  · have hm : ∀ k, ¬ many k := fun k hk => hG ⟨(hO k hk).choose⟩
    have : IsEmpty G := not_nonempty_iff.1 hG
    refine ⟨1, one_pos, fun y τ hτ => ?_⟩
    have hz : ∀ k, τ k = 0 := fun k => by
      rw [← hτ (fun l => isEmptyElim l) (fun l => isEmptyElim l) k]
      simp [eq_empty_of_isEmpty (p.out k).gates]
    have hrow : ∀ lam, (∀ k, y.Row lam k) ↔ ∀ k, ∑ h ∈ p.owners (p.out k) ∩ H, y.t k h = τ k := by
      intro lam
      refine forall_congr' fun k => ?_
      simp only [System.Row, eq_empty_of_isEmpty (p.out k).gates, sum_empty, hz]
      refine ⟨fun h => sum_eq_zero fun a ha => (h a ha).symm, fun h a ha => ?_⟩
      rw [sum_eq_single_of_mem a ha fun b hb hne =>
        absurd (one_lt_card.2 ⟨b, hb, a, ha, hne⟩) (hm k)] at h
      exact h.symm
    simp only [hrow, IsEmpty.forall_iff, true_and]
    split_ifs with h <;> simp [h]
  have hg' : ∀ k, ∃ l, many k → p.Serves H k l := fun k => by
    by_cases hk : many k
    · exact (hO k hk).imp fun _ h _ => h
    · exact ⟨hG.some, fun h => absurd h hk⟩
  choose g hg using hg'
  have ginj : ∀ k k', many k → many k' → g k = g k' → k = k' := by
    intro k k' hk hk' e
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd e ((hg k' hk').fresh k h _ (hg k hk).summand).1
    · exact h
    · exact absurd e.symm ((hg k hk).fresh k' h _ (hg k' hk').summand).1
  obtain ⟨ρ, hρ, hρ'⟩ := exists_order acyclic many g hg
  choose N hN hcard using card_sums (W := W) p H
  refine ⟨∏ l, if ∃ k, many k ∧ l = g k then 1 else N l,
    prod_pos fun l _ => by split_ifs <;> simp [hN l], fun y τ hτ => ?_⟩
  have hσ : ∀ l f f', (∀ l', ρ l' < ρ l → f l' = f' l') → y.σ l f = y.σ l f' :=
    fun l f f' h => y.σ_reads l f f' fun l' hl' => h l' (hρ l l' hl')
  -- a solution on the gates of low rank extends to all gates
  have extend : ∀ (lam : G → S → W) (r : ℕ), (∀ l, ρ l < r → y.Gate lam l) →
      ∃ lam', (∀ l, y.Gate lam' l) ∧ ∀ l, ρ l < r → lam' l = lam l := by
    intro lam r hl
    have := triangular ρ (fun l f v => if ρ l < r then v = lam l else Sums p H l (y.σ l f) v)
      (fun l => if ρ l < r then 1 else N l) (fun l f f' h => by rw [hσ l f f' h])
      (fun l f => by
        split_ifs
        · simp
        · exact hcard l _)
    obtain ⟨⟨f, hf⟩⟩ := (Nat.card_pos_iff.1 (this ▸ prod_pos fun l _ => by
      split_ifs <;> simp [hN l])).1
    have low : ∀ l, ρ l < r → f l = lam l := fun l h => by simpa [h] using hf l
    refine ⟨f, fun l => ?_, low⟩
    by_cases h : ρ l < r
    · have a : Sums p H l (y.σ l lam) (lam l) := hl l h
      rw [← low l h, ← hσ l f lam fun l' hl' => low l' (hl'.trans h)] at a
      exact a
    · have a := hf l
      rw [if_neg h] at a
      exact a
  split_ifs with hsum
  swap
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro lam - ⟨h1, h2⟩
    exact hsum fun k => by rw [← hτ lam h1 k]; exact sum_congr rfl fun h hh => (h2 k h hh).symm
  let target : Fin m → (G → S → W) → S → W := fun k f h =>
    if h ∈ p.owners (p.out k) ∩ H then y.t k h - ∑ l ∈ (p.out k).gates.erase (g k), f l h else 0
  have htar : ∀ k, many k → ∀ f f', (∀ l', ρ l' < ρ (g k) → f l' = f' l') →
      target k f = target k f' := by
    intro k hk f f' h
    funext a
    simp only [target]
    rw [sum_congr rfl fun l hl => congrFun (h l (hρ' k hk l (mem_erase.1 hl).2 (mem_erase.1 hl).1)) a]
  have hsplit : ∀ k, many k → ∀ (f : G → S → W) (h : S), ∑ l ∈ (p.out k).gates, f l h
      = f (g k) h + ∑ l ∈ (p.out k).gates.erase (g k), f l h :=
    fun k hk f h => (add_sum_erase _ (fun l => f l h) (hg k hk).summand).symm
  rw [← triangular ρ (fun l f v => if ∃ k, many k ∧ l = g k then
      ∀ k, many k → l = g k → v = target k f else Sums p H l (y.σ l f) v) _ ?_ ?_,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  · congr 1
    ext lam
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ l
      split_ifs with hs
      · rintro k hk rfl
        funext a
        simp only [target]
        split_ifs with ha
        · rw [← h2 k a ha, hsplit k hk, add_sub_cancel_right]
        · exact (h1 (g k)).1 a ((hg k hk).group_eq ▸ ha)
      · exact h1 l
    · intro hC
      have hk' : ∀ k, many k → lam (g k) = target k lam := fun k hk => by
        have := hC (g k)
        rw [if_pos ⟨k, hk, rfl⟩] at this
        exact this k hk rfl
      have hgate : ∀ r l, ρ l < r → y.Gate lam l := by
        intro r
        induction r with
        | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
        | succ r ih =>
          intro l hl
          by_cases hs : ∃ k, many k ∧ l = g k
          swap
          · have := hC l
            rwa [if_neg hs] at this
          obtain ⟨k, hk, rfl⟩ := hs
          obtain ⟨f, hf, low⟩ := extend lam (ρ (g k)) fun l' h => ih l' (by omega)
          refine ⟨fun a ha => ?_, fun a ha => ?_⟩
          · rw [hk' k hk]
            exact if_neg ((hg k hk).group_eq ▸ ha)
          · rw [← hσ _ f lam low, ← (hf (g k)).2 a ha, (hg k hk).members_eq ha, hk' k hk,
              ← htar k hk f lam low]
            have e := hτ f hf k
            rw [← hsum k, sum_congr rfl fun a _ => hsplit k hk f a, sum_add_distrib] at e
            rw [sum_congr rfl fun a ha => (if_pos ha : target k f a = _), sum_sub_distrib, ← e,
              add_sub_cancel_right]
      have h1 : ∀ l, y.Gate lam l := fun l => hgate _ l (Nat.lt_succ_self _)
      refine ⟨h1, fun k a ha => ?_⟩
      by_cases hk : many k
      · rw [hsplit k hk, hk' k hk]
        simp only [target]
        rw [if_pos ha, sub_add_cancel]
      · have one : ∀ b ∈ p.owners (p.out k) ∩ H, b ≠ a → False := fun b hb hne =>
          hk (one_lt_card.2 ⟨b, hb, a, ha, hne⟩)
        have e := (hτ lam h1 k).trans (hsum k).symm
        rwa [sum_eq_single_of_mem a ha fun b hb hne => (one b hb hne).elim,
          sum_eq_single_of_mem a ha fun b hb hne => (one b hb hne).elim] at e
  · intro l f f' h
    funext v
    split_ifs with hs
    · refine propext (forall_congr' fun k => forall_congr' fun hk => forall_congr' fun e => ?_)
      rw [htar k hk f f' (e ▸ h)]
    · rw [hσ l f f' h]
  · intro l f
    split_ifs with hs
    · obtain ⟨k, hk, rfl⟩ := hs
      have : ∀ v, (∀ k', many k' → g k = g k' → v = target k' f) ↔ v = target k f :=
        fun v => ⟨fun h => h k hk rfl, fun h k' hk' e => ginj k k' hk hk' e ▸ h⟩
      simp [this]
    · exact hcard l _

end PackedAdder
