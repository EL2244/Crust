import LowerBounds.Copies.Proof.Count
/-! # The scheduler's strategies -/
namespace LowerBounds.Copies
open Finset Function
variable {P : Type} [DecidableEq P]

/-- The schedule that runs `A` first and then follows `R`. -/
def cons (A : Finset P) (R : ℕ → Finset P) : ℕ → Finset P
  | 0 => A
  | n + 1 => R n

/-- `Blocks` after the history `h`. -/
def BlocksFrom (rule : Rule P) (h : List (Finset P)) (R : ℕ → Finset P) (V : ℕ) : Prop :=
  ∀ i < V, ∀ E ∈ rule (h ++ (List.range i).map R), ¬ E ⊆ (Ico i V).biUnion R

theorem ran_cons (A : Finset P) (R : ℕ → Finset P) (V : ℕ) :
    (Ico 0 (V + 1)).biUnion (cons A R) = A ∪ (Ico 0 V).biUnion R := by
  ext x
  simp only [mem_biUnion, mem_Ico, mem_union, Nat.zero_le, true_and]
  constructor
  · rintro ⟨_ | j, hj, hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨j, by omega, hx⟩
  · rintro (hx | ⟨j, hj, hx⟩)
    · exact ⟨0, by omega, hx⟩
    · exact ⟨j + 1, by omega, hx⟩

theorem blocks_cons {rule : Rule P} {h : List (Finset P)} {A : Finset P} {R : ℕ → Finset P} {V : ℕ}
    (h0 : ∀ E ∈ rule h, ¬ E ⊆ A ∪ (Ico 0 V).biUnion R) (h1 : BlocksFrom rule (h ++ [A]) R V) :
    BlocksFrom rule h (cons A R) (V + 1) := by
  rintro (_ | i) hi E hE
  · rw [ran_cons]; exact h0 E (by simpa using hE)
  · have e : (Ico (i + 1) (V + 1)).biUnion (cons A R) = (Ico i V).biUnion R := by
      ext x
      simp only [mem_biUnion, mem_Ico]
      constructor
      · rintro ⟨_ | j, hj, hx⟩
        · omega
        · exact ⟨j, by omega, hx⟩
      · rintro ⟨j, hj, hx⟩
        exact ⟨j + 1, by omega, hx⟩
    rw [e]
    refine h1 i (by omega) E ?_
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hE
    simpa [cons, comp_def] using hE

omit [DecidableEq P] in
theorem live_cons {T : ℕ} {A : Finset P} {R : ℕ → Finset P} (hA : T ≤ #A) (hR : Live T R) : Live T (cons A R)
  | 0 => hA
  | n + 1 => hR n

/-- A strategy from an invariant: `D` is the family of sets that may still run without finishing a batch. -/
theorem play [Fintype P] {T : ℕ} (hT : T ≤ Fintype.card P) (rule : Rule P) (Good : ℕ → Set (Finset P) → Prop)
    (h0 : ∀ D, Good 0 D → ∅ ∈ D)
    (h1 : ∀ V D h, Good (V + 1) D → ∃ A, T ≤ #A ∧ Good V {U | A ∪ U ∈ D ∧ ∀ E ∈ rule h, ¬ E ⊆ A ∪ U}) :
    ∀ V D h, Good V D → ∃ R, Live T R ∧ (Ico 0 V).biUnion R ∈ D ∧ BlocksFrom rule h R V
  | 0, D, h, hD => ⟨fun _ => univ, fun _ => hT, by simpa using h0 D hD, fun _ hi => by omega⟩
  | V + 1, D, h, hD => by
    obtain ⟨A, hA, hG⟩ := h1 V D h hD
    obtain ⟨R, hL, hU, hB⟩ := play hT rule Good h0 h1 V _ (h ++ [A]) hG
    exact ⟨cons A R, live_cons hA hL, ran_cons A R V ▸ hU.1, blocks_cons hU.2 hB⟩

theorem pause [Fintype P] {T : ℕ} {rule : Rule P} (hr : ∀ h, ∃ x, ∀ E ∈ rule h, x ∈ E) :
    ∀ V (h : List (Finset P)) (S : Finset P), T + #S + V ≤ Fintype.card P →
      ∃ R, Live T R ∧ Antitone R ∧ R 0 ⊆ Sᶜ ∧ BlocksFrom rule h R V
  | 0, h, S, hS => ⟨fun _ => Sᶜ, fun _ => by rw [card_compl]; omega, antitone_const, subset_rfl, fun _ hi => by omega⟩
  | V + 1, h, S, hS => by
    obtain ⟨x, hx⟩ := hr h
    have := card_insert_le x S
    obtain ⟨R, hL, hA, h0, hB⟩ := pause (T := T) hr V (h ++ [(insert x S)ᶜ]) (insert x S) (by omega)
    refine ⟨cons (insert x S)ᶜ R, live_cons ((hL 0).trans (card_le_card h0)) hL, antitone_nat_of_succ_le ?_,
      compl_subset_compl.2 (subset_insert x S), blocks_cons (fun E hE hs => ?_) hB⟩
    · rintro (_ | n)
      · exact h0
      · exact hA (Nat.le_succ n)
    · have hs' : E ⊆ (insert x S)ᶜ :=
        hs.trans (union_subset subset_rfl (biUnion_subset.2 fun j _ => subset_trans (hA (Nat.zero_le j)) h0))
      exact mem_compl.1 (hs' (hx E hE)) (mem_insert_self x S)

theorem named : Named := fun N T f hf hT => by
  refine ⟨fun rule hr => ?_, named_upper N T f hf hT⟩
  obtain ⟨R, hL, hA, -, hB⟩ := pause (T := T) hr (N - T) [] ∅ (by simp; omega)
  exact ⟨R, hL, hA, hB⟩

theorem halve {T f u : ℕ} (hf : f < T) {rule : Rule P} (hr : ∀ h, Tied f u (rule h)) {C : Finset P} (hC : #C = f) :
    ∀ V (h : List (Finset P)) (G : Finset P), Disjoint C G → (u + 1) ^ V * (T - f) ≤ #G →
      ∃ R, Live T R ∧ Antitone R ∧ R 0 ⊆ C ∪ G ∧ BlocksFrom rule h R V
  | 0, h, G, hd, hG => ⟨fun _ => C ∪ G, fun _ => by
      rw [card_union_of_disjoint hd]; rw [pow_zero] at hG; omega, antitone_const,
      subset_rfl, fun _ hi => by omega⟩
  | V + 1, h, G, hd, hG => by
    obtain ⟨part, h1, h2⟩ := exists_parts G (u + 1) ((u + 1) ^ V * (T - f)) (by rw [← mul_assoc, ← pow_succ']; exact hG)
    obtain ⟨b, hb⟩ : ∃ b, ∀ E ∈ rule h, ¬ E ⊆ C ∪ part b := by
      by_contra hc
      push Not at hc
      choose E hE hs using hc
      refine hr h E hE C hC.le fun i j hij x hx => ?_
      rcases mem_union.1 (hs i (mem_inter.1 hx).1) with h3 | h3
      · exact h3
      · exact (mem_union.1 (hs j (mem_inter.1 hx).2)).resolve_right (disjoint_left.1 (h2 hij) h3)
    have hd' : Disjoint C (part b) := hd.mono_right (h1 b).1
    obtain ⟨R, hL, hA, h0, hB⟩ := halve hf hr hC V (h ++ [C ∪ part b]) (part b) hd' (h1 b).2.ge
    refine ⟨cons (C ∪ part b) R, live_cons ((hL 0).trans (card_le_card h0)) hL, antitone_nat_of_succ_le ?_,
      union_subset_union_right (h1 b).1, blocks_cons (fun E hE hs => hb E hE (hs.trans ?_)) hB⟩
    · rintro (_ | n)
      · exact h0
      · exact hA (Nat.le_succ n)
    · exact union_subset subset_rfl (biUnion_subset.2 fun j _ => subset_trans (hA (Nat.zero_le j)) h0)

theorem clocked : Clocked := fun N T f u hf hT _ => by
  refine ⟨fun rule hr V hV => ?_, clocked_upper N T f u hT⟩
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := f) (by simp; omega)
  obtain ⟨R, hL, hA, -, hB⟩ := halve hf hr hC V [] Cᶜ disjoint_compl_right (by simpa [card_compl, hC] using hV)
  exact ⟨R, hL, hA, hB⟩

section Harris
variable {α : Type} [DecidableEq α] [Fintype α]

omit [DecidableEq α] in
theorem total_size (H : Finset (Finset α)) (r : ℕ) :
    r * #H ≤ ∑ W ∈ H, #W + ∑ s ∈ range r, (r - s) * (Fintype.card α).choose s := by
  have h1 : ∑ W ∈ H, (r - #W) ≤ ∑ s ∈ range r, (r - s) * (Fintype.card α).choose s := by
    rw [← sum_filter_of_ne (p := fun W => #W ∈ range r) fun W _ h => by simp; omega, ← sum_fiberwise_of_maps_to
      (g := card) (t := range r) fun W hW => (mem_filter.1 hW).2]
    refine sum_le_sum fun s _ => ?_
    rw [sum_congr rfl fun W hW => by rw [(mem_filter.1 hW).2], sum_const, smul_eq_mul, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    rw [← card_univ, ← card_powersetCard]
    exact card_le_card fun W hW => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hW).2⟩
  calc r * #H = ∑ _W ∈ H, r := by simp [mul_comm]
    _ ≤ ∑ W ∈ H, (#W + (r - #W)) := sum_le_sum fun W _ => by omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

theorem exists_heavy [Nonempty α] (H : Finset (Finset α)) {m : ℕ} (hm : m ≤ #H) :
    ∃ y, shrink (Fintype.card α) m ≤ #{W ∈ H | y ∈ W} := by
  obtain ⟨y, -, hy⟩ := exists_max_image univ (fun y => #{W ∈ H | y ∈ W}) univ_nonempty
  refine ⟨y, Finset.sup_le fun r _ => ?_⟩
  have h1 : ∑ W ∈ H, #W = ∑ x, #{W ∈ H | x ∈ W} := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun W _ => by simp
  have h2 : ∑ x, #{W ∈ H | x ∈ W} ≤ Fintype.card α * #{W ∈ H | y ∈ W} := by
    simpa using sum_le_card_nsmul univ _ _ hy
  have h3 := total_size H r
  have h4 := Nat.mul_le_mul_left r hm
  have h5 : 0 < Fintype.card α := Fintype.card_pos
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h5).2 ?_)
  rw [Nat.succ_mul, mul_comm _ (Fintype.card α)]
  omega

/-- One round: take away an intersecting upper family, which leaves half, and pass to the sets that may join `y`. -/
theorem harris_step [Nonempty α] {D Q : Finset (Finset α)} (hD : IsLowerSet (D : Set (Finset α)))
    (hQ : IsUpperSet (Q : Set (Finset α))) (hI : (Q : Set (Finset α)).Intersecting) {m : ℕ} (hm : 2 * m ≤ #D) :
    ∃ y, 2 * shrink (Fintype.card α) m ≤ #{W : Finset α | insert y W ∈ D \ Q} := by
  have h1 := hD.card_inter_le_finset hQ
  have h2 := hI.card_le
  rw [Fintype.card_finset] at h2
  have h3 : 2 * #(D ∩ Q) ≤ #D := by
    refine Nat.le_of_mul_le_mul_left (c := 2 ^ Fintype.card α) ?_ (by positivity)
    nlinarith
  have h4 := card_sdiff_add_card_inter D Q
  obtain ⟨y, hy⟩ := exists_heavy (D \ Q) (m := m) (by omega)
  refine ⟨y, ?_⟩
  set S := {W ∈ D \ Q | y ∈ W}
  have h5 : #(S.image (erase · y)) = #S := card_image_of_injOn fun W hW W' hW' e => by
    rw [← insert_erase (mem_filter.1 hW).2, ← insert_erase (mem_filter.1 hW').2]; exact congrArg _ e
  have h6 : Disjoint S (S.image (erase · y)) := disjoint_left.2 fun W hW hW' => by
    obtain ⟨W', -, rfl⟩ := mem_image.1 hW'
    exact notMem_erase y W' (mem_filter.1 hW).2
  refine le_trans (by rw [card_union_of_disjoint h6]; omega) (card_le_card (s := S ∪ S.image (erase · y)) ?_)
  intro W hW
  simp only [mem_filter, mem_univ, true_and]
  rcases mem_union.1 hW with h | h
  · rw [insert_eq_of_mem (mem_filter.1 h).2]; exact (mem_filter.1 h).1
  · obtain ⟨W', hW', rfl⟩ := mem_image.1 h
    rw [insert_erase (mem_filter.1 hW').2]; exact (mem_filter.1 hW').1
end Harris

theorem unclocked_lower (N f V : ℕ) (hf : f < N) (hV : 0 < (shrink (N - f))^[V] (2 ^ (N - f - 1))) (rule : Rule (Fin N))
    (hr : ∀ h, Tied f 1 (rule h)) : ∃ R, Live (f + 1) R ∧ Blocks rule R V := by
  classical
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := f) (by simp; omega)
  let α := {x : Fin N // x ∉ C}
  have hα : Fintype.card α = N - f := by simp [α, hC]
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  let cut : Finset (Fin N) → Finset α := fun U => U.subtype _
  have mem : ∀ U (x : α), x ∈ cut U ↔ x.1 ∈ U := fun U x => mem_subtype
  obtain ⟨R, hL, -, hB⟩ := play (T := f + 1) (by simpa) rule
    (fun V D => ∃ (F : Finset (Finset α)) (m : ℕ), IsLowerSet (F : Set (Finset α)) ∧ 2 * m ≤ #F ∧
      0 < (shrink (N - f))^[V] m ∧ ∀ U, cut U ∈ F → U ∈ D)
    (fun D ⟨F, m, h1, h2, h3, h4⟩ => by
      obtain ⟨W, hW⟩ : F.Nonempty := card_pos.1 (by simp at h3; omega)
      exact h4 _ (h1 (show cut ∅ ≤ W from fun x hx => by simpa using (mem _ _).1 hx) hW))
    (fun V D h ⟨F, m, h1, h2, h3, h4⟩ => by
      let Q : Finset (Finset α) := {W | ∃ E ∈ rule h, cut E ⊆ W}
      have hU : IsUpperSet (Q : Set (Finset α)) := fun W W' hW hq => by
        simp only [Q, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
        obtain ⟨E, hE, hs⟩ := hq
        exact ⟨E, hE, hs.trans hW⟩
      have hI : (Q : Set (Finset α)).Intersecting := fun W hW W' hW' hd => by
        simp only [Q, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hW hW'
        obtain ⟨E, hE, hs⟩ := hW
        obtain ⟨E', hE', hs'⟩ := hW'
        refine (hr h).two hE hE' hC.le fun x hx => by_contra fun hc => ?_
        exact disjoint_left.1 hd (hs ((mem _ ⟨x, hc⟩).2 (mem_inter.1 hx).1)) (hs' ((mem _ _).2 (mem_inter.1 hx).2))
      obtain ⟨y, hy⟩ := harris_step h1 hU hI h2
      have hcut : ∀ U, cut (insert y.1 C ∪ U) = insert y (cut U) := fun U => by
        ext x
        have := x.2
        rw [mem_insert, mem, mem, mem_union, mem_insert, Subtype.ext_iff]
        tauto
      refine ⟨insert y.1 C, by rw [card_insert_of_notMem y.2, hC], _, _, fun W W' hW hq => ?_, hα ▸ hy, h3,
        fun U hU' => ?_⟩
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_sdiff] at hq ⊢
        exact ⟨h1 (insert_subset_insert y hW) hq.1, fun h => hq.2 (hU (insert_subset_insert y hW) h)⟩
      · simp only [mem_filter, mem_univ, true_and, mem_sdiff, ← hcut] at hU'
        exact ⟨h4 _ hU'.1, fun E hE hs => hU'.2 (mem_filter.2 ⟨mem_univ _, E, hE, subtype_mono hs⟩)⟩)
    V Set.univ [] ⟨univ, _, fun _ _ _ _ => mem_univ _, by
      rw [card_univ, Fintype.card_finset, hα, ← pow_succ']; exact (congrArg _ (by omega)).le, hV, fun _ _ => trivial⟩
  exact ⟨R, hL, hB⟩

theorem unclockedLower : UnclockedLower := by
  refine ⟨unclocked_lower, ?_⟩
  simp only [show shrink = fun g m => (range (g + 1)).sup fun r => (r * m - ∑ s ∈ range r, (r - s) *
    (g.descFactorial s / s.factorial) + g - 1) / g from by
      funext g m; simp only [shrink, Nat.choose_eq_descFactorial_div_factorial]]
  decide +kernel
end LowerBounds.Copies
