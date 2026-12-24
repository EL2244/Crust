import MoulinMajority.Proof.Selection.MidNote
import MoulinMajority.Proof.Selection.Path
import MoulinMajority.Proof.Selection.SkewUse
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

abbrev ends (l : List (Finset (Party G))) : Finset (Party G) := l.foldr (· ∪ ·) ∅

theorem mem_take_snoc {α : Type} (o r : List α) (a : α) (s : ℕ) (h : o.length < s) : a ∈ ((o ++ [a]) ++ r).take s := by
  rw [List.append_assoc, List.take_append]
  apply List.mem_append_right
  obtain ⟨k, hk⟩ : ∃ k, s - o.length = k + 1 := ⟨s - o.length - 1, by omega⟩
  rw [hk]; simp

theorem apart_take_stable (l l' : List (Finset (Party G))) (q : Finset (Party G) → Bool) (s : ℕ)
    (hs : s ≤ (apart l).length) (hq : ∀ d ∈ (apart l).take s, q d) :
    (apart (l.filter q ++ l')).take s = (apart l).take s := by
  have key : ∀ (l o : List (Finset (Party G))), o.length ≤ s → s ≤ (l.foldl apartStep o).length →
      (∀ d ∈ (l.foldl apartStep o).take s, q d) →
      ((l.filter q).foldl apartStep o).take s = (l.foldl apartStep o).take s ∧
        s ≤ ((l.filter q).foldl apartStep o).length := by
    intro l
    induction l with
    | nil => intro o _ h _; exact ⟨rfl, by simpa using h⟩
    | cons a l ih =>
      intro o ho h1 h2
      simp only [List.foldl_cons] at h1 h2
      by_cases hqa : q a
      · simp only [List.filter_cons_of_pos hqa, List.foldl_cons]
        by_cases hlen : (apartStep o a).length ≤ s
        · exact ih _ hlen h1 h2
        · have hch : apartStep o a = o ++ [a] := by
            unfold apartStep at hlen ⊢; split_ifs at hlen ⊢ with hx
            · rfl
            · omega
          have hso : s = o.length := by rw [hch] at hlen; simp at hlen; omega
          obtain ⟨r1, hr1, -⟩ := foldl_apart_prefix l (apartStep o a)
          obtain ⟨r2, hr2, -⟩ := foldl_apart_prefix (l.filter q) (apartStep o a)
          rw [hr1, hr2, hch, hso]
          constructor <;> simp
      · simp only [List.filter_cons_of_neg hqa, List.foldl_cons]
        by_cases hx : ∀ x ∈ o, Disjoint a x
        · have hch : apartStep o a = o ++ [a] := by unfold apartStep; rw [if_pos hx]
          rw [hch] at h1 h2 ⊢
          obtain ⟨r1, hr1, -⟩ := foldl_apart_prefix l (o ++ [a])
          have hso : s ≤ o.length := by
            by_contra hlt; push Not at hlt
            rw [hr1] at h2
            exact hqa (h2 a (mem_take_snoc o r1 a s hlt))
          have hso' : s = o.length := le_antisymm hso ho
          obtain ⟨r2, hr2, -⟩ := foldl_apart_prefix (l.filter q) o
          rw [hr1, hr2, hso']
          constructor <;> simp
        · have hch : apartStep o a = o := by unfold apartStep; rw [if_neg hx]
          rw [hch] at h1 h2 ⊢
          exact ih o ho h1 h2
  obtain ⟨h1, h2⟩ := key l [] (Nat.zero_le _) hs hq
  have e1 : apart (l.filter q ++ l') = l'.foldl apartStep (apart (l.filter q)) := by
    rw [apart_eq, List.foldl_append]; rfl
  obtain ⟨r, hr, -⟩ := foldl_apart_prefix l' (apart (l.filter q))
  have h2' : s ≤ (apart (l.filter q)).length := h2
  rw [e1, hr, List.take_append_of_le_length h2']
  exact h1

theorem count_not_fall (P Nw : List (Finset (Party G))) (M D : Finset (Party G)) (h2 : ∀ e ∈ P, #e ≤ 2) :
    #M + (apart (among P M)).length ≤ #(M ∪ D) + (apart (among (P ++ Nw) (M ∪ D))).length :=
  count_mono P Nw M D h2

structure Ledger (ρ : ℕ) (K : Finset (Party G)) (p : Selector G) (D fam : List (Finset (Party G))) : Prop where
  stable : D = (apart (among p.disputes p.marked)).take (#(G.members ρ) - G.threshold ρ - #K)
  len : D.length = #(G.members ρ) - G.threshold ρ - #K
  mem : ∀ A ∈ fam, Disjoint A (ends D) ∧ ((∃ x ∈ p.marked, A = {x}) ∨ A ∈ p.disputes)
  skewed : ∀ i (hi : i < fam.length), ∃ B : Finset (Party G), #B ≤ 2 * #K - (#(G.members ρ) - G.threshold ρ) ∧ Disjoint fam[i] B ∧
    ∀ h (hh : h < i), ¬ Disjoint fam[h] B

def RegAcc (ρ : ℕ) (K : Finset (Party G)) (r : ℕ) (p : Selector G) : Prop :=
  ((apart (among p.disputes p.marked)).length < #(G.members ρ) - G.threshold ρ - #K ∧ r ≤ p.count) ∨
  ∃ D fam, Ledger ρ K p D fam ∧ r ≤ #(G.members ρ) - G.threshold ρ - #K + fam.length

theorem regAcc_le {L K : Finset (Party G)} {p : Selector G} {r : ℕ} (hLK : L ⊆ K) (hI : p.Inv ρ L)
    (hmK : p.marked ⊆ K) (hK : #K ≤ #(G.members ρ) - G.threshold ρ) (hsk : #(G.members ρ) - G.threshold ρ < 2 * #K) (h : RegAcc ρ K r p) :
    r ≤ (#(G.members ρ) - G.threshold ρ - #K) + (2 * #K - (#(G.members ρ) - G.threshold ρ) + 2).choose 2 - 1 := by
  have hC : 2 * #K - (#(G.members ρ) - G.threshold ρ) + 1 ≤ (2 * #K - (#(G.members ρ) - G.threshold ρ) + 2).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  rcases h with ⟨-, hr⟩ | ⟨D, fam, hl, hr⟩
  · have hA := pairs_le (M := L \ p.marked) (apart (among p.disputes p.marked)) (apart_pairwise _) fun e he => by
      obtain ⟨he, hd⟩ := mem_among.1 ((apart_sublist _).subset he)
      obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 (hI.pairs e he).2.2
      exact not_disjoint_iff.2 ⟨i, hie, mem_sdiff.2 ⟨hiL, disjoint_left.1 hd hie⟩⟩
    have h1 := card_sdiff_add_card L p.marked
    have h2 := card_le_card (union_subset hLK hmK)
    unfold Selector.count at hr
    omega
  · have hDsub : D.Sublist (apart (among p.disputes p.marked)) := by rw [hl.stable]; exact List.take_sublist _ _
    have hDmem : ∀ d ∈ D, d ∈ p.disputes := fun d hd => (mem_among.1 ((apart_sublist _).subset (hDsub.subset hd))).1
    have hDL : D.length ≤ #(L ∩ ends D) := liars_in_pairs (L := L) D ((apart_pairwise _).sublist hDsub) fun d hd =>
      (hI.pairs d (hDmem d hd)).2.2
    have hKD : #(L ∩ ends D) ≤ #(K ∩ ends D) := card_le_card (inter_subset_inter_right hLK)
    have hsplit := card_sdiff_add_card_inter K (ends D)
    have hfam := skew_count (b := 2 * #K - (#(G.members ρ) - G.threshold ρ)) fam (K \ ends D)
      (fun A hA => by
        rcases (hl.mem A hA).2 with ⟨x, -, rfl⟩ | hp
        · simp
        · exact (hI.pairs A hp).1.le)
      hl.skewed
      (by rw [hl.len] at hDL; omega)
      (fun A hA => by
        obtain ⟨hd, hx | hp⟩ := hl.mem A hA
        · obtain ⟨x, hxm, rfl⟩ := hx
          refine not_disjoint_iff.2 ⟨x, mem_singleton_self x, mem_sdiff.2 ⟨hmK hxm, ?_⟩⟩
          exact disjoint_left.1 hd (mem_singleton_self x)
        · obtain ⟨i, hiA, hiL⟩ := not_disjoint_iff.1 (hI.pairs A hp).2.2
          exact not_disjoint_iff.2 ⟨i, hiA, mem_sdiff.2 ⟨hLK hiL, disjoint_left.1 hd hiA⟩⟩)
    omega

def RegStep : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) (p : Selector G) (z : Search G) W S (y : Finding G) (b : Bool) r,
  G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ → #L ≤ G.f ρ → #K + G.threshold ρ ≤ #(G.members ρ) →
  #(G.members ρ) - G.threshold ρ < 2 * #K → p.Inv ρ L → p.Held ρ K → p.suspects = [] → RegAcc ρ K r p →
  FailOn ρ z p W S → y.TrueOn ρ L K W S →
  RegAcc ρ K r (p.pick ρ z).1 ∧ RegAcc ρ K r (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)) ∧
    ((p.blamed.length < (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).blamed.length ∨ y.blamed ≠ [] ∨
      y.disputes ≠ [] ∨ y.silent ≠ []) → RegAcc ρ K (r + 1) (clean (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y)))

def SkewMode (ρ κ : ℕ) (K : Finset (Party G)) (n : ℕ) (p : Selector G) : Prop :=
  (p.wide = false ∧ p.suspects = [] ∧ (n ≤ p.count ∨ κ < p.count) ∧ RegAcc ρ K n p) ∨
  (p.wide = false ∧ p.suspects ≠ [] ∧ ((n ≤ p.count ∧ n ≤ κ + 1) ∨ (κ < p.count ∧ 1 ≤ n ∧ RegAcc ρ K (n - 1) (clean p)))) ∨
  (p.suspects = [] ∧ (p.wide = false → G.f ρ ≤ 2 * p.blamed.length) ∧ ∃ n0 ≤ κ + 1, n0 ≤ n ∧ RegAcc ρ K (n - n0) p)

def LifeSkew : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ →
  #L ≤ G.f ρ → #K + G.threshold ρ ≤ #(G.members ρ) → min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2 < #K → #(G.members ρ) - G.threshold ρ < 2 * #K →
  History ρ L K n p → SkewMode ρ (min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2) K n p

end MoulinMajority.Bound
