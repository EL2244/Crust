import MoulinMajority.Proof.AlgFit
import MoulinHelped.Proof.AlgSeats
import MoulinHelped.Proof.Selection.Pick
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} (ρ : ℕ)

theorem curve_index (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : curve f c e k = curve f (fun m => c m k) e := by
  simp [curve, Finset.sum_apply]
theorem curve_coeffs {f : ℕ} {c c' : ℕ → Twin} (h : ∀ k ≤ f, c k = c' k) (e : ℕ) : curve f c e = curve f c' e := by
  unfold curve; exact sum_congr rfl fun k hk => by rw [h k (by simp at hk; omega)]

theorem judge_append (p : Selector G) (S : List (Party G)) (x : Party G → Vals) :
    ∀ n named, ∃ l, (blameByDecoding ρ p S x n named).1 = named ++ l := by
  intro n
  induction n with
  | zero => intro named; exact ⟨[], by simp [blameByDecoding]⟩
  | succ n ih =>
    intro named
    simp only [blameByDecoding]
    cases misfitValue ρ x (S.filter (· ∉ named)) with
    | none => exact ⟨[], by simp⟩
    | some v =>
      simp only [Option.elim]
      split
      · rename_i c _
        split_ifs
        · exact ⟨[], by simp⟩
        · obtain ⟨l, hl⟩ := ih (named ++ off ρ v c (S.filter (· ∉ named)))
          exact ⟨off ρ v c (S.filter (· ∉ named)) ++ l, by rw [hl, List.append_assoc]⟩
      · exact ⟨[], by simp⟩

variable {ρ}
theorem honest_in_pairs {L : Finset (Party G)} : ∀ M : List (Finset (Party G)), M.Pairwise Disjoint →
    (∀ e ∈ M, #e = 2 ∧ ¬ Disjoint e L) → #(M.foldr (· ∪ ·) ∅ \ L) ≤ M.length := by
  intro M
  induction M with
  | nil => intro _ _; simp
  | cons a M ih =>
    intro hd h2
    simp only [List.foldr_cons, List.length_cons, union_sdiff_distrib]
    have h1 := card_union_le (a \ L) (M.foldr (· ∪ ·) ∅ \ L)
    have h3 := ih (List.pairwise_cons.1 hd).2 fun e he => h2 e (List.mem_cons_of_mem _ he)
    obtain ⟨ha, haL⟩ := h2 a List.mem_cons_self
    have h4 := card_sdiff_add_card_inter a L
    have h5 : 0 < #(a ∩ L) := card_pos.2 (not_disjoint_iff_nonempty_inter.1 haL)
    omega
theorem liars_in_pairs {L : Finset (Party G)} : ∀ M : List (Finset (Party G)), M.Pairwise Disjoint →
    (∀ e ∈ M, ¬ Disjoint e L) → M.length ≤ #(L ∩ M.foldr (· ∪ ·) ∅) := by
  intro M
  induction M with
  | nil => intro _ _; simp
  | cons a M ih =>
    intro hd h2
    simp only [List.foldr_cons, List.length_cons, inter_union_distrib_left]
    have h3 := ih (List.pairwise_cons.1 hd).2 fun e he => h2 e (List.mem_cons_of_mem _ he)
    have hdis : Disjoint (L ∩ a) (L ∩ M.foldr (· ∪ ·) ∅) := by
      rw [disjoint_left]; intro i hi hi'
      obtain ⟨e, he, hie⟩ := mem_ends.1 (mem_inter.1 hi').2
      exact disjoint_left.1 ((List.pairwise_cons.1 hd).1 e he) (mem_inter.1 hi).2 hie
    rw [card_union_of_disjoint hdis]
    have h5 : 0 < #(L ∩ a) := card_pos.2 (by rw [inter_comm]; exact not_disjoint_iff_nonempty_inter.1 (h2 a List.mem_cons_self))
    omega

theorem wide_judge (hG : G.Ok) {L K : Finset (Party G)} (hLK : L ⊆ K) (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ)
    (hK : #K + G.minBatch ρ ≤ #(G.members ρ)) (ht : 2 * G.f ρ + 1 ≤ G.minBatch ρ) (p : Selector G) {S : List (Party G)} (hS : S.Nodup)
    (hSon : ∀ i ∈ S, i ∈ G.members ρ) {named : List (Party G)} (hnL : ∀ i ∈ named, i ∈ L) (hnd : named.Nodup)
    (hSn : ∀ i ∈ S, i ∉ named) (hM : p.matched.Pairwise Disjoint)
    (hM2 : ∀ e ∈ p.matched, #e = 2 ∧ ¬ Disjoint e L ∧ Disjoint e named.toFinset)
    (hcov : ∀ i ∈ G.members ρ, i ∉ L → i ∉ S → i ∈ K ∨ ∃ e ∈ p.matched, i ∈ e)
    {x : Party G → Vals} (hfit : (fit G.point (S.toFinset \ L) (G.f ρ) x).isSome) (n : ℕ) :
    (blameByDecoding ρ p S x (n + 1) named).2 = none ∨ named.length < (blameByDecoding ρ p S x (n + 1) named).1.length := by
  obtain ⟨c0, hc0⟩ := fit_isSome.1 hfit
  have hs : S.filter (· ∉ named) = S := List.filter_eq_self.2 fun i hi => by simpa using hSn i hi
  have hX : p.matched.filter (Disjoint · named.toFinset) = p.matched :=
    List.filter_eq_self.2 fun e he => by simpa using (hM2 e he).2.2
  simp only [blameByDecoding, hs, hX]
  cases hmv : misfitValue ρ x S with
  | none => left; rfl
  | some v =>
    right
    obtain ⟨k, rfl, hk⟩ : ∃ k, v = (x · k) ∧ fit G.point S.toFinset (G.f ρ) (x · k) = none := by
      unfold misfitValue at hmv; split_ifs at hmv with h
      exact ⟨Nat.find h, (Option.some.inj hmv).symm, Nat.find_spec h⟩
    set A : ℕ → Twin := fun m => c0 m k
    have hA : ∀ j ∈ S, j ∉ L → x j k = curve (G.f ρ) A (G.point j) := fun j hj hjL => by
      rw [hc0 j (by simp [hj, hjL]), curve_index]
    set M := p.matched
    set Y := S.filter fun i => ∀ e ∈ M, i ∉ e with hYdef
    have hYnd : Y.Nodup := hS.filter _
    have hmemY : ∀ i, i ∈ Y ↔ i ∈ S ∧ ∀ e ∈ M, i ∉ e := fun i => by simp [hYdef]
    set E := M.foldr (· ∪ ·) ∅
    set Yf := Y.toFinset
    have hYon : Yf ⊆ G.members ρ := fun i hi => hSon i ((hmemY i).1 (List.mem_toFinset.1 hi)).1
    have hHY : (G.members ρ \ L) \ Yf ⊆ (K \ L) ∪ (E \ L) := by
      intro i hi
      obtain ⟨hiH, hiY⟩ := mem_sdiff.1 hi
      obtain ⟨hion, hiL⟩ := mem_sdiff.1 hiH
      by_cases hiS : i ∈ S
      · have : ¬ ∀ e ∈ M, i ∉ e := fun h => hiY (List.mem_toFinset.2 ((hmemY i).2 ⟨hiS, h⟩))
        push Not at this
        obtain ⟨e, he, hie⟩ := this
        exact mem_union_right _ (mem_sdiff.2 ⟨mem_ends.2 ⟨e, he, hie⟩, hiL⟩)
      · rcases hcov i hion hiL hiS with h | ⟨e, he, hie⟩
        · exact mem_union_left _ (mem_sdiff.2 ⟨h, hiL⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨mem_ends.2 ⟨e, he, hie⟩, hiL⟩)
    have hE1 : #(E \ L) ≤ M.length := honest_in_pairs M hM fun e he => ⟨(hM2 e he).1, (hM2 e he).2.1⟩
    have hE2 : M.length ≤ #(L ∩ E) := liars_in_pairs M hM fun e he => (hM2 e he).2.1
    have hc1 := card_le_card hHY
    have hc2 := card_union_le (K \ L) (E \ L)
    have hc3 := card_sdiff_of_subset hLK
    have hc4 := card_sdiff_of_subset (hLK.trans hKon)
    have hc5 := card_inter_add_card_sdiff (G.members ρ \ L) Yf
    have hnf : #named.toFinset = named.length := List.toFinset_card_of_nodup hnd
    have hdis1 : Disjoint (L ∩ Yf) named.toFinset := by
      rw [disjoint_left]; intro i hi hin
      exact hSn i ((hmemY i).1 (List.mem_toFinset.1 (mem_inter.1 hi).2)).1 (List.mem_toFinset.1 hin)
    have hdis2 : Disjoint (L ∩ Yf ∪ named.toFinset) (L ∩ E) := by
      rw [disjoint_left]; intro i hi hiE
      obtain ⟨e, he, hie⟩ := mem_ends.1 (mem_inter.1 hiE).2
      rcases mem_union.1 hi with h | h
      · exact ((hmemY i).1 (List.mem_toFinset.1 (mem_inter.1 h).2)).2 e he hie
      · exact disjoint_left.1 (hM2 e he).2.2 hie h
    have hsub : L ∩ Yf ∪ named.toFinset ∪ L ∩ E ⊆ L := union_subset (union_subset inter_subset_left
      fun i hi => hnL i (List.mem_toFinset.1 hi)) inter_subset_left
    have hc6 := card_le_card hsub
    rw [card_union_of_disjoint hdis2, card_union_of_disjoint hdis1] at hc6
    have hsplit : #Yf = #((G.members ρ \ L) ∩ Yf) + #(L ∩ Yf) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext i; constructor
        · intro hi; by_cases hiL : i ∈ L
          · exact mem_union_right _ (mem_inter.2 ⟨hiL, hi⟩)
          · exact mem_union_left _ (mem_inter.2 ⟨mem_sdiff.2 ⟨hYon hi, hiL⟩, hi⟩)
        · intro hi; rcases mem_union.1 hi with h | h <;> exact (mem_inter.1 h).2
      · rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.1 (mem_inter.1 h1).1).2 (mem_inter.1 h2).1
    have hYlen : Y.length = #Yf := (List.toFinset_card_of_nodup hYnd).symm
    have hoffA : (off ρ (x · k) A Y).toFinset ⊆ L ∩ Yf := by
      intro i hi
      simp only [off, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hi
      refine mem_inter.2 ⟨?_, List.mem_toFinset.2 hi.1⟩
      by_contra hiL
      exact hi.2 (hA i ((hmemY i).1 hi.1).1 hiL).symm
    have hoffAlen : (off ρ (x · k) A Y).length ≤ #(L ∩ Yf) := by
      have hnd' : (off ρ (x · k) A Y).Nodup := hYnd.filter _
      rw [← List.toFinset_card_of_nodup hnd']; exact card_le_card hoffA
    have hLK' := card_le_card hLK
    have hKo := card_le_card hKon
    have hcond : G.f ρ < Y.length ∧ ∃ c, (off ρ (x · k) c Y).length ≤ (Y.length - G.f ρ - 1) / 2 :=
      ⟨by omega, A, by omega⟩
    have hdec : decode ρ (x · k) Y = some hcond.2.choose := dif_pos hcond
    set c := hcond.2.choose with hcdef
    have hcspec : (off ρ (x · k) c Y).length ≤ (Y.length - G.f ρ - 1) / 2 := hcond.2.choose_spec
    have hndc : (off ρ (x · k) c Y).Nodup := hYnd.filter _
    have hndA : (off ρ (x · k) A Y).Nodup := hYnd.filter _
    set T := (Yf \ (off ρ (x · k) c Y).toFinset) \ (off ρ (x · k) A Y).toFinset with hTdef
    have hT : G.f ρ + 1 ≤ #T := by
      have t1 : #T + #((Yf \ (off ρ (x · k) c Y).toFinset) ∩ (off ρ (x · k) A Y).toFinset) = #(Yf \ (off ρ (x · k) c Y).toFinset) :=
        card_sdiff_add_card_inter _ _
      have t2 := card_sdiff_add_card_inter Yf (off ρ (x · k) c Y).toFinset
      have t3 := card_le_card (inter_subset_right : Yf ∩ (off ρ (x · k) c Y).toFinset ⊆ _)
      have t4 := card_le_card (inter_subset_right : (Yf \ (off ρ (x · k) c Y).toFinset) ∩ (off ρ (x · k) A Y).toFinset ⊆ _)
      rw [List.toFinset_card_of_nodup hndc] at t3
      rw [List.toFinset_card_of_nodup hndA] at t4
      omega
    have hTY : ∀ j ∈ T, j ∈ Y ∧ curve (G.f ρ) c (G.point j) = x j k ∧ curve (G.f ρ) A (G.point j) = x j k := by
      intro j hj
      simp only [T, mem_sdiff, List.mem_toFinset, off, List.mem_filter, decide_eq_true_eq, not_and, not_not] at hj
      have hjY : j ∈ Y := List.mem_toFinset.1 hj.1.1
      exact ⟨hjY, hj.1.2 hjY, hj.2 hjY⟩
    have hcA : ∀ m ≤ G.f ρ, c m = A m := curve_unique ((point_injOn hG ρ).mono fun j hj =>
        hYon (List.mem_toFinset.2 (hTY j hj).1)) (fun j _ => (point_le hG j).2) hT
      fun j hj => (hTY j hj).2.1.trans (hTY j hj).2.2.symm
    have hoffeq : ∀ s : List (Party G), off ρ (x · k) c s = off ρ (x · k) A s := fun s =>
      List.filter_congr fun j _ => by rw [curve_coeffs hcA]
    simp only [Option.elim, hdec]
    split_ifs with hlt
    · exfalso
      rw [hoffeq Y] at hlt
      omega
    · obtain ⟨l', hl'⟩ := judge_append ρ p S x n (named ++ off ρ (x · k) c S)
      rw [hl']
      have hne : off ρ (x · k) c S ≠ [] := by
        intro h0
        rw [off, List.filter_eq_nil_iff] at h0
        have : (fit G.point S.toFinset (G.f ρ) (x · k)).isSome := fit_isSome.2 ⟨c, fun j hj => by
          have := h0 j (List.mem_toFinset.1 hj); simp at this; exact this.symm⟩
        rw [hk] at this; simp at this
      have := List.length_pos_of_ne_nil hne
      simp only [List.length_append]; omega
end MoulinHelped
