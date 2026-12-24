import Basic
namespace Moulin.Ident
open Classical

variable {N : Nat}

theorem leastCover_exists (D : List (Pair N)) : ∃ c, LeastCover c D := by
  have key : ∀ n (c : PSet N), Covers c D → card c ≤ n → ∃ c, LeastCover c D := by
    intro n
    induction n with
    | zero => intro c hc hn; exact ⟨c, hc, fun c' _ => by omega⟩
    | succ n ih =>
      intro c hc hn
      by_cases h : ∃ c', Covers c' D ∧ card c' < card c
      · obtain ⟨c', h1, h2⟩ := h
        exact ih c' h1 (by omega)
      · refine ⟨c, hc, fun c' hc' => ?_⟩
        apply Nat.le_of_not_lt
        intro hlt
        exact h ⟨c', hc', hlt⟩
  exact key _ (fun _ => true) (fun p _ => by simp [meets]) (Nat.le_refl _)

def nb (r : Fin N → Fin N → Bool) (A R : PSet N) : PSet N :=
  fun b => R b && (List.finRange N).any (fun a => A a && r a b)

theorem mem_nb {r : Fin N → Fin N → Bool} {A R : PSet N} {b} :
    nb r A R b = true ↔ R b = true ∧ ∃ a, A a = true ∧ r a b = true := by
  simp [nb, List.mem_finRange]

theorem hall (r : Fin N → Fin N → Bool) :
    ∀ n (S R : PSet N), card S ≤ n → (∀ A, Sub A S → card A ≤ card (nb r A R)) →
      ∃ g : Fin N → Fin N, (∀ a, S a = true → R (g a) = true ∧ r a (g a) = true) ∧
        (∀ a a', S a = true → S a' = true → g a = g a' → a = a') := by
  intro n
  induction n with
  | zero =>
    intro S R hn _
    have hS : IsEmpty S := card_eq_zero_iff.1 (by omega)
    exact ⟨id, fun a ha => by simp [hS a] at ha, fun a a' ha => by simp [hS a] at ha⟩
  | succ n ih =>
    intro S R hn hH
    by_cases hS : IsEmpty S
    · exact ⟨id, fun a ha => by simp [hS a] at ha, fun a a' ha => by simp [hS a] at ha⟩
    by_cases ht : ∃ A, Sub A S ∧ 0 < card A ∧ card A < card S ∧ card (nb r A R) ≤ card A
    ·
      obtain ⟨A, hAS, hA0, hAlt, hAt⟩ := ht
      obtain ⟨g1, hg1, hi1⟩ := ih A R (by omega) (fun B hB => hH B (fun x hx => hAS x (hB x hx)))
      have hsplit : card (diff S A) + card A ≤ card S := by
        have := card_lin2 (diff S A) A S emp (fun x => by
          have := hAS x
          cases h1 : S x <;> cases h2 : A x <;> simp_all [diff, emp])
        simpa using this
      obtain ⟨g2, hg2, hi2⟩ := ih (diff S A) (diff R (nb r A R)) (by omega) (fun B hB => by
        have hBA : ∀ x, B x = true → A x = false := fun x hx => by
          have := hB x hx; simp [diff] at this; exact this.2
        have h1 := hH (union B A) (fun x hx => by
          simp only [union, Bool.or_eq_true] at hx
          rcases hx with hx | hx
          · have := hB x hx; simp [diff] at this; exact this.1
          · exact hAS x hx)
        rw [card_union_disj hBA] at h1
        have h2 : card (nb r (union B A) R) ≤ card (union (nb r B (diff R (nb r A R))) (nb r A R)) :=
          card_mono (fun b hb => by
            obtain ⟨hR, a, ha, hr⟩ := mem_nb.1 hb
            simp only [union, Bool.or_eq_true] at ha ⊢
            by_cases hA : nb r A R b = true
            · exact Or.inr hA
            · rcases ha with ha | ha
              · exact Or.inl (mem_nb.2 ⟨by simp [diff, hR, hA], a, ha, hr⟩)
              · exact absurd (mem_nb.2 ⟨hR, a, ha, hr⟩) hA)
        have h3 := card_union_le (nb r B (diff R (nb r A R))) (nb r A R)
        omega)
      refine ⟨fun a => if A a = true then g1 a else g2 a, fun a ha => ?_, fun a a' ha ha' he => ?_⟩
      · by_cases hA : A a = true
        · simp only [hA, if_true]; exact hg1 a hA
        · simp only [hA]
          have := hg2 a (by simp [diff, ha, hA])
          simp only [diff, Bool.and_eq_true] at this
          exact ⟨this.1.1, this.2⟩
      · by_cases hA : A a = true <;> by_cases hA' : A a' = true
        · simp only [hA, hA', if_true] at he; exact hi1 a a' hA hA' he
        · simp only [hA, hA', if_true] at he
          have h1 := hg1 a hA
          have h2 := hg2 a' (by simp [diff, ha', hA'])
          have h3 : nb r A R (g1 a) = true := mem_nb.2 ⟨h1.1, a, hA, h1.2⟩
          simp only [Bool.false_eq_true, if_false] at he
          rw [he] at h3
          simp [diff, h3] at h2
        · simp only [hA, hA', if_true] at he
          have h1 := hg1 a' hA'
          have h2 := hg2 a (by simp [diff, ha, hA])
          have h3 : nb r A R (g1 a') = true := mem_nb.2 ⟨h1.1, a', hA', h1.2⟩
          simp only [Bool.false_eq_true, if_false] at he
          rw [← he] at h3
          simp [diff, h3] at h2
        · simp only [hA, hA', Bool.false_eq_true, if_false] at he
          exact hi2 a a' (by simp [diff, ha, hA]) (by simp [diff, ha', hA']) he
    ·
      have ⟨a0, ha0⟩ : ∃ a, S a = true := by
        apply Classical.byContradiction
        intro h; apply hS; intro x
        cases hx : S x
        · rfl
        · exact absurd ⟨x, hx⟩ h
      have h1 := hH (single a0) (fun x hx => by simp [single] at hx; subst hx; exact ha0)
      rw [card_single] at h1
      obtain ⟨b0, hb0⟩ := card_pos_iff.1 (show 0 < card (nb r (single a0) R) by omega)
      obtain ⟨hRb, a, ha, hr⟩ := mem_nb.1 hb0
      have hea : a = a0 := by simpa [single] using ha
      subst hea
      have hlt : card (diff S (single a)) + 1 ≤ card S :=
        card_lt_of_sub (fun x hx => by simp [diff] at hx; exact hx.1) a ha0 (by simp [diff, single])
      obtain ⟨g2, hg2, hi2⟩ := ih (diff S (single a)) (diff R (single b0)) (by omega) (fun B hB => by
        by_cases hB0 : card B = 0
        · omega
        · have hBS : Sub B S := fun x hx => by have := hB x hx; simp [diff] at this; exact this.1
          have hBlt : card B < card S := by have := card_mono hB; omega
          have h2 : card B < card (nb r B R) := by
            apply Nat.lt_of_not_le
            intro hle
            exact ht ⟨B, hBS, by omega, hBlt, hle⟩
          have h3 : card (nb r B R) ≤ card (union (nb r B (diff R (single b0))) (single b0)) :=
            card_mono (fun b hb => by
              obtain ⟨hR, x, hx, hrx⟩ := mem_nb.1 hb
              simp only [union, Bool.or_eq_true]
              by_cases hb' : b = b0
              · exact Or.inr (by simp [single, hb'])
              · exact Or.inl (mem_nb.2 ⟨by simp [diff, single, hR, hb'], x, hx, hrx⟩))
          have h4 := card_union_le (nb r B (diff R (single b0))) (single b0)
          rw [card_single] at h4
          omega)
      refine ⟨fun x => if x = a then b0 else g2 x, fun x hx => ?_, fun x x' hx hx' he => ?_⟩
      · by_cases hxa : x = a
        · subst hxa; simp [hRb, hr]
        · simp only [hxa, if_false]
          have := hg2 x (by simp [diff, single, hx, hxa])
          simp only [diff, Bool.and_eq_true] at this
          exact ⟨this.1.1, this.2⟩
      · by_cases hxa : x = a <;> by_cases hxa' : x' = a
        · rw [hxa, hxa']
        · simp only [hxa, hxa', if_true, if_false] at he
          have := hg2 x' (by simp [diff, single, hx', hxa'])
          rw [← he] at this
          simp [diff, single] at this
        · simp only [hxa, hxa', if_true, if_false] at he
          have := hg2 x (by simp [diff, single, hx, hxa])
          rw [he] at this
          simp [diff, single] at this
        · simp only [hxa, hxa', if_false] at he
          exact hi2 x x' (by simp [diff, single, hx, hxa]) (by simp [diff, single, hx', hxa']) he

def adj (D : List (Pair N)) (a b : Fin N) : Bool := decide ((a, b) ∈ D) || decide ((b, a) ∈ D)

theorem match_exists (D : List (Pair N)) (Cov : PSet N) (h : LeastCover Cov D) :
    ∃ M : List (Pair N), (∀ p ∈ M, p ∈ D) ∧ Matching M ∧ Sub Cov (ends M) := by
  let D1 := D.filter (fun p => Cov p.1 && Cov p.2)
  let M1 := apartB emp D1
  have hM1D : ∀ p ∈ M1, p ∈ D ∧ Cov p.1 = true ∧ Cov p.2 = true := fun p hp => by
    have := (mem_apartB hp).1
    simpa [D1] using this
  have hM1m : Matching M1 := matching_apartB _ _
  have hM1c : Covers (ends M1) D1 := by
    have := covers_apartB emp D1
    rwa [emp_union] at this
  let S := diff Cov (ends M1)
  have hind : ∀ p ∈ D, S p.1 = true → S p.2 = true → False := fun p hp h1 h2 => by
    simp only [S, diff, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    have := hM1c p (by simp [D1, hp, h1.1, h2.1])
    simp [meets, h1.2, h2.2] at this
  obtain ⟨g, hg, hinj⟩ := hall (adj D) _ S (compl Cov) (Nat.le_refl _) (fun A hA => by
    have hAC : Sub A Cov := fun x hx => by have := hA x hx; simp [S, diff] at this; exact this.1
    have hcov : Covers (union (diff Cov A) (nb (adj D) A (compl Cov))) D := by
      intro p hp
      have hc := h.1 p hp
      have hi := hind p hp
      have hA1 := hA p.1; have hA2 := hA p.2
      have n1 : A p.2 = true → Cov p.1 = false → nb (adj D) A (compl Cov) p.1 = true := fun a c =>
        mem_nb.2 ⟨by simp [compl, c], p.2, a, by simp [adj, hp]⟩
      have n2 : A p.1 = true → Cov p.2 = false → nb (adj D) A (compl Cov) p.2 = true := fun a c =>
        mem_nb.2 ⟨by simp [compl, c], p.1, a, by simp [adj, hp]⟩
      simp only [meets, union, diff] at hc ⊢
      cases c1 : Cov p.1 <;> cases c2 : Cov p.2 <;> cases a1 : A p.1 <;> cases a2 : A p.2 <;> simp_all
    have h1 := h.2 _ hcov
    have h2 := card_union_le (diff Cov A) (nb (adj D) A (compl Cov))
    have h3 : card (diff Cov A) + card A ≤ card Cov := by
      have := card_lin2 (diff Cov A) A Cov emp (fun x => by
        have := hAC x
        cases h1 : Cov x <;> cases h2 : A x <;> simp_all [diff, emp])
      simpa using this
    omega)
  let pick : Fin N → Pair N := fun a => if (a, g a) ∈ D then (a, g a) else (g a, a)
  let Sl := (List.finRange N).filter S
  have hSl : ∀ a, a ∈ Sl ↔ S a = true := fun a => by simp [Sl, List.mem_finRange]
  have hpick : ∀ a, pick a = (a, g a) ∨ pick a = (g a, a) := fun a => by
    simp only [pick]; split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hSC : ∀ a, S a = true → Cov a = true ∧ ends M1 a = false := fun a ha => by
    simpa [S, diff] using ha
  have hgC : ∀ a, S a = true → Cov (g a) = false := fun a ha => by
    have := (hg a ha).1; simpa [compl] using this
  refine ⟨M1 ++ Sl.map pick, fun p hp => ?_, ?_, fun x hx => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact (hM1D p hp).1
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      have := (hg a ((hSl a).1 ha)).2
      simp only [adj, Bool.or_eq_true, decide_eq_true_eq] at this
      simp only [pick]; split
      · assumption
      · rename_i hn; exact this.resolve_left hn
  · refine List.pairwise_append.2 ⟨hM1m, ?_, fun p hp q hq => ?_⟩
    · rw [List.pairwise_map]
      have hnd : Sl.Nodup := (List.nodup_finRange N).sublist List.filter_sublist
      refine List.Pairwise.imp_of_mem (fun {a a'} ha ha' hne => ?_) hnd
      have ha := (hSl a).1 ha; have ha' := (hSl a').1 ha'
      have e1 : g a ≠ g a' := fun e => hne (hinj a a' ha ha' e)
      have e2 : a ≠ g a' := fun e => by have := hgC a' ha'; rw [← e, (hSC a ha).1] at this; cases this
      have e3 : g a ≠ a' := fun e => by have := hgC a ha; rw [e, (hSC a' ha').1] at this; cases this
      rcases hpick a with h1 | h1 <;> rcases hpick a' with h2 | h2 <;> rw [h1, h2] <;>
        simp [disjB, hne, e1, e2, e3]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq
      have ha := (hSl a).1 ha
      have hp' := hM1D p hp
      have e1 : p.1 ≠ a := fun e => by
        have : ends M1 a = true := mem_ends.2 ⟨p, hp, Or.inl e⟩
        rw [(hSC a ha).2] at this; cases this
      have e2 : p.2 ≠ a := fun e => by
        have : ends M1 a = true := mem_ends.2 ⟨p, hp, Or.inr e⟩
        rw [(hSC a ha).2] at this; cases this
      have e3 : p.1 ≠ g a := fun e => by have := hgC a ha; rw [← e, hp'.2.1] at this; cases this
      have e4 : p.2 ≠ g a := fun e => by have := hgC a ha; rw [← e, hp'.2.2] at this; cases this
      rcases hpick a with h1 | h1 <;> rw [h1] <;> simp [disjB, e1, e2, e3, e4]
  · rw [ends_append]
    simp only [union, Bool.or_eq_true]
    by_cases h1 : ends M1 x = true
    · exact Or.inl h1
    · right
      have hS : S x = true := by simp [S, diff, hx, h1]
      refine mem_ends.2 ⟨pick x, List.mem_map.2 ⟨x, (hSl x).2 hS, rfl⟩, ?_⟩
      rcases hpick x with h2 | h2 <;> rw [h2] <;> simp

theorem disjB_comm (p q : Pair N) : disjB p q = disjB q p := by
  rw [Bool.eq_iff_iff]
  simp only [disjB, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;>
    exact fun h => ⟨⟨⟨fun e => h.1.1.1 e.symm, fun e => h.1.2 e.symm⟩, fun e => h.1.1.2 e.symm⟩,
      fun e => h.2 e.symm⟩

theorem Matching.disj {M : List (Pair N)} (hM : Matching M) {p q} (hp : p ∈ M) (hq : q ∈ M)
    (hne : p ≠ q) : disjB p q = true := by
  induction M with
  | nil => simp at hp
  | cons a M ih =>
    have h := List.pairwise_cons.1 hM
    rcases List.mem_cons.1 hp with e1 | hp' <;> rcases List.mem_cons.1 hq with e2 | hq'
    · exact absurd (e1.trans e2.symm) hne
    · rw [e1]; exact h.1 q hq'
    · rw [e2, disjB_comm]; exact h.1 p hp'
    · exact ih h.2 hp' hq'

def star : List (Pair 3) := [(0, 1), (0, 2)]
def leaves : PSet 3 := fun x => decide (x ≠ 0)

theorem star_minimal_cover_has_no_match :
    Covers leaves star ∧ (∀ x, leaves x = true → ¬ Covers (diff leaves (single x)) star) ∧
    ¬ LeastCover leaves star ∧
    ¬ ∃ M : List (Pair 3), (∀ p ∈ M, p ∈ star) ∧ Matching M ∧ Sub leaves (ends M) := by
  refine ⟨by unfold Covers; decide, by unfold Covers; decide, fun h => ?_, ?_⟩
  · have := h.2 (single 0) (by unfold Covers; decide)
    revert this; decide
  · rintro ⟨M, hD, hM, hS⟩
    obtain ⟨p, hp, hp1⟩ := mem_ends.1 (hS 1 (by decide))
    obtain ⟨q, hq, hq2⟩ := mem_ends.1 (hS 2 (by decide))
    have e1 : p = (0, 1) := by
      have := hD p hp; simp only [star, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e
      · exact e
      · subst e; revert hp1; decide
    have e2 : q = (0, 2) := by
      have := hD q hq; simp only [star, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with e | e
      · subst e; revert hq2; decide
      · exact e
    subst e1; subst e2
    have := hM.disj hp hq (by decide)
    revert this; decide

def triangle : List (Pair 3) := [(0, 1), (1, 2), (0, 2)]
def two : PSet 3 := fun x => decide (x ≠ 2)

theorem triangle_least : LeastCover two triangle ∧ card two = 2 := by
  refine ⟨⟨by unfold Covers; decide, fun c hc => ?_⟩, by decide⟩
  have h1 := hc (0, 1) (by decide)
  have h2 := hc (1, 2) (by decide)
  have h3 := hc (0, 2) (by decide)
  have e : card two = 2 := by decide
  have e' : card c = List.countP c [0, 1, 2] := rfl
  rw [e, e']
  simp only [meets] at h1 h2 h3
  simp only [List.countP_cons, List.countP_nil]
  cases c0 : c 0 <;> cases c1 : c 1 <;> cases c2 : c 2 <;> simp_all

theorem triangle_no_pair_per_party :
    ¬ ∃ M : List (Pair 3), (∀ p ∈ M, p ∈ triangle) ∧ Matching M ∧ M.length = card two := by
  rintro ⟨M, hD, hM, hl⟩
  rw [triangle_least.2] at hl
  match M, hl with
  | [p, q], _ =>
    have hpq : disjB p q = true := (List.pairwise_cons.1 hM).1 q (by simp)
    have hp := hD p (by simp); have hq := hD q (by simp)
    simp only [triangle, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with e | e | e <;> rcases hq with e' | e' | e' <;> subst e <;> subst e' <;>
      revert hpq <;> decide

theorem triangle_text_reading :
    (∀ p ∈ [((0, 1) : Pair 3)], p ∈ triangle) ∧ Matching [((0, 1) : Pair 3)] ∧
      Sub two (ends [((0, 1) : Pair 3)]) := by
  refine ⟨by decide, by unfold Matching; decide, by unfold Sub; decide⟩

#print axioms leastCover_exists
#print axioms hall
#print axioms match_exists
#print axioms star_minimal_cover_has_no_match
#print axioms triangle_least
#print axioms triangle_no_pair_per_party
#print axioms triangle_text_reading

end Moulin.Ident
