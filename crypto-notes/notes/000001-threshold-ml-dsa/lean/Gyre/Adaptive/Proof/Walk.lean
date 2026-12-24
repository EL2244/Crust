import Gyre.Adaptive.Proof.Near
/-! # The inner states along the falls -/
noncomputable section
namespace Gyre.Adaptive
open Common Gyre.Circuit Gyre.Engine Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : ℕ} {ω : Coins p}

theorem innerAt_snoc (l : List (Fall p)) (x : Fall p) : innerAt Γ H E g ω (l ++ [x]) = after Γ H E g (innerAt Γ H E g ω l) x := by
  simp [innerAt]
theorem fell_snoc (l : List (Fall p)) (x : Fall p) : fell (l ++ [x]) = insert x.1 (fell l) := by
  ext a; simp [fell]
theorem innerAt_fallen (l : List (Fall p)) : (innerAt Γ H E g ω l).fallen = fell l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [innerAt_snoc, fell_snoc, ← ih]; rfl
theorem fell_mono (l r : List (Fall p)) : fell l ⊆ fell (l ++ r) := fun a h => by
  rw [fell, List.map_append, List.toFinset_append]; exact mem_union_left _ h
theorem fell_new {l r : List (Fall p)} {x} (h : ((l ++ x :: r).map (·.1)).Nodup) :
    x.1 ∉ fell l ∧ #(fell l) < #(fell (l ++ x :: r)) := by
  have h1 : x.1 ∉ fell l := fun hx => by
    rw [List.map_append, List.nodup_append] at h
    exact h.2.2 _ (List.mem_toFinset.1 hx) _ (by simp) rfl
  exact ⟨h1, card_lt_card ⟨fell_mono _ _, fun hs => h1 (hs (by simp [fell]))⟩⟩
theorem tail (Q : Inner p → Prop) {l r : List (Fall p)} (h0 : Q (innerAt Γ H E g ω l))
    (step : ∀ l' x r', l' ++ x :: r' = r → Q (innerAt Γ H E g ω (l ++ l')) → Q (after Γ H E g (innerAt Γ H E g ω (l ++ l')) x)) :
    Q (innerAt Γ H E g ω (l ++ r)) := by
  have : ∀ l' r', l' ++ r' = r → Q (innerAt Γ H E g ω (l ++ l')) := by
    intro l'
    induction l' using List.reverseRecOn with
    | nil => intro _ _; simpa using h0
    | append_singleton l' x ih =>
      intro r' e
      rw [← List.append_assoc, innerAt_snoc]
      exact step l' x r' (by simpa using e) (ih (x :: r') (by simpa using e))
  exact this r [] (by simp)
theorem plus_comm (ω : Coins p) (U U') (c c' : Poly p) : plus (plus ω U c) U' c' = plus (plus ω U' c') U c := by
  funext n r; simp only [plus]; abel
theorem values_front (ω : Coins p) (sid : Sid p) (V : View p) :
    values Γ H E ω sid V = ((sharing Γ H E ω sid V).1.map (eval 0)).front.2.1 := by rw [Plan.front_map]; rfl
variable (G : Γ.Good)
include G
theorem values_root (ω : Coins p) (U) {c : Poly p} (hc : c.poly.eval 0 = 0) : values Γ H E (plus ω U c) = values Γ H E ω := by
  funext sid V; rw [values_front, values_front, sharing_plus_root G H E ω U c 0 hc]
theorem values_at (ω : Coins p) (U) {c c' : Poly p} (hc : c.poly.eval 0 = c'.poly.eval 0) :
    values Γ H E (plus ω U c) = values Γ H E (plus ω U c') := by
  funext sid V; rw [values_front, values_front, sharing_plus_at G H E ω U c c' 0 hc]
theorem values_tail (l r : List (Fall p)) (U) (c : Poly p) :
    values Γ H E (plus (innerAt Γ H E g ω (l ++ r)).coins U c) = values Γ H E (plus (innerAt Γ H E g ω l).coins U c) :=
  tail (fun u => values Γ H E (plus u.coins U c) = values Γ H E (plus (innerAt Γ H E g ω l).coins U c)) rfl fun _ x _ _ h => by
    rw [← h]; simp only [after]; rw [plus_comm, values_root G _ _ (dent_eval_zero _ _)]
theorem values_tail' (l r : List (Fall p)) :
    values Γ H E (innerAt Γ H E g ω (l ++ r)).coins = values Γ H E (innerAt Γ H E g ω l).coins := by
  simpa only [plus_zero] using values_tail (g := g) (ω := ω) (H := H) (E := E) G l r 0 0
theorem solves_plus (aim F) (ω : Coins p) (s : State p) (U) {c : Poly p} (hc : c.poly.eval 0 = 0) :
    Solves Γ H E g aim F (plus ω U c) s = Solves Γ H E g aim F ω s := by
  funext U'
  simp only [Solves, plus_comm ω U U', values_root G _ _ hc]
/-- The falls of a record change the coins by a bijection. -/
theorem walk_bijective (l : List (Fall p)) : Function.Bijective fun ω : Coins p => (innerAt Γ H E g ω l).coins := by
  refine Finite.injective_iff_bijective.1 ?_
  induction l using List.reverseRecOn with
  | nil => exact fun _ _ h => h
  | append_singleton l x ih =>
    intro a b h
    refine ih ?_
    simp only [innerAt_snoc, after, solution, innerAt_fallen] at h ⊢
    have e := congrArg (fun ω => Solves Γ H E g x.2.2 (fell l) ω x.2.1) h
    simp only [solves_plus G _ _ _ _ _ (dent_eval_zero _ _)] at e
    rw [e] at h
    funext n r
    exact add_right_cancel (congrFun (congrFun h n) r)
theorem polys_pick (ω : Coins p) {sid : Sid p} {V : View p}
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) (i : ℕ) :
    (polys Γ H E ω sid V).getD i 0 = pick false (sharing Γ H E ω sid V).1 i := by
  rw [kind_eq natural G ω] at hk
  unfold polys
  generalize (sharing Γ H E ω sid V).1 = c at hk
  cases c <;> first | rfl | simp [Plan.front] at hk
omit G in
theorem values_getD (ω : Coins p) (sid : Sid p) (V : View p) (i : ℕ) :
    (values Γ H E ω sid V).getD i 0 = ((polys Γ H E ω sid V).getD i 0).eval 0 := by
  rw [← List.getD_map (f := eval 0), eval_zero]; rfl
theorem polys_plus (ω : Coins p) (U) (c : Poly p) {sid : Sid p} {V : View p}
    (hk : (skeleton Γ H E sid V).1.front.1 = 3 ∨ (skeleton Γ H E sid V).1.front.1 = 4) (i : ℕ) (y : Fq) :
    ((polys Γ H E (plus ω U c) sid V).getD i 0).eval y =
      ((polys Γ H E ω sid V).getD i 0).eval y + c.poly.eval y * slope Γ H E U sid V i := by
  rw [polys_pick G _ hk, polys_pick G _ hk, shown_plus G]
theorem values_ext {ω ω' : Coins p} {sid : Sid p} {V : View p}
    (h : ∀ i, (values Γ H E ω sid V).getD i 0 = (values Γ H E ω' sid V).getD i 0) : values Γ H E ω sid V = values Γ H E ω' sid V := by
  have hl : (values Γ H E ω sid V).length = (values Γ H E ω' sid V).length := by
    simpa [values, held] using polys_length G ω ω' sid V
  refine List.ext_getElem hl fun i h1 h2 => ?_
  rw [← List.getD_eq_getElem _ 0 h1, h i, List.getD_eq_getElem _ 0 h2]
omit G in
/-- Each member's change rides on its pad with the first member of the group outside `F`. -/
theorem star_sum (G' F : Finset (Party p)) (gap : Party p → Fq) {j : Party p} (hj : j ∈ G') (hF : ∀ a ∈ F, gap a = 0)
    (hsum : ∑ a ∈ G', gap a = 0) :
    ∑ i ∈ G'.erase j, signed j i (if min i j < max i j ∧ max i j ∈ G' \ F ∧ (G' \ F).min = (min i j : Party p) then gap (max i j) else 0) =
      -gap j := by
  by_cases hjF : j ∈ F
  · rw [hF j hjF, neg_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [if_neg, signed, neg_zero, ite_self]
    rintro ⟨h1, h2, h3⟩
    rcases le_total i j with h | h
    · rw [max_eq_right h] at h2; exact (mem_sdiff.1 h2).2 hjF
    · rw [min_eq_right h] at h3; exact (mem_sdiff.1 (mem_of_min h3)).2 hjF
  obtain ⟨c, hc⟩ := min_of_nonempty (⟨j, mem_sdiff.2 ⟨hj, hjF⟩⟩ : (G' \ F).Nonempty)
  have hcm := mem_sdiff.1 (mem_of_min hc)
  have hle : c ≤ j := min_le_of_eq (mem_sdiff.2 ⟨hj, hjF⟩) hc
  have key : ∀ i ∈ G'.erase j, signed j i (if min i j < max i j ∧ max i j ∈ G' \ F ∧ (G' \ F).min = (min i j : Party p)
      then gap (max i j) else 0) = if c = j then gap i else if c = i then -gap j else 0 := by
    intro i hi
    obtain ⟨hij, hiG⟩ := mem_erase.1 hi
    simp only [hc, WithTop.coe_inj, signed]
    rcases lt_or_gt_of_ne hij with h | h
    · have : c ≠ j ∨ i ∈ F := by
        by_contra hn; push Not at hn
        exact absurd (min_le_of_eq (mem_sdiff.2 ⟨hiG, hn.2⟩) hc) (by rw [hn.1]; exact not_le.2 h)
      simp only [min_eq_left h.le, max_eq_right h.le, h, mem_sdiff, hj, hjF, not_false_eq_true, true_and, if_neg h.not_gt]
      by_cases e1 : c = j
      · rw [if_pos e1, if_neg (by rw [e1]; exact h.ne'), hF i (this.resolve_left (not_not.2 e1)), neg_zero]
      · rw [if_neg e1]; split <;> simp
    · have ne : c ≠ i := (hle.trans_lt h).ne
      simp only [min_eq_right h.le, max_eq_left h.le, h, mem_sdiff, hiG, true_and, if_true, if_neg ne]
      by_cases hiF : i ∈ F
      · simp [hiF, hF i hiF]
      · simp [hiF]
  rw [sum_congr rfl key]
  by_cases hcj : c = j
  · rw [← add_sum_erase _ _ hj] at hsum
    simp only [if_pos hcj]; linear_combination hsum
  · simp only [if_neg hcj, sum_ite_eq, mem_erase]
    rw [if_pos ⟨hcj, hcm.1⟩]
end Gyre.Adaptive
