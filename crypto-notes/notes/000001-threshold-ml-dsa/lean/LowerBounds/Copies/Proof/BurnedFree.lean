import LowerBounds.Copies.Proof.BurnedRun
/-! # Designs that list all free parties -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N ℓ f : ℕ} {D : Design N}

theorem allFree_lower (hℓ : 1 < ℓ) (hD : Robust D ℓ f (f - ·)) (hF : ListsAllFree D) :
    ∀ xs : List (Fin N), xs.Nodup → xs.length ≤ f →
      ∑ j ∈ range xs.length, (f - j + 1) ≤ lost D (sparing (f - ·)) xs
  | [], _, _ => by simp
  | x :: xs, nd, len => by
    obtain ⟨held, -, many⟩ := hD.open (S := sparing (f - ·)) (A := {x}) (xs := xs) (by simpa using hℓ) len
    have ih := allFree_lower hℓ hD hF xs (List.nodup_cons.1 nd).2 (Nat.le_of_succ_le len)
    have all : ((stage D (sparing (f - ·)) x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1) =
        (stage D (sparing (f - ·)) x xs).length := List.countP_eq_length.2 fun r hr => by
      obtain ⟨t, ht, hL⟩ := mem_rounds hr
      refine decide_eq_true ⟨x, List.mem_cons_self, hF _ t _ hL x (by rw [past_fst]; exact (List.nodup_cons.1 nd).1) ?_⟩
      rcases t with _ | ⟨H, t⟩
      · simp
      · exact disjoint_singleton_right.1 (held H (ht.subset List.mem_cons_self)).2
    have many : f - xs.length < (stage D (sparing (f - ·)) x xs).length := many
    simp only [lost, List.length_cons, sum_range_succ, all]
    omega

/-- The engine that gives out one round after each step, on the parties of `U` that were not held, if they are `ℓ` or more. -/
def freeEngine (ℓ : ℕ) (U : Finset (Fin N)) : Engine N := fun s =>
  if ℓ ≤ #(U \ s.headD ∅) then [U \ s.headD ∅] else []

/-- The design that leaves out the earlier cheaters and lists all other parties that were not held. -/
def freeDesign (ℓ : ℕ) : Design N := fun p => freeEngine ℓ (p.map Prod.fst).toFinsetᶜ

theorem mem_freeEngine {U : Finset (Fin N)} {s L} (hL : L ∈ freeEngine ℓ U s) : L = U \ s.headD ∅ ∧ ℓ ≤ #L := by
  unfold freeEngine at hL
  split_ifs at hL with h
  · rw [List.mem_singleton.1 hL]; exact ⟨rfl, h⟩
  · simp at hL

/-- An engine that gives out at most one round at first, inside `U`, and then follows `freeEngine`. -/
structure Follows (E : Engine N) (ℓ : ℕ) (U : Finset (Fin N)) : Prop where
  one : (E []).length ≤ 1
  first : ∀ L ∈ E [], L ⊆ U
  later : ∀ H s, E (H :: s) = freeEngine ℓ U (H :: s)

theorem freeEngine_follows (U : Finset (Fin N)) : Follows (freeEngine ℓ U) ℓ U :=
  ⟨by unfold freeEngine; split_ifs <;> simp, fun _ hL => (mem_freeEngine hL).1 ▸ sdiff_subset, fun _ _ => rfl⟩

variable {E : Engine N} {U : Finset (Fin N)}

theorem Follows.progress (e : Follows E ℓ U) {h : ℕ} (hU : ℓ + h ≤ #U) : Progress E Uᶜ h := fun s H hH => by
  have := hH H List.mem_cons_self
  rw [sdiff_compl, inf_eq_inter, inter_comm] at this
  have big : ℓ ≤ #(U \ H) := by have := card_sdiff_add_card_inter U H; omega
  refine ⟨2, (U \ H, U \ H ∩ H), ?_, by simp⟩
  simp only [List.replicate, List.cons_append, List.nil_append, rounds, List.mem_append, List.mem_map]
  exact .inr ⟨(U \ H, U \ H), .inl ⟨U \ H, by simp [e.later, freeEngine, big], rfl⟩, rfl⟩

/-- The parties that owe answers lie in `U`, and no party owes two. -/
theorem Follows.owes (e : Follows E ℓ U) (s : List (Finset (Fin N))) :
    (∀ r ∈ rounds E s, r.2 ⊆ U) ∧ (rounds E s).Pairwise fun r q => Disjoint r.2 q.2 := by
  have short : ∀ l : List (Finset (Fin N)), l.length ≤ 1 → l.Pairwise fun _ _ => False := fun l hl => by
    rcases l with _ | ⟨_, _ | _⟩ <;> simp at hl ⊢
  induction s with
  | nil =>
    refine ⟨fun r hr => ?_, List.pairwise_map.2 ((short _ e.one).imp False.elim)⟩
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hr
    exact e.first L hL
  | cons H s ih =>
    have one : (E (H :: s)).length ≤ 1 := by rw [e.later]; unfold freeEngine; split_ifs <;> simp
    refine ⟨fun r hr => ?_, List.pairwise_append.2 ⟨List.pairwise_map.2 ((short _ one).imp False.elim),
      List.pairwise_map.2 (ih.2.imp fun d => d.mono inter_subset_left inter_subset_left), fun r hr q hq => ?_⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hr
        exact (mem_freeEngine (e.later H s ▸ hL)).1 ▸ sdiff_subset
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        exact inter_subset_left.trans (ih.1 q hq)
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hq
      rw [e.later] at hL
      rw [(mem_freeEngine hL).1]
      exact sdiff_disjoint.mono_right inter_subset_right

theorem length_le_card {R : List (Finset (Fin N) × Finset (Fin N))} {V : Finset (Fin N)}
    (hR : ∀ r ∈ R, r.2 ≠ ∅ ∧ r.2 ⊆ V) (d : R.Pairwise fun r q => Disjoint r.2 q.2) : R.length ≤ #V := by
  induction R generalizing V with
  | nil => simp
  | cons r R ih =>
    obtain ⟨d1, d2⟩ := List.pairwise_cons.1 d
    obtain ⟨ne, sub⟩ := hR r List.mem_cons_self
    have := ih (V := V \ r.2) (fun q hq => ⟨(hR q (List.mem_cons_of_mem _ hq)).1,
      subset_sdiff.2 ⟨(hR q (List.mem_cons_of_mem _ hq)).2, (d1 q hq).symm⟩⟩) d2
    have := card_sdiff_add_card_eq_card sub
    have := card_pos.2 (nonempty_iff_ne_empty.2 ne)
    simp only [List.length_cons]
    omega

/-- The count of ROAST: while no round has ended, at most `#U - ℓ + 1` are out. -/
theorem Follows.count (e : Follows E ℓ U) (s : List (Finset (Fin N))) (q : ∀ r ∈ rounds E s, r.2 ≠ ∅) :
    (rounds E s).length ≤ #U - ℓ + 1 := by
  induction s with
  | nil => have := e.one; simp only [rounds, List.length_map]; omega
  | cons H s ih =>
    have old : ∀ r ∈ rounds E s, r.2 ∩ H ≠ ∅ := fun r hr => q _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    have ih := ih fun r hr e => old r hr (by simp [e])
    have own := e.owes s
    have few := length_le_card (V := U ∩ H) (R := (rounds E s).map fun r => (r.1, r.2 ∩ H))
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
        exact ⟨old p hp, inter_subset_inter_right (own.1 p hp)⟩)
      (List.pairwise_map.2 (own.2.imp fun d => d.mono inter_subset_left inter_subset_left))
    have split := card_sdiff_add_card_inter U H
    rw [List.length_map] at few
    rw [length_rounds, e.later]
    by_cases big : ℓ ≤ #(U \ H)
    · rw [show freeEngine ℓ U (H :: s) = [U \ H] by simp [freeEngine, big], List.length_singleton]
      omega
    · rw [show freeEngine ℓ U (H :: s) = [] by simp [freeEngine, big], List.length_nil]
      omega

theorem Follows.robust {f : ℕ} {D : Design (3 * f + 1)} (e : ∀ p, Follows (D p) (2 * f + 1) (p.map Prod.fst).toFinsetᶜ)
    (first : ∀ p, ∀ L ∈ D p [], 2 * f + 1 ≤ #L) : Robust D (2 * f + 1) f (f - ·) where
  lists p s L hL := by
    rcases s with _ | ⟨H, s⟩
    · exact first p L hL
    · exact (mem_freeEngine ((e p).later H s ▸ hL)).2
  progress p hp := by
    have := (e p).progress (h := f - p.length) <| by
      have := (p.map Prod.fst).toFinset_card_le
      rw [card_compl, Fintype.card_fin]
      simp only [List.length_map] at this
      omega
    rwa [compl_compl] at this

theorem freeDesign_robust (f : ℕ) : Robust (freeDesign (N := 3 * f + 1) (2 * f + 1)) (2 * f + 1) f (f - ·) :=
  Follows.robust (fun _ => freeEngine_follows _) fun _ _ hL => (mem_freeEngine hL).2

theorem freeDesign_lists : ListsAllFree (freeDesign (N := N) ℓ) := fun _ _ _ hL x hx hH => by
  rw [(mem_freeEngine hL).1]
  exact mem_sdiff.2 ⟨mem_compl.2 fun h => hx (List.mem_toFinset.1 h), hH⟩

theorem freeDesign_upper (f : ℕ) (S : Scheduler (3 * f + 1)) :
    ∀ xs, xs.Nodup → xs.length ≤ f → Quiet (freeDesign (2 * f + 1)) S xs →
      lost (freeDesign (2 * f + 1)) S xs ≤ ∑ j ∈ range xs.length, (f - j + 1)
  | [], _, _, _ => le_rfl
  | x :: xs, nd, len, q => by
    have ih := freeDesign_upper f S xs (List.nodup_cons.1 nd).2 (Nat.le_of_succ_le len) q.1
    have c : (stage (freeDesign (2 * f + 1)) S x xs).length ≤ _ := (freeEngine_follows _).count _ q.2
    rw [past_fst, card_compl, List.toFinset_card_of_nodup (List.nodup_cons.1 nd).2, Fintype.card_fin] at c
    have := List.countP_le_length (p := fun r => ∃ y ∈ x :: xs, y ∈ r.1) (l := stage (freeDesign (2 * f + 1)) S x xs)
    simp only [lost, List.length_cons, sum_range_succ] at len ⊢
    omega

theorem allFree : AllFree := by
  refine ⟨fun N ℓ f D xs hℓ hD hF nd len => ⟨quiet_of (k := f) (fun x xs hx => ?_) xs len.le, ?_⟩,
    fun f => ⟨_, freeDesign_robust f, freeDesign_lists, fun S xs nd len q => ?_⟩⟩
  · exact (hD.open (S := sparing (f - ·)) (A := {x}) (by simpa using hℓ) hx).2.1
  · have := allFree_lower hℓ hD hF xs nd len.le
    have := slots f
    rw [len] at *
    omega
  · have := freeDesign_upper f S xs nd len.le q
    have := slots f
    rw [len] at *
    omega

/-- The design whose first list in each stage has `ℓ` parties only. -/
def narrow (ℓ : ℕ) : Design N := fun p s =>
  if s = [] then if h : ℓ ≤ #(p.map Prod.fst).toFinsetᶜ then [(exists_subset_card_eq h).choose] else []
  else freeDesign ℓ p s

theorem mem_narrow {p L} (hL : L ∈ narrow (N := N) ℓ p []) : L ⊆ (p.map Prod.fst).toFinsetᶜ ∧ #L = ℓ := by
  simp only [narrow, if_true] at hL
  split_ifs at hL with h
  · rw [List.mem_singleton.1 hL]; exact (exists_subset_card_eq h).choose_spec
  · simp at hL

theorem narrow_follows (p) : Follows (narrow (N := N) ℓ p) ℓ (p.map Prod.fst).toFinsetᶜ :=
  ⟨by simp only [narrow, if_true]; split_ifs <;> simp, fun _ hL => (mem_narrow hL).1, fun _ _ => by simp [narrow, freeDesign]⟩

theorem first_round {L} (hL : L ∈ E []) : ∀ s, ∃ r ∈ rounds E s, r.1 = L
  | [] => ⟨_, List.mem_map.2 ⟨L, hL, rfl⟩, rfl⟩
  | _ :: s => by
    obtain ⟨r, hr, e⟩ := first_round hL s
    exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩), e⟩

theorem close : Close := fun f => by
  refine ⟨narrow (2 * f + 1), Follows.robust narrow_follows fun _ _ hL => (mem_narrow hL).2.ge, fun S q => ?_⟩
  have := mean_lost_sign (D := narrow (N := 3 * f + 1) (2 * f + 1)) (S := S) (f := f) (by omega) (-1)
    (fun j => -((f - j) * (3 * f + 1 - j) + (2 * f + 1))) fun xs nd len => by
      have U : #((past (narrow (2 * f + 1)) S xs).map Prod.fst).toFinsetᶜ = 3 * f + 1 - xs.length := by
        rw [past_fst, card_compl, List.toFinset_card_of_nodup nd, Fintype.card_fin]
      obtain ⟨L, hL⟩ : ∃ L, L ∈ narrow (N := 3 * f + 1) (2 * f + 1) (past (narrow (2 * f + 1)) S xs) [] :=
        ⟨_, by simp only [narrow, if_true]; rw [dif_pos (by omega)]; exact List.mem_singleton_self _⟩
      obtain ⟨sub, size⟩ := mem_narrow hL
      rw [past_fst] at sub
      have each : ∀ x ∈ ({x | x ∉ xs} : Finset (Fin (3 * f + 1))),
          ((stage (narrow (2 * f + 1)) S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1) ≤
            f - xs.length + if x ∈ L then 1 else 0 := fun x hx => by
        have c : (stage (narrow (2 * f + 1)) S x xs).length ≤ _ :=
          (narrow_follows _).count _ (q (x :: xs) (List.nodup_cons.2 ⟨(mem_filter.1 hx).2, nd⟩) len).2
        rw [U] at c
        split_ifs with m
        · exact List.countP_le_length.trans (by omega)
        · obtain ⟨r, hr, e⟩ := first_round hL (S _ x xs)
          have : ((stage (narrow (2 * f + 1)) S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1) <
              (stage (narrow (2 * f + 1)) S x xs).length :=
            List.countP_lt_length_iff.2 ⟨r, hr, decide_eq_false <| by
              rintro ⟨y, hy, h⟩
              rcases List.mem_cons.1 hy with rfl | hy
              · exact m (e ▸ h)
              · exact mem_compl.1 (sub (e ▸ h)) (List.mem_toFinset.2 hy)⟩
          omega
      have total := sum_le_sum each
      rw [sum_add_distrib, sum_const, card_rest nd, ← card_filter, smul_eq_mul] at total
      have inL : #{x ∈ ({x | x ∉ xs} : Finset (Fin (3 * f + 1))) | x ∈ L} ≤ 2 * f + 1 :=
        (card_le_card fun x hx => (mem_filter.1 hx).2).trans size.le
      have total := (Nat.cast_le (α := ℝ)).2 (total.trans (Nat.add_le_add_left inL _))
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub len.le] at total
      push_cast at total ⊢
      linarith
  rw [neg_one_mul, le_neg, ← sum_neg_distrib] at this
  have main := this.trans_eq (sum_congr rfl fun j hj => show _ = (f + 1 - j - (f - j) / (3 * f + 1 - j) : ℝ) by
    have : (3 * f + 1 - j : ℝ) ≠ 0 := by
      have : (j : ℝ) < f := Nat.cast_lt.2 (mem_range.1 hj)
      have : (0 : ℝ) ≤ f := Nat.cast_nonneg f
      linarith
    push_cast
    rw [neg_div, neg_neg, div_eq_iff this, sub_mul (f + 1 - j : ℝ), div_mul_cancel₀ _ this]
    ring)
  refine ⟨main, fun e => main.trans ?_⟩
  subst e
  norm_num [sum_range_succ]
end LowerBounds.Copies.Burned
