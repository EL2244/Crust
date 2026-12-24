import LowerBounds.Copies.Statement.Burned
/-! # One stage: more than `h` rounds are out before one ends -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset
variable {N : ℕ} {E : Engine N} {A : Finset (Fin N)}

theorem mem_rounds {s : List (Finset (Fin N))} {r} (hr : r ∈ rounds E s) : ∃ t, t <:+ s ∧ r.1 ∈ E t := by
  induction s generalizing r with
  | nil =>
    simp only [rounds, List.mem_map] at hr
    obtain ⟨L, hL, rfl⟩ := hr
    exact ⟨[], List.suffix_refl _, hL⟩
  | cons H s ih =>
    simp only [rounds, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨L, hL, rfl⟩ | ⟨r', hr', rfl⟩
    · exact ⟨_, List.suffix_refl _, hL⟩
    · obtain ⟨t, ht, h⟩ := ih hr'
      exact ⟨t, ht.trans (List.suffix_cons _ _), h⟩

theorem length_rounds (H : Finset (Fin N)) (s) :
    (rounds E (H :: s)).length = (E (H :: s)).length + (rounds E s).length := by simp [rounds]

theorem Progress.empty {Y : Finset (Fin N)} {h : ℕ} (hP : Progress E Y h) : Progress E ∅ h := fun s H hH =>
  hP s H fun G hG => (card_le_card (sdiff_subset_sdiff subset_rfl (empty_subset _))).trans (hH G hG)

section Play
variable {σ : Strategy N}

theorem play_some {n : ℕ} {H} (h : σ (rounds E (play σ E n)) = some H) : play σ E (n + 1) = H :: play σ E n := by
  simp [play, h]

theorem play_none {n : ℕ} (h : σ (rounds E (play σ E n)) = none) : play σ E (n + 1) = play σ E n := by simp [play, h]

theorem mem_play {n : ℕ} {H} (hH : H ∈ play σ E n) : ∃ m, σ (rounds E (play σ E m)) = some H := by
  induction n with
  | zero => simp [play] at hH
  | succ n ih =>
    rcases List.mem_append.1 hH with hH | hH
    · exact ⟨n, by simpa using hH⟩
    · exact ih hH

/-- A property of the rounds that a step of the strategy and each new round keep holds all along the play. -/
theorem play_keeps (I : List (Finset (Fin N) × Finset (Fin N)) → Prop) (nil : I [])
    (new : ∀ s, ∀ L ∈ E s, ∀ rs, I rs → I ((L, L) :: rs))
    (step : ∀ rs H, I rs → σ rs = some H → I (rs.map fun r => (r.1, r.2 ∩ H))) (n : ℕ) : I (rounds E (play σ E n)) := by
  have many : ∀ s rs, I rs → ∀ Ls : List (Finset (Fin N)), (∀ L ∈ Ls, L ∈ E s) → I ((Ls.map fun L => (L, L)) ++ rs) :=
    fun s rs h Ls hL => by
      induction Ls with
      | nil => exact h
      | cons L Ls ih => exact new s L (hL L List.mem_cons_self) _ (ih fun L' h => hL L' (List.mem_cons_of_mem _ h))
  induction n with
  | zero => simpa [play, rounds] using many [] [] nil (E []) fun _ h => h
  | succ n ih =>
    rcases h : σ (rounds E (play σ E n)) with _ | H
    · rwa [play_none h]
    · rw [play_some h]
      exact many _ _ (step _ H ih h) _ fun _ h => h

/-- A strategy stops if it keeps all rounds waiting, holds the same few parties while no new round is given out, and goes on
only while few rounds are out. -/
theorem play_stops {Y : Finset (Fin N)} {h : ℕ} (hP : Progress E Y h) (B : ℕ)
    (good : ∀ n H, σ (rounds E (play σ E n)) = some H → #(H \ Y) ≤ h ∧ (rounds E (play σ E n)).length ≤ B ∧
      σ ((rounds E (play σ E n)).map fun r => (r.1, r.2 ∩ H)) = some H)
    (waits : ∀ n, ∀ r ∈ rounds E (play σ E n), r.2 ≠ ∅) : σ (rounds E (schedule σ E)) = none := by
  refine Nat.sInf_mem (s := {n | σ (rounds E (play σ E n)) = none}) ?_
  by_contra never
  have on : ∀ n, ∃ H, σ (rounds E (play σ E n)) = some H := fun n =>
    Option.ne_none_iff_exists'.1 fun e => never ⟨n, e⟩
  have bdd : BddAbove (Set.range fun n => (rounds E (play σ E n)).length) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact (good n _ (on n).choose_spec).2.1⟩
  obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty _) bdd
  have top : ∀ m, (rounds E (play σ E m)).length ≤ (rounds E (play σ E n)).length := fun m =>
    (le_csSup bdd ⟨m, rfl⟩).trans hn.ge
  obtain ⟨H, hH⟩ := on n
  have still : ∀ k, play σ E (n + k) = List.replicate k H ++ play σ E n ∧ σ (rounds E (play σ E (n + k))) = some H ∧
      (rounds E (play σ E (n + k))).length = (rounds E (play σ E n)).length := fun k => by
    induction k with
    | zero => simpa using hH
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e : play σ E (n + (k + 1)) = H :: play σ E (n + k) := play_some h2
      have t := top (n + (k + 1))
      have l := length_rounds (E := E) H (play σ E (n + k))
      rw [e] at t ⊢
      have none : E (H :: play σ E (n + k)) = [] := List.length_eq_zero_iff.1 (by omega)
      refine ⟨by rw [h1, List.replicate_succ, List.cons_append], ?_, by omega⟩
      rw [rounds, none, List.map_nil, List.nil_append, (good _ H h2).2.2]
  obtain ⟨k, r, hr, e⟩ := hP (play σ E n) H fun G hG => by
    rcases List.mem_cons.1 hG with rfl | hG
    · exact (good n _ hH).1
    · obtain ⟨m, hm⟩ := mem_play hG
      exact (good m _ hm).1
  rw [← (still k).1] at hr
  exact waits _ r hr e
end Play

/-- The parties that `holdOne` holds. -/
def hold (A : Finset (Fin N)) (rs : List (Finset (Fin N) × Finset (Fin N))) : Finset (Fin N) :=
  {x | ∃ r ∈ rs, IsLeast (r.2 \ A : Finset (Fin N)) x}

theorem holdOne_some {h : ℕ} {rs H} : holdOne A h rs = some H ↔ rs.length ≤ h ∧ hold A rs = H := by
  unfold holdOne hold
  split_ifs with c
  · simp [c]
  · simp [not_lt.1 c]

theorem mem_hold {rs : List (Finset (Fin N) × Finset (Fin N))} {x} :
    x ∈ hold A rs ↔ ∃ r ∈ rs, x ∈ r.2 \ A ∧ ∀ y ∈ r.2 \ A, x ≤ y := by
  simp only [hold, mem_filter, mem_univ, true_and, IsLeast, mem_coe, mem_lowerBounds]

theorem hold_disjoint (rs) : Disjoint (hold A rs) A :=
  disjoint_left.2 fun _ hx hA => by
    obtain ⟨r, -, h, -⟩ := mem_hold.1 hx
    exact (mem_sdiff.1 h).2 hA

theorem card_hold (rs : List (Finset (Fin N) × Finset (Fin N))) : #(hold A rs) ≤ rs.length := by
  induction rs with
  | nil => simp [hold]
  | cons r rs ih =>
    have sub : hold A (r :: rs) ⊆ hold A [r] ∪ hold A rs := fun x hx => by
      obtain ⟨q, hq, h⟩ := mem_hold.1 hx
      rcases List.mem_cons.1 hq with rfl | hq
      · exact mem_union_left _ (mem_hold.2 ⟨_, List.mem_singleton_self _, h⟩)
      · exact mem_union_right _ (mem_hold.2 ⟨q, hq, h⟩)
    have one : #(hold A [r]) ≤ 1 := card_le_one.2 fun x hx y hy => by
      obtain ⟨q, hq, h1, h2⟩ := mem_hold.1 hx
      obtain ⟨q', hq', h3, h4⟩ := mem_hold.1 hy
      rw [List.mem_singleton] at hq hq'
      subst hq hq'
      exact le_antisymm (h2 _ h3) (h4 _ h1)
    have := (card_le_card sub).trans (card_union_le _ _)
    simp only [List.length_cons]
    omega

theorem hold_meets {rs : List (Finset (Fin N) × Finset (Fin N))} {r} (hr : r ∈ rs) (h : ¬ r.2 ⊆ A) :
    ¬ r.2 ∩ hold A rs ⊆ A := fun sub => by
  have ne : (r.2 \ A).Nonempty := sdiff_nonempty.2 h
  have m := min'_mem _ ne
  have : (r.2 \ A).min' ne ∈ hold A rs := mem_hold.2 ⟨r, hr, m, fun y hy => min'_le _ y hy⟩
  exact (mem_sdiff.1 m).2 (sub (mem_inter.2 ⟨(mem_sdiff.1 m).1, this⟩))

theorem hold_stable (rs : List (Finset (Fin N) × Finset (Fin N))) :
    hold A (rs.map fun r => (r.1, r.2 ∩ hold A rs)) = hold A rs := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, h, -⟩ := mem_hold.1 hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hq
    exact (mem_inter.1 (mem_sdiff.1 h).1).2
  · intro hx
    obtain ⟨r, hr, h1, h2⟩ := mem_hold.1 hx
    refine mem_hold.2 ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, ?_, fun y hy => h2 y ?_⟩
    · exact mem_sdiff.2 ⟨mem_inter.2 ⟨(mem_sdiff.1 h1).1, hx⟩, (mem_sdiff.1 h1).2⟩
    · exact mem_sdiff.2 ⟨(mem_inter.1 (mem_sdiff.1 hy).1).1, (mem_sdiff.1 hy).2⟩

theorem openRounds : OpenRounds := fun N h E A hP hE => by
  have owes : ∀ n, ∀ r ∈ rounds E (play (holdOne A h) E n), ¬ r.2 ⊆ A :=
    play_keeps (fun rs => ∀ r ∈ rs, ¬ r.2 ⊆ A) (by simp)
      (fun s L hL rs I r hr => by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact fun sub => absurd (card_le_card sub) (not_le.2 (hE s L hL))
        · exact I r hr)
      fun rs H I e r hr => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
        exact (holdOne_some.1 e).2 ▸ hold_meets hq (I q hq)
  have waits := fun n r hr (e : r.2 = ∅) => owes n r hr (e ▸ empty_subset _)
  refine ⟨fun H hH => ?_, waits _, ?_⟩
  · obtain ⟨m, hm⟩ := mem_play hH
    obtain ⟨few, rfl⟩ := holdOne_some.1 hm
    exact ⟨(card_hold _).trans few, hold_disjoint _⟩
  · have := play_stops (σ := holdOne A h) hP h (fun n H e => by
      obtain ⟨few, rfl⟩ := holdOne_some.1 e
      exact ⟨by simpa using (card_hold _).trans few, few, holdOne_some.2 ⟨by simpa using few, hold_stable _⟩⟩) waits
    by_contra few
    simp [holdOne, few] at this
end LowerBounds.Copies.Burned
