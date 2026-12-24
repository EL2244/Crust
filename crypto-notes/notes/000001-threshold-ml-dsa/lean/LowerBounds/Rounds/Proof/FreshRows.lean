import LowerBounds.Rounds.Proof.FreshOmitted
/-! The birthday search on the whole oracle: couple it with a scheme that reads one row at a time. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle
variable {Ω S V M W Y C Z Cl : Type} {Q K L m m' : ℕ} {A : Whole Ω S V M W Y C Z Q} (Λ : A.Lister K L)
  (T : Convert V W C Z Cl) (ν : Fin m ⊕ Fin m' → M)

/-- The rows that a run touches. -/
def rows {L' O : Type} (P : Tree L' (M × W) Y O) (H : M → W → Y) : List M := (P.tr (uncurry H)).map (·.1.1)

/-- The rows of the drawn messages come from `H'`, and all others from `H`. -/
def mix (H H' : M → W → Y) : M → W → Y := fun a => if ∃ k, ν k = a then H' a else H a

theorem run_eq {L' O : Type} (P : Tree L' (M × W) Y O) {H H' : M → W → Y} (h : ∀ a ∈ rows P H, H a = H' a) :
    P.run (uncurry H) = P.run (uncurry H') ∧ P.tr (uncurry H) = P.tr (uncurry H') :=
  Tree.run_congr _ _ P fun e he => congrFun (h _ (List.mem_map.2 ⟨e, he, rfl⟩)) e.1.2

variable (A) in
/-- The scheme on one row. All other rows come from a background oracle that is part of the state. A session that
touches the row of another drawn message counts as failed. -/
def Whole.loc : Scheme (Ω × (M → W → Y)) (V × (M → W → Y)) M W Y C Z where
  view x := (A.view ((A.setup x.1).run (uncurry x.2)), x.2)
  fmt v := A.fmt v.1
  session x μ R :=
    if ∃ k, ν k ≠ μ ∧ ν k ∈ rows (A.session ((A.setup x.1).run (uncurry x.2)) μ) (update x.2 μ R) then none
    else (A.session ((A.setup x.1).run (uncurry x.2)) μ).run (uncurry (update x.2 μ R))

def Whole.Lister.loc : LowerBounds.Rounds.Lister (A.loc ν) K L where
  prog v μ := onRow μ v.2 (Λ.prog v.1 μ)
  calls x μ R := by
    rw [tr_onRow, List.length_map]; exact (List.length_filter_le ..).trans (Λ.calls _ _ _)
  size x μ R := by rw [run_onRow]; exact Λ.size _ _ _
  queried x μ R e he := by
    rw [run_onRow] at he
    obtain ⟨h1, h2⟩ := Λ.queried _ _ _ e he
    refine ⟨?_, by simpa [uncurry] using h2⟩
    rw [tr_onRow]
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, by simp⟩, rfl⟩

def Convert.loc : Convert (V × (M → W → Y)) W C Z Cl where
  cls v := T.cls v.1
  target v := T.target v.1
  φ v := T.φ v.1
  conv v := T.conv v.1

/-- The set-up touches the row of a drawn message, or a lister touches the row of another drawn message. -/
def Bad (ω : Ω) (H H' : M → W → Y) : Prop :=
  (∃ k, ν k ∈ rows (A.setup ω) H) ∨ ∃ i k, k ≠ .inl i ∧
    ν k ∈ rows (Λ.prog (A.view ((A.setup ω).run (uncurry H))) (ν (.inl i))) (update H (ν (.inl i)) (H' (ν (.inl i))))

theorem mix_drawn (H H' : M → W → Y) (k) : mix ν H H' (ν k) = H' (ν k) := if_pos ⟨k, rfl⟩

theorem update_eq_mix (H H' : M → W → Y) (k) (a : M) (h : ∀ k', ν k' ≠ ν k → ν k' ≠ a) :
    update H (ν k) (H' (ν k)) a = mix ν H H' a := by
  by_cases ha : a = ν k
  · rw [ha, update_self, mix_drawn]
  · rw [update_of_ne ha, mix, if_neg]
    rintro ⟨k', rfl⟩
    exact h k' ha rfl

theorem wins_of_loc (π : Fin m' → Cl) (ω : Ω) (H H' : M → W → Y) (hb : ¬Bad Λ ν ω H H')
    (hw : (A.loc ν).Wins (birthday (Λ.loc ν) T.loc (ν ∘ .inl) (ν ∘ .inr) π) (ω, H) H') :
    A.Wins (Whole.birthday Λ T ν π) ω (mix ν H H') := by
  simp only [Bad, not_or, not_exists, not_and] at hb
  have hs := run_eq (A.setup ω) (H := H) (H' := mix ν H H') fun a ha => by
    rw [mix, if_neg]; rintro ⟨k, rfl⟩; exact hb.1 k ha
  obtain ⟨μ, note, σ, hp, hσ, hne, hv⟩ := hw
  set s := (A.setup ω).run (uncurry H) with hsdef
  have hl : ∀ i, (onRow (ν (.inl i)) H (Λ.prog (A.view s) (ν (.inl i)))).run (uncurry H' ∘ fun x => (ν (.inl i), x)) =
      (Λ.prog (A.view s) (ν (.inl i))).run (uncurry (mix ν H H')) := fun i => by
    rw [run_onRow]
    exact (run_eq _ fun a ha => update_eq_mix ν H H' _ a fun k' hk' e =>
      hb.2 i k' (fun e' => hk' (e' ▸ rfl)) (e ▸ ha)).1
  have hy : ∀ u x, uncurry H' (ν (.inr u), x) = uncurry (mix ν H H') (ν (.inr u), x) := fun u x => by
    simp only [uncurry, mix_drawn]
  have hp' : ((Whole.birthday Λ T ν π).pick (A.view s)).run (uncurry (mix ν H H')) = some (μ, note) := by
    rw [← hp]
    simp only [birthday, Whole.birthday, Tree.run_bind, Tree.run_map, Tree.run_all, Tree.run_relabel, Tree.run,
      Whole.loc, Whole.Lister.loc, Convert.loc, comp_apply, ← hsdef, hl, hy]
    rfl
  obtain ⟨i, u, rfl, hu⟩ : ∃ i u, μ = ν (.inl i) ∧ note.1 = ν (.inr u) := by
    simp only [Whole.birthday, Tree.run_bind, Tree.run_map] at hp'
    split at hp'
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hp')
      exact ⟨_, _, h1.symm, by rw [← h2]⟩
    · exact absurd hp' (by simp)
  simp only [Whole.loc] at hσ
  split_ifs at hσ with ht
  simp only [not_exists, not_and] at ht
  refine ⟨_, note, σ, hs.1 ▸ hp', ?_, hne, fun e he h => ?_, ?_⟩
  · rw [← hs.1, ← hσ]
    exact (run_eq _ fun a ha => update_eq_mix ν H H' _ a fun k' hk' e => ht k' hk' (e ▸ ha)).1.symm
  · rw [← hs.2] at he
    exact hb.1 (.inr u) (List.mem_map.2 ⟨e, he, h.trans hu⟩)
  · rw [← hs.1]
    change (A.fmt (A.view s)).Valid (mix ν H H' note.1) _
    rw [hu, mix_drawn, ← hu]
    exact hv

variable [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y]

omit [Fintype Ω] [Nonempty Ω] [Nonempty M] in
theorem avg_mix (f : (M → W → Y) → ℝ) : avg f = avg fun H => avg fun H' => f (mix ν H H') := by
  let Ψ : (M → W → Y) × (M → W → Y) → (M → W → Y) × (M → W → Y) := fun p => (mix ν p.1 p.2, mix ν p.2 p.1)
  have hΨ : Involutive Ψ := by
    rintro ⟨H, H'⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> by_cases h : ∃ k, ν k = a <;> simp [Ψ, mix, h]
  rw [← avg_prod fun p : (M → W → Y) × (M → W → Y) => f (mix ν p.1 p.2), ← avg_fst (β := M → W → Y) f]
  exact (avg_bij hΨ.bijective fun p => f p.1).symm

omit [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y] in
/-- A drawn message lies in a list that is made without it with chance at most the list's length over `|M|`. -/
theorem drawn_mem_le {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) (l : (ι → M) → List M) {b : ℝ}
    (hl : ∀ ν, (l ν).length ≤ b) (hk : ∀ ν a, l (update ν k a) = l ν) :
    avg (fun ν : ι → M => ind (ν k ∈ l ν)) ≤ b / Fintype.card M := by
  rw [avg_update k]
  refine avg_le fun ν => ?_
  simp only [update_self, hk]
  exact avg_mem_le _ (hl ν)

omit [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem bad_le (ω : Ω) (H H' : M → W → Y) : avg (fun ν : Fin m ⊕ Fin m' → M => ind (Bad Λ ν ω H H')) ≤
    (m + m') * (Q + m * L) / Fintype.card M := by
  let l : Fin m → (Fin m ⊕ Fin m' → M) → List M := fun i ν =>
    rows (Λ.prog (A.view ((A.setup ω).run (uncurry H))) (ν (.inl i))) (update H (ν (.inl i)) (H' (ν (.inl i))))
  calc _ ≤ avg fun ν : Fin m ⊕ Fin m' → M => ∑ k, ind (ν k ∈ rows (A.setup ω) H) +
          ∑ i, ∑ k, ind (k ≠ .inl i) * ind (ν k ∈ l i ν) := by
        refine avg_mono fun ν => (ind_le_add (r := ∃ k ∈ univ, ν k ∈ rows (A.setup ω) H)
          (s := ∃ i ∈ univ, ∃ k ∈ univ, k ≠ .inl i ∧ ν k ∈ l i ν) fun h hn => ?_).trans
          (add_le_add (ind_exists_le _ _) ((ind_exists_le _ _).trans (sum_le_sum fun i _ => ?_)))
        · rcases h with ⟨k, h⟩ | ⟨i, k, h⟩
          · exact ⟨k, mem_univ _, h⟩
          · exact absurd ⟨i, mem_univ _, k, mem_univ _, h⟩ hn
        · simpa only [ind_and] using ind_exists_le univ fun k => k ≠ .inl i ∧ ν k ∈ l i ν
    _ ≤ ∑ _k : Fin m ⊕ Fin m', (Q : ℝ) / Fintype.card M +
          ∑ _i : Fin m, ∑ _k : Fin m ⊕ Fin m', (L : ℝ) / Fintype.card M := by
        simp only [avg_add, avg_sum, avg_mul_left]
        refine add_le_add (sum_le_sum fun k _ => drawn_mem_le k (fun _ => rows (A.setup ω) H) (fun _ => ?_)
          fun _ _ => rfl) (sum_le_sum fun i _ => sum_le_sum fun k _ => ?_)
        · simpa [rows] using A.setup_calls ω _
        · by_cases hk : k = .inl i
          · rw [ind_neg (not_not.2 hk), zero_mul]; positivity
          · rw [ind_pos hk, one_mul]
            exact drawn_mem_le k (l i) (fun ν => by simpa [l, rows] using Λ.calls _ _ _) fun ν a => by
              simp only [l, update_of_ne (Ne.symm hk)]
    _ = _ := by simp; ring

omit [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y] in
theorem collide_le {ι : Type} [Fintype ι] [DecidableEq ι] :
    avg (fun ν : ι → M => ind (¬Injective ν)) ≤ Fintype.card ι * Fintype.card ι / Fintype.card M := by
  calc _ ≤ avg fun ν : ι → M => ∑ k, ∑ k', ind (k' ≠ k) * ind (ν k ∈ [ν k']) := by
        refine avg_mono fun ν => (ind_mono (r := ∃ k ∈ univ, ∃ k' ∈ univ, k' ≠ k ∧ ν k ∈ [ν k']) fun h => ?_).trans
          ((ind_exists_le _ _).trans (sum_le_sum fun k _ => ?_))
        · simp only [Injective, not_forall] at h
          obtain ⟨a, b, h1, h2⟩ := h
          exact ⟨a, mem_univ _, b, mem_univ _, Ne.symm h2, by simp [h1]⟩
        · simpa only [ind_and] using ind_exists_le univ fun k' => k' ≠ k ∧ ν k ∈ [ν k']
    _ ≤ ∑ _k : ι, ∑ _k' : ι, (1 : ℝ) / Fintype.card M := by
        simp only [avg_sum, avg_mul_left]
        refine sum_le_sum fun k _ => sum_le_sum fun k' _ => ?_
        by_cases hk : k' = k
        · rw [ind_neg (not_not.2 hk), zero_mul]; positivity
        · rw [ind_pos hk, one_mul]
          exact drawn_mem_le k (fun ν => [ν k']) (fun _ => by simp) fun ν a => by simp only [update_of_ne hk]
    _ = _ := by simp; ring

/-- On average over the drawn messages, a session of the one-row scheme ends on its list nearly as often. -/
theorem ends_loc (i : Fin m) : Whole.ends Λ T - (m + m' + 1) * Q / Fintype.card M ≤
    avg fun ν : Fin m ⊕ Fin m' → M => ends (Λ.loc ν) T.loc (ν (.inl i)) := by
  let G : M → Ω → (M → W → Y) → Prop := fun μ ω H =>
    ∃ w, (A.fmt (A.view ((A.setup ω).run (uncurry H)))).Lands (H μ)
      ((A.session ((A.setup ω).run (uncurry H)) μ).run (uncurry H)) w ∧
      T.Moves (A.fmt (A.view ((A.setup ω).run (uncurry H)))) (A.view ((A.setup ω).run (uncurry H)))
        ((A.session ((A.setup ω).run (uncurry H)) μ).run (uncurry H)) w ∧
      (w, H μ w) ∈ (Λ.prog (A.view ((A.setup ω).run (uncurry H))) μ).run (uncurry H)
  let l : Ω → (M → W → Y) → (W → Y) → (Fin m ⊕ Fin m' → M) → List M := fun ω H R ν =>
    rows (A.session ((A.setup ω).run (uncurry H)) (ν (.inl i))) (update H (ν (.inl i)) R)
  let N : (Fin m ⊕ Fin m' → M) → Ω → (M → W → Y) → (W → Y) → ℝ := fun ν ω H R =>
    ind (ν (.inl i) ∈ rows (A.setup ω) H) + ∑ k, ind (k ≠ .inl i) * ind (ν k ∈ l ω H R ν)
  have hN : ∀ ω H R, avg (fun ν => N ν ω H R) ≤ (m + m' + 1) * Q / Fintype.card M := fun ω H R => by
    calc _ ≤ (Q : ℝ) / Fintype.card M + ∑ _k : Fin m ⊕ Fin m', (Q : ℝ) / Fintype.card M := by
          simp only [N, avg_add, avg_sum, avg_mul_left]
          refine add_le_add (drawn_mem_le _ (fun _ => rows (A.setup ω) H) (fun _ => ?_) fun _ _ => rfl)
            (sum_le_sum fun k _ => ?_)
          · simpa [rows] using A.setup_calls ω _
          · by_cases hk : k = .inl i
            · rw [ind_neg (not_not.2 hk), zero_mul]; positivity
            · rw [ind_pos hk, one_mul]
              exact drawn_mem_le k (l ω H R) (fun ν => by simpa [l, rows] using A.session_calls _ _ _) fun ν a => by
                simp only [l, update_of_ne (Ne.symm hk)]
      _ = _ := by simp; ring
  have hG : Whole.ends Λ T = avg fun ν : Fin m ⊕ Fin m' → M => avg fun ω => avg fun H : M → W → Y =>
      avg fun R => ind (G (ν (.inl i)) ω (update H (ν (.inl i)) R)) := by
    rw [avg_eval (Sum.inl i) fun μ => avg fun ω => avg fun H : M → W → Y => avg fun R => ind (G μ ω (update H μ R)),
      Whole.ends, pr_eq, avg_prod]
    congr 1; funext μ
    rw [avg_prod]
    congr 1; funext ω
    exact avg_update μ fun H => ind (G μ ω H)
  have hN' : (avg fun ν : Fin m ⊕ Fin m' → M => avg fun ω => avg fun H : M → W → Y => avg fun R => N ν ω H R) ≤
      (m + m' + 1) * Q / Fintype.card M := by
    rw [avg_comm]
    refine avg_le fun ω => ?_
    rw [avg_comm]
    refine avg_le fun H => ?_
    rw [avg_comm]
    exact avg_le fun R => hN ω H R
  rw [hG, sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl hN')
  rw [← avg_add]
  refine avg_mono fun ν => ?_
  rw [ends, pr_eq, avg_prod, avg_prod (α := Ω), ← avg_add]
  refine avg_mono fun ω => ?_
  rw [← avg_add]
  refine avg_mono fun H => ?_
  rw [← avg_add]
  refine avg_mono fun R => ?_
  refine (ind_le_add (s := ν (.inl i) ∈ rows (A.setup ω) H ∨ ∃ k ∈ univ, k ≠ .inl i ∧ ν k ∈ l ω H R ν)
    fun h hn => ?_).trans (add_le_add le_rfl ?_)
  · simp only [not_or, not_exists, not_and, mem_univ, true_imp_iff] at hn
    have hs := (run_eq (A.setup ω) (H := H) (H' := update H (ν (.inl i)) R) fun a ha =>
      (update_of_ne (fun e : a = ν (.inl i) => hn.1 (e ▸ ha)) _ _).symm).1
    obtain ⟨w, h1, h2, h3⟩ := h
    rw [← hs, update_self] at h1 h3
    rw [← hs] at h2
    have hses : (A.loc ν).session (ω, H) (ν (.inl i)) R = (A.session ((A.setup ω).run (uncurry H)) (ν (.inl i))).run
        (uncurry (update H (ν (.inl i)) R)) := if_neg fun ⟨k, hk, hm⟩ => hn.2 k (fun e => hk (e ▸ rfl)) hm
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [hses]; exact h1
    · rw [hses]; exact h2
    · simp only [Whole.Lister.loc, run_onRow]; exact h3
  · refine (ind_le_add (r := ν (.inl i) ∈ rows (A.setup ω) H) fun h hn => h.resolve_right hn).trans
      (add_le_add le_rfl ?_)
    simpa only [ind_and] using ind_exists_le univ fun k => k ≠ .inl i ∧ ν k ∈ l ω H R ν

end LowerBounds.Rounds
