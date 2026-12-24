import LowerBounds.Rounds.Witness.Shift
/-! # A member of the class that stands up to the birthday bound

The key is ideal: a uniform table that gives each challenge its one valid response. The scheme signs in one round at
one public commitment. A forger is *blind* if it does not read the table, which stands for a key that no efficient
program finds. The birthday forger with the plain conversion is blind, and it wins at no more than `4 √B` calls for each success.
No blind forger with `q` calls before its one session, and none after, wins with chance above `(q + 2)(q + 1) / 2B`,
beside one guess of a response. So the game is not won for free, and against this scheme the search is optimal up to a
small factor, if responses number `√B` or more. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle

/-- Two of at most `n` queried points have the same value with chance at most `n (n - 1) / 2` over the number of values. -/
theorem collide_tree {X Y L O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (P : Tree L X Y O) (n : ℕ)
    (hn : ∀ H, (P.tr H).length ≤ n) :
    pr (fun H : X → Y => ∃ e ∈ P.tr H, ∃ e' ∈ P.tr H, e.1 ≠ e'.1 ∧ H e.1 = H e'.1) ≤
      n * (n - 1) / 2 / Fintype.card Y := by
  let pts : (X → Y) → List X := fun H => (P.tr H).map Prod.fst
  let New : ℕ → X → (X → Y) → Prop := fun k x H => (pts H)[k]? = some x ∧ x ∉ (pts H).take k
  have h3 : ∀ k (l : List X), l[k]? = (l.take (k + 1))[k]? := fun k l => by simp
  have h4 : ∀ k (l : List X), l.take k = (l.take (k + 1)).take k := fun k l => by simp [List.take_take]
  have keep : ∀ k x H y, New k x H → (pts (update H x y)).take (k + 1) = (pts H).take (k + 1) := by
    intro k x H y hH
    have h1 := Tree.tr_take_congr H (update H x y) P k fun e he => by
      have : e.1 ≠ x := fun h => hH.2 (by
        rw [← h]; simp only [pts, ← List.map_take]; exact List.mem_map.2 ⟨e, he, rfl⟩)
      simp [update_of_ne this]
    simp only [pts, ← List.map_take, h1]
  have one : ∀ k x H y, New k x H → New k x (update H x y) := fun k x H y hH =>
    ⟨by rw [h3, keep k x H y hH, ← h3]; exact hH.1, by rw [h4, keep k x H y hH, ← h4]; exact hH.2⟩
  have inv : ∀ k x H y, New k x (update H x y) ↔ New k x H := fun k x H y =>
    ⟨fun h => by simpa using one k x _ (H x) h, one k x H y⟩
  have step : ∀ k : ℕ, pr (fun H => ∃ x ∈ (univ : Finset X), New k x H ∧ H x ∈ ((pts H).take k).map H) ≤
      k / Fintype.card Y := by
    intro k
    have h0 : (0 : ℝ) ≤ k / Fintype.card Y := by positivity
    refine (pr_exists_le _ _).trans ?_
    calc _ ≤ ∑ x, avg (fun H => ind (New k x H)) * ((k : ℝ) / Fintype.card Y) := by
          refine sum_le_sum fun x _ => ?_
          rw [pr_eq, avg_update x, ← avg_mul_right]
          refine avg_mono fun H => ?_
          by_cases hH : New k x H
          · rw [ind_pos hH, one_mul]
            refine le_trans (avg_mono fun y => ind_mono (r := y ∈ ((pts H).take k).map H) fun h => ?_)
              (avg_mem_le _ (by simp))
            have h2 := h.2
            rw [update_self, h4, keep k x H y hH, ← h4] at h2
            obtain ⟨a, ha, e⟩ := List.mem_map.1 h2
            exact List.mem_map.2 ⟨a, ha, by rwa [update_of_ne fun h' : a = x => hH.2 (h' ▸ ha)] at e⟩
          · rw [ind_neg hH, zero_mul]
            exact avg_le fun y => (ind_neg fun h => hH ((inv k x H y).1 h.1)).le
      _ = avg (fun H => ∑ x, ind (New k x H)) * ((k : ℝ) / Fintype.card Y) := by rw [← sum_mul, avg_sum]
      _ ≤ 1 * ((k : ℝ) / Fintype.card Y) := by
          refine mul_le_mul_of_nonneg_right (avg_le fun H => ?_) h0
          exact (sum_ind_le (p := True) _ _ (fun _ _ _ => trivial) fun x _ x' _ h h' =>
            Option.some_injective _ (h.1.symm.trans h'.1)).trans ind_le_one
      _ = _ := one_mul _
  have later : ∀ H a b, a ∈ pts H → b ∈ pts H → (pts H).idxOf b < (pts H).idxOf a → H a = H b →
      ∃ k ∈ range n, ∃ x ∈ (univ : Finset X), New k x H ∧ H x ∈ ((pts H).take k).map H := by
    intro H a b ha hb hlt e
    have h1 := List.idxOf_lt_length_iff.2 ha
    have hl : (pts H).length ≤ n := by simpa [pts] using hn H
    refine ⟨(pts H).idxOf a, mem_range.2 (by omega), a, mem_univ _, ⟨List.getElem?_idxOf ha, ?_⟩,
      List.mem_map.2 ⟨b, (List.mem_take_iff_idxOf_lt hb).2 hlt, e.symm⟩⟩
    rw [List.mem_take_iff_idxOf_lt ha]; exact lt_irrefl _
  calc _ ≤ pr (fun H => ∃ k ∈ range n, ∃ x ∈ (univ : Finset X), New k x H ∧ H x ∈ ((pts H).take k).map H) := by
        refine pr_mono ?_
        rintro H ⟨e, he, e', he', hne, hE⟩
        have ha : e.1 ∈ pts H := List.mem_map.2 ⟨e, he, rfl⟩
        have hb : e'.1 ∈ pts H := List.mem_map.2 ⟨e', he', rfl⟩
        rcases lt_trichotomy ((pts H).idxOf e.1) ((pts H).idxOf e'.1) with h | h | h
        exacts [later H _ _ hb ha h hE.symm, absurd ((List.idxOf_inj ha).1 h) hne, later H _ _ ha hb h hE]
    _ ≤ ∑ k ∈ range n, (k : ℝ) / Fintype.card Y := (pr_exists_le _ _).trans (sum_le_sum fun k _ => step k)
    _ = _ := by rw [← sum_div, sum_range_cast]

/-- Whoever sees one entry of a uniform table names another entry with chance one over the number of values. -/
theorem guess_entry {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [Nonempty Z] (c : Y) (g : Z → Y × Z) :
    pr (fun k : Y → Z => (g (k c)).1 ≠ c ∧ (g (k c)).2 = k (g (k c)).1) ≤ 1 / Fintype.card Z := by
  rw [pr_eq, avg_update c, avg_comm]
  refine avg_le fun z => le_trans (avg_mono (g := fun k : Y → Z => ind ((g z).2 = k (g z).1)) fun k => ind_mono fun h => ?_) ?_
  · simp only [update_self] at h
    rw [h.2, update_of_ne h.1]
  · rw [avg_eval (g z).1 fun a => ind ((g z).2 = a)]
    simpa using (avg_single (g z).2 fun _ => 1).le

variable (M Y Z : Type)

/-- The key is a table from challenges to responses. A session hashes the one commitment and reads the table there. -/
def ideal : Scheme (Y → Z) (Y → Z) M Unit Y Y Z where
  view k := k
  fmt k := ⟨id, fun c z => if z = k c then some () else none⟩
  session k _ R := some (R (), k (R ()))

/-- The lister names the one point of the session. -/
def idealList : Lister (ideal M Y Z) 1 1 where
  prog _ _ := .ask () () fun y => .ret [((), y)]
  calls _ _ _ := le_rfl
  size _ _ _ := le_rfl
  queried _ _ R e he := by
    obtain rfl : e = ((), R ()) := by simpa [Tree.run] using he
    simp [Tree.tr]

variable {M Y Z}

/-- The forger does not read the table. -/
def Blind (A : Forger (Y → Z) M Unit Y Z) : Prop := ∀ v v', A.pick v = A.pick v' ∧ A.finish v = A.finish v'

variable [Fintype M] [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]

omit [Fintype M] in
theorem ideal_ends (μ : M) : ends (idealList M Y Z) (same (Y → Z) Unit Y Z) μ = 1 := by
  refine pr_const fun x => ind_pos ⟨(), ⟨_, rfl, ?_⟩, ⟨(), _, _, rfl, if_pos rfl, ?_⟩, by simp [idealList, Tree.run]⟩ <;>
    simp [ideal, same]

/-- **The member falls at the bound.** With `B ≥ 10^6` challenges, the birthday forger is blind and costs at most
`4 √B` calls for each success. -/
theorem ideal_falls (hY : 10 ^ 6 ≤ Fintype.card Y) :
    let B := Fintype.card Y
    let m := requests 1 1 (Fintype.card Unit) B
    let m' := targets 1 1 (Fintype.card Unit) B
    ∀ (μ : Fin m → M) (μ' : Fin m' → M), Injective (Sum.elim μ μ') →
      (∀ π, Blind (birthday (idealList M Y Z) (same (Y → Z) Unit Y Z) μ μ' π)) ∧
      (m + m' : ℝ) ≤ 4 * √B * success (idealList M Y Z) (same (Y → Z) Unit Y Z) μ μ' := by
  intro B m m' μ μ' hinj
  have hB : (10 : ℝ) ^ 6 ≤ B := by exact_mod_cast hY
  have hs : (1000 : ℝ) ≤ √B := Real.le_sqrt_of_sq_le (by linarith)
  have hq : √(B : ℝ) * √B = B := Real.mul_self_sqrt (by positivity)
  refine ⟨fun π v v' => ⟨rfl, rfl⟩, ?_⟩
  have := cost _ _ _ _ _ _ _ Unit (ideal M Y Z) 1 1 B 0 (idealList M Y Z) (same (Y → Z) Unit Y Z) 0 1 μ μ' hinj le_rfl
    (by norm_num) (fun v => by rw [sub_zero, add_zero]; exact balanced Unit Y _) one_pos one_pos one_pos
    (by simp only [ideal_ends, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl])
    (by simp only [Fintype.card_unit, Nat.cast_one, one_mul, div_one]; nlinarith)
    (by simp only [Fintype.card_unit, Nat.cast_one, one_mul, Nat.cast_zero]; linarith)
  simpa [m, m'] using this

/-- **The member stands below the bound.** A blind forger with at most `q` calls wins with chance at most
`(q + 2)(q + 1) / 2B` for `B` challenges, plus one over the number of responses. -/
theorem ideal_stands (A : Forger (Y → Z) M Unit Y Z) (hA : Blind A) (q : ℕ)
    (hq : ∀ v H, ((A.pick v).tr H).length ≤ q) :
    pr (fun x : (Y → Z) × (M → Unit → Y) => (ideal M Y Z).Wins A x.1 x.2) ≤
      (q + 2) * (q + 1) / 2 / Fintype.card Y + 1 / Fintype.card Z := by
  let v₀ : Y → Z := fun _ => Classical.arbitrary Z
  let tree (k : Y → Z) : Tree Unit (M × Unit) Y Unit := (A.pick v₀).bind fun
    | none => .ret ()
    | some r => .ask () (r.1, ()) fun y => .ask () ((A.finish v₀ r.2 (y, k y)).1, ()) fun _ => .ret ()
  let Meet (k : Y → Z) (G : M × Unit → Y) : Prop :=
    ∃ e ∈ (tree k).tr G, ∃ e' ∈ (tree k).tr G, e.1 ≠ e'.1 ∧ G e.1 = G e'.1
  let Guess (k : Y → Z) (H : M → Unit → Y) : Prop := ∃ r, (A.pick v₀).run (uncurry H) = some r ∧
    (A.finish v₀ r.2 (H r.1 (), k (H r.1 ()))).2.1 ≠ H r.1 () ∧
    (A.finish v₀ r.2 (H r.1 (), k (H r.1 ()))).2.2 = k (A.finish v₀ r.2 (H r.1 (), k (H r.1 ()))).2.1
  refine (pr_mono (F := fun x => Meet x.1 (uncurry x.2) ∨ Guess x.1 x.2) ?_).trans
    ((pr_or_le _ _).trans (add_le_add ?_ ?_))
  · rintro ⟨k, H⟩ ⟨μ, note, σ, h1, h2, h3, w, z, h4, h5⟩
    obtain rfl : (H μ (), k (H μ ())) = σ := Option.some.inj h2
    simp only [ideal, (hA k v₀).1, (hA k v₀).2, id] at h1 h3 h4 h5
    have e := Option.some.inj h4
    have hz : z = k (H (A.finish v₀ note (H μ (), k (H μ ()))).1 w) := by
      by_contra h; simp [h] at h5
    by_cases hc : (A.finish v₀ note (H μ (), k (H μ ()))).2.1 = H μ ()
    · refine .inl ⟨((μ, ()), ()), ?_, (((A.finish v₀ note (H μ (), k (H μ ()))).1, ()), ()), ?_,
        fun h => h3 (congrArg Prod.fst h).symm, ?_⟩
      · simp [tree, Tree.tr_bind, h1, Tree.tr]
      · simp [tree, Tree.tr_bind, h1, Tree.tr, uncurry]
      · rw [e] at hc; exact hc.symm
    · exact .inr ⟨(μ, note), h1, hc, by rw [e]; exact hz⟩
  · rw [pr_eq, avg_prod]
    refine avg_le fun k => ?_
    have := collide_tree (tree k) (q + 2) fun G => by
      have := hq v₀ G
      simp only [tree, Tree.tr_bind, List.length_append]
      rcases (A.pick v₀).run G with _ | r <;> simp [Tree.tr] <;> omega
    rw [pr_eq, ← avg_equiv (Equiv.curry M Unit Y).symm] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rfl
    · push_cast; ring
  · rw [pr_eq, avg_prod, avg_comm]
    refine avg_le fun H => ?_
    rcases h : (A.pick v₀).run (uncurry H) with _ | r
    · exact avg_le fun k => (ind_neg fun ⟨r, e, _⟩ => by simp [h] at e).trans_le (by positivity)
    · refine le_trans (avg_mono fun k => ind_mono fun ⟨r', e, h'⟩ => ?_)
        ((pr_eq _).symm.trans_le (guess_entry (H r.1 ()) fun z => (A.finish v₀ r.2 (H r.1 (), z)).2))
      obtain rfl : r = r' := Option.some.inj (h.symm.trans e)
      exact h'

/-- With ML-DSA-65's number of challenges and `2^192` responses or more, a blind forger with `2^112` calls wins with
chance under 0.26. -/
theorem ideal_stands65 (hY : Fintype.card Y = ballSize 49) (hZ : 2 ^ 192 ≤ Fintype.card Z)
    (A : Forger (Y → Z) M Unit Y Z) (hA : Blind A) (hq : ∀ v H, ((A.pick v).tr H).length ≤ 2 ^ 112) :
    pr (fun x : (Y → Z) × (M → Unit → Y) => (ideal M Y Z).Wins A x.1 x.2) < 0.26 := by
  have hB : (2 : ℝ) ^ 225 ≤ Fintype.card Y := by
    rw [hY, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans sizes.2.1.1.le
  have hZ' : (2 : ℝ) ^ 192 ≤ Fintype.card Z := by exact_mod_cast hZ
  refine (ideal_stands A hA _ hq).trans_lt (lt_of_le_of_lt (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hB)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hZ')) (by norm_num))

end LowerBounds.Rounds.Witness
