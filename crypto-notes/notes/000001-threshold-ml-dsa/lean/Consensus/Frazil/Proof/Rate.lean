import Consensus.Frazil.Statement.Rate
/-! A count is the least, over earlier points, of the cap plus the gains less the sizes since that point. -/
noncomputable section
namespace Consensus.Frazil.Rate
open Classical
variable {z : Sizes}

def IsGain (x : ℝ × Act) : Prop := ∃ h, x.2 = .gain h
def gains (l : Log) : ℕ := l.countP fun x => IsGain x
def weight (z : Sizes) : Act → ℝ | .gain _ => 0 | .batch r => z.size r
def sizes (z : Sizes) (l : Log) : ℝ := ((l.map (·.2)).map (weight z)).sum

theorem count_snoc (l : Log) (x : ℝ × Act) : count z (l ++ [x]) = step z (count z l) x.2 := by simp [count]
theorem gains_gain (l : Log) (t : ℝ) (h : ℕ) : gains (l ++ [(t, .gain h)]) = gains l + 1 := by simp [gains, IsGain]
theorem gains_batch (l : Log) (t : ℝ) (r : ℕ) : gains (l ++ [(t, .batch r)]) = gains l := by simp [gains, IsGain]
theorem sizes_gain (l : Log) (t : ℝ) (h : ℕ) : sizes z (l ++ [(t, .gain h)]) = sizes z l := by simp [sizes, weight]
theorem sizes_batch (l : Log) (t : ℝ) (r : ℕ) : sizes z (l ++ [(t, .batch r)]) = sizes z l + z.size r := by
  simp [sizes, weight]

theorem low (hz : z.Ok) (l : Log) : ∃ a b, l = a ++ b ∧ z.g₀ + z.g * gains b - sizes z b ≤ count z l := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp [gains, sizes, count]⟩
  | append_singleton l x ih =>
    obtain ⟨a, b, rfl, h⟩ := ih
    obtain ⟨t, x⟩ := x
    rw [count_snoc]
    cases x with
    | gain k =>
      by_cases e : z.g₀ ≤ count z (a ++ b) + z.g
      · exact ⟨_, [], (List.append_nil _).symm, by simp [gains, sizes, step, e]⟩
      · refine ⟨a, b ++ [(t, .gain k)], List.append_assoc .., ?_⟩
        simp only [step, gains_gain, sizes_gain, min_eq_right (le_of_not_ge e)]
        push_cast; linarith
    | batch r =>
      refine ⟨a, b ++ [(t, .batch r)], List.append_assoc .., ?_⟩
      have := hz.2.2.2 r
      simp only [step, gains_batch, sizes_batch]
      split <;> linarith

theorem count_le (hz : z.Ok) (l : Log) : count z l ≤ z.g₀ := by
  induction l using List.reverseRecOn with
  | nil => simp [count]
  | append_singleton l x ih =>
    obtain ⟨t, x⟩ := x
    rw [count_snoc]
    cases x with
    | gain k => exact min_le_left _ _
    | batch r =>
      have := hz.2.2.2 r
      simp only [step]
      split <;> linarith

theorem high (hz : z.Ok) {μ : ℝ} (hμ : 0 ≤ μ) {l : Log} (hl : Covers z μ l) (a b c : Log) (e : l = a ++ b ++ c) :
    count z (a ++ b) ≤ z.g₀ + z.g * gains b - sizes z b := by
  induction b using List.reverseRecOn generalizing c with
  | nil => simpa [gains, sizes] using count_le hz a
  | append_singleton b x ih =>
    obtain ⟨t, x⟩ := x
    have h := ih ((t, x) :: c) (by simp [e])
    rw [← List.append_assoc, count_snoc]
    cases x with
    | gain k =>
      simp only [step, gains_gain, sizes_gain]
      refine (min_le_right _ _).trans ?_
      push_cast; linarith
    | batch r =>
      have := hl (a ++ b) t r c (by simp [e])
      simp only [step, gains_batch, sizes_batch]
      rw [if_pos (by linarith)]
      linarith

theorem sizes_le (hz : z.Ok) {l l' : Log} (h : (l.map (·.2)).Nodup) (h' : (l'.map (·.2)).Nodup)
    (sub : ∀ r, .batch r ∈ l.map (·.2) → .batch r ∈ l'.map (·.2)) : sizes z l ≤ sizes z l' := by
  unfold sizes
  rw [← List.sum_toFinset _ h, ← List.sum_toFinset _ h']
  have w : ∀ a, 0 ≤ weight z a := fun a => by cases a; exacts [le_rfl, hz.2.2.2 _]
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => w a
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
  cases a with
  | gain k => exact absurd rfl h2
  | batch r => exact List.mem_toFinset.2 (sub r (List.mem_toFinset.1 h1))

theorem countP_three {α : Type} (l : List α) (p a b c : α → Bool) (h : ∀ x ∈ l, p x → a x ∨ b x ∨ c x) :
    l.countP p ≤ l.countP a + l.countP b + l.countP c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.countP_cons]
    by_cases e : p x
    · rcases hx e with k | k | k <;> simp only [e, k, if_true] <;> omega
    · simp only [e, Bool.false_eq_true, if_false]; omega

theorem gains_in {y b : Log} (h : (y.map (·.2)).Nodup) :
    y.countP (fun x => IsGain x ∧ x.2 ∈ b.map (·.2)) ≤ gains b := by
  rw [gains, List.countP_eq_length_filter, List.countP_eq_length_filter, ← List.length_map (f := (·.2)),
    ← List.length_map (f := (·.2)) (as := b.filter _)]
  refine (List.subperm_of_subset (h.sublist (List.filter_sublist.map _)) fun a ha => ?_).length_le
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨⟨k, e⟩, hb⟩ : IsGain x ∧ x.2 ∈ b.map (·.2) := by simpa using (List.mem_filter.1 hx).2
  obtain ⟨w, hw, e'⟩ := List.mem_map.1 hb
  exact List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, by simp only [decide_eq_true_eq]; exact ⟨k, e'.trans e⟩⟩, e'⟩

/-- The part of a list from the first to the last entry with a property. -/
theorem span {α : Type} {P : α → Prop} {l : List α} (h : ∃ x ∈ l, P x) :
    ∃ a y e c, l = a ++ y ++ e :: c ∧ P e ∧ (∀ x ∈ a, ¬ P x) ∧ (∀ x ∈ c, ¬ P x) ∧
      ∃ f, P f ∧ (y ++ [e]).head? = some f := by
  have last : ∃ l₁ e c, l = l₁ ++ e :: c ∧ P e ∧ ∀ x ∈ c, ¬ P x := by
    induction l using List.reverseRecOn with
    | nil => simp at h
    | append_singleton l x ih =>
      by_cases hx : P x
      · exact ⟨l, x, [], rfl, hx, by simp⟩
      · obtain ⟨w, hw, pw⟩ := h
        rcases List.mem_append.1 hw with hw | hw
        · obtain ⟨l₁, e, c, rfl, pe, hc⟩ := ih ⟨w, hw, pw⟩
          refine ⟨l₁, e, c ++ [x], by simp, pe, fun u hu => ?_⟩
          rcases List.mem_append.1 hu with hu | hu
          · exact hc u hu
          · rwa [List.mem_singleton.1 hu]
        · exact absurd (List.mem_singleton.1 hw ▸ pw) hx
  obtain ⟨l₁, e, c, rfl, pe, hc⟩ := last
  refine ⟨l₁.takeWhile (¬ P ·), l₁.dropWhile (¬ P ·), e, c, by rw [List.takeWhile_append_dropWhile], pe,
    fun x hx => by simpa using List.mem_takeWhile_imp hx, hc, ?_⟩
  rcases hd : l₁.dropWhile (¬ P ·) with _ | ⟨f, y⟩
  · exact ⟨e, pe, rfl⟩
  · have := List.head?_dropWhile_not (fun x => decide (¬ P x)) l₁
    rw [hd] at this
    exact ⟨f, by simpa using this, rfl⟩

theorem many_holds : Many := by
  intro z lead place hz ht hw hc pre v r post e
  have hm : 0 ≤ 2 * z.m * z.g := by have := hz.1; positivity
  obtain ⟨a, b, rfl, hlow⟩ := low hz pre
  -- the requests that the place took since this point, with the present one
  let B : Log := b ++ [(v, .batch r)]
  have eB : place = a ++ B ++ post := by simp [B, e]
  have subB : B.Sublist place := by rw [eB]; exact (List.sublist_append_right a B).trans (List.sublist_append_left _ _)
  let P (x : ℝ × Act) : Prop := ∃ q, x.2 = .batch q ∧ .batch q ∈ B.map (·.2)
  have taken : ∀ {x}, x ∈ lead → P x → ∃ w q, x.2 = .batch q ∧ (w, .batch q) ∈ B ∧ x.1 ≤ w ∧ w ≤ x.1 + z.δ := by
    rintro ⟨u, _⟩ hx ⟨q, rfl, hq⟩
    obtain ⟨⟨w, _⟩, hw, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u', h1, h2, h3⟩ := ht.sent w q (subB.subset hw)
    obtain rfl : u = u' := congrArg Prod.fst (List.inj_on_of_nodup_map ht.once.1 hx h1 rfl)
    exact ⟨w, q, rfl, hw, h2, h3⟩
  obtain ⟨u, hu, -⟩ := ht.sent v r (subB.subset (by simp [B]))
  obtain ⟨x, y, l, c, el, pl, hx, hcc, f, pf, hf⟩ := span (P := P) ⟨_, hu, r, rfl, by simp [B]⟩
  have subY : (y ++ [l]).Sublist lead := by
    rw [el, List.append_assoc]
    exact (List.Sublist.append_left (List.cons_sublist_cons.2 (List.nil_sublist c)) y).trans (List.sublist_append_right _ _)
  have suby : y.Sublist lead := (List.sublist_append_left y [l]).trans subY
  have fY : f ∈ y ++ [l] := List.mem_of_mem_head? hf
  obtain ⟨wl, ql, l1, l2, l3, -⟩ := taken (subY.subset (by simp)) pl
  obtain ⟨wf, qf, -, f2, -, f4⟩ := taken (subY.subset fY) pf
  obtain ⟨ul, l'⟩ := l
  obtain rfl : l' = .batch ql := l1
  have test := hc (x ++ y) ul ql c el
  have hhigh := high hz hm hc x y _ el
  have hs : sizes z B ≤ sizes z (y ++ [(ul, .batch ql)]) := by
    refine sizes_le hz (ht.once.2.sublist (subB.map _)) (ht.once.1.sublist (subY.map _)) fun q hq => ?_
    obtain ⟨⟨w, _⟩, hw, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u', h1, -⟩ := ht.sent w q (subB.subset hw)
    have pq : P (u', .batch q) := ⟨q, rfl, hq⟩
    rw [el] at h1
    simp only [List.mem_append, List.mem_cons] at h1
    rcases h1 with (h1 | h1) | h1 | h1
    · exact absurd pq (hx _ h1)
    · exact List.mem_map.2 ⟨_, List.mem_append_left _ h1, rfl⟩
    · exact List.mem_map.2 ⟨(u', .batch q), by rw [h1]; simp, rfl⟩
    · exact absurd pq (hcc _ h1)
  have ordB : ∀ w ∈ B, w.1 ≤ v := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact (List.pairwise_append.1 (ht.ordered.2.sublist subB)).2.2 w hw _ (List.mem_singleton_self _)
    · rw [List.mem_singleton.1 hw]
  have hg : gains y ≤ gains b + window z lead f.1 + window z lead (v - z.τ) := by
    refine (countP_three y _ (fun x => IsGain x ∧ x.2 ∈ b.map (·.2))
      (fun x => (∃ h, x.2 = .gain h) ∧ f.1 ≤ x.1 ∧ x.1 ≤ f.1 + z.τ + z.δ)
      (fun x => (∃ h, x.2 = .gain h) ∧ v - z.τ ≤ x.1 ∧ x.1 ≤ v - z.τ + z.τ + z.δ) ?_).trans
      (add_le_add (add_le_add (gains_in (ht.once.1.sublist (suby.map _))) suby.countP_le) suby.countP_le)
    rintro ⟨t, k⟩ hy hk
    obtain ⟨h, rfl⟩ : ∃ h, k = .gain h := of_decide_eq_true hk
    simp only [decide_eq_true_eq]
    have ord := ht.ordered.1.sublist subY
    have up : t ≤ ul := (List.pairwise_append.1 ord).2.2 _ hy _ (List.mem_singleton_self _)
    have down : f.1 ≤ t := by
      rcases y with _ | ⟨f', y⟩
      · simp at hy
      · obtain rfl : f' = f := by simpa using hf
        rcases List.mem_cons.1 hy with e' | e'
        · rw [← e']
        · exact (List.pairwise_cons.1 ord).1 _ (List.mem_append_left _ e')
    have late : v ≤ t + z.τ → (∃ h', Act.gain h = .gain h') ∧ v - z.τ ≤ t ∧ t ≤ v - z.τ + z.τ + z.δ := fun hv =>
      ⟨⟨h, rfl⟩, by linarith, by have := ordB _ l2; have := hz.2.2.1; simp only at *; linarith⟩
    obtain ⟨near, ⟨s, hs⟩ | none⟩ := ht.seen t h (suby.subset hy)
    · have n := abs_le.1 (near s hs)
      have ord' := ht.ordered.2
      rw [eB] at hs ord'
      rcases List.mem_append.1 hs with hs | hs
      · rcases List.mem_append.1 hs with hs | hs
        · have := (List.pairwise_append.1 (List.pairwise_append.1 ord').1).2.2 _ hs _ f2
          exact .inr (.inl ⟨⟨h, rfl⟩, down, by simp only at *; linarith⟩)
        · rcases List.mem_append.1 hs with hs | hs
          · exact .inl ⟨⟨h, rfl⟩, List.mem_map.2 ⟨_, hs, rfl⟩⟩
          · simp at hs
      · have := (List.pairwise_append.1 ord').2.2 (v, .batch r) (by simp [B]) _ hs
        exact .inr (.inr (late (by simp only at this; linarith)))
    · exact .inr (.inr (late (none (v, .batch r) (subB.subset (by simp [B])))))
  have hg' : (gains y : ℝ) ≤ gains b + 2 * z.m := by
    have := hw f.1; have := hw (v - z.τ)
    exact_mod_cast (by omega : gains y ≤ gains b + 2 * z.m)
  rw [sizes_batch, sizes_batch] at hs
  have := mul_le_mul_of_nonneg_left hg' hz.1
  linarith

theorem window_le {l : Log} (nd : (l.map (·.2)).Nodup) {a : ℝ} (s : Finset ℕ)
    (h : ∀ t k, (t, .gain k) ∈ l → a ≤ t → t ≤ a + z.τ + z.δ → k ∈ s) : window z l a ≤ s.card := by
  rw [window, List.countP_eq_length_filter, ← List.length_map (f := (·.2)), ← Finset.length_toList,
    ← List.length_map (f := Act.gain)]
  refine (List.subperm_of_subset (nd.sublist (List.filter_sublist.map _)) fun x hx => ?_).length_le
  obtain ⟨⟨t, _⟩, hm, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
  obtain ⟨⟨k, rfl⟩, h3, h4⟩ := of_decide_eq_true h2
  exact List.mem_map.2 ⟨k, Finset.mem_toList.2 (h t k h1 h3 h4), rfl⟩

theorem one_holds : One := by
  intro z lead place hz ht apart hc
  refine many_holds { z with m := 1 } lead place hz ⟨ht.ordered, ht.once, ht.sent, ht.seen⟩ (fun a => ?_)
    fun before t r after e => (hc before t r after e).trans_eq (by simp only [Nat.cast_one, mul_one]; rfl)
  by_cases n : ∃ t k, (t, Act.gain k) ∈ lead ∧ a ≤ t ∧ t ≤ a + z.τ + z.δ
  · obtain ⟨t, k, h1, h2, h3⟩ := n
    refine (window_le ht.once.1 {k} fun t' k' h4 h5 h6 => ?_).trans (by simp)
    by_contra ne
    have := apart t' k' t k h4 h1 (by simpa using ne)
    have := abs_le.2 (show -(z.τ + z.δ) ≤ t' - t ∧ t' - t ≤ z.τ + z.δ from ⟨by simp only at *; linarith, by simp only at *; linarith⟩)
    linarith
  · exact (window_le ht.once.1 ∅ fun t k h1 h2 h3 => absurd ⟨t, k, h1, h2, h3⟩ n).trans (by simp)

theorem table_holds : Table := by
  intro z N i lead hN hτ hδ nd steady a
  -- the heights in the window lie among twelve in a row
  let b := ⌈(a - 0.5) * 7.5⌉₊
  have key : window z lead a ≤ ((Finset.Ico b (b + 12)).filter (· % N = i)).card := by
    refine window_le nd _ fun t k h1 h2 h3 => ?_
    obtain ⟨e, h4, h5⟩ := steady t k h1
    rw [hτ] at h5; rw [hτ, hδ] at h3
    have lo : b ≤ k := Nat.ceil_le.2 (by norm_num at h5 ⊢; linarith)
    have hb : (a - 0.5) * 7.5 ≤ b := Nat.le_ceil _
    have hi : (k : ℝ) < b + 12 := by norm_num at h3 h4 hb; linarith
    exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨lo, by exact_mod_cast hi⟩, e⟩
  have few : ∀ m, 0 < N → 12 ≤ m * N → ((Finset.Ico b (b + 12)).filter (· % N = i)).card ≤ m := fun m h0 hm => by
    refine (Finset.card_le_card_of_injOn (fun k => (k - b) / N) (t := Finset.range m) (fun k hk => ?_)
      fun k hk k' hk' e => ?_).trans (by simp)
    · have := Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1
      exact Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega))
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hk'
      have h1 := (Finset.mem_Ico.1 h1).1
      have h3 := (Finset.mem_Ico.1 h3).1
      have m1 : (k - b) % N = (k' - b) % N := by
        have : k - b + b ≡ k' - b + b [MOD N] := by
          rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h3]; exact h2.trans h4.symm
        exact Nat.ModEq.add_right_cancel' b this
      have := Nat.div_add_mod (k - b) N
      have := Nat.div_add_mod (k' - b) N
      simp only at e
      rw [e, m1] at *
      omega
  refine key.trans (few _ hN ?_)
  have := Nat.lt_mul_div_succ 11 hN
  rw [Nat.mul_comm]; omega

end Consensus.Frazil.Rate
