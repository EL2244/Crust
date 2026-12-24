import Rep3.Spec.Listing
/-! Condition (L1), as an induction principle. -/
namespace Faest.Rep3.Three.Priv
variable {inputs : Party → Nat} {coins : Nat} {before branch : List Instr}

theorem prefix_induction {α : Type} (l : List α) (Q : List α → Prop) (nil : Q [])
    (step : ∀ a x b, l = a ++ x :: b → Q a → Q (a ++ [x])) : Q l := by
  suffices ∀ b a, l = a ++ b → Q a → Q l from this l [] rfl nil
  intro b
  induction b with
  | nil => intro a e q; simpa [e] using q
  | cons x b ih => exact fun a e q => ih (a ++ [x]) (by simp [e]) (step a x b e q)

theorem defined_finite (inputs before) : ∃ l : List Wire, ∀ w, Defined inputs before w → w ∈ l := by
  refine ⟨((List.finRange 3).flatMap fun i => (List.range (inputs i)).map (.input i)) ++
    (before.filterMap fun | .coin j => some (.coin j) | .mask n _ => some (.mask n) | _ => none) ++
    (products before).map (.result ·.name), fun w h => ?_⟩
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  cases w with
  | input i j => exact .inl (.inl ⟨i, List.mem_finRange i, j, List.mem_range.2 h, rfl⟩)
  | coin j => exact .inl (.inr ⟨_, h, rfl⟩)
  | mask n => obtain ⟨F, h⟩ := h; exact .inl (.inr ⟨_, h, rfl⟩)
  | result n => obtain ⟨p, h, rfl, -⟩ := h; exact .inr ⟨p, h, rfl⟩

theorem uses_defined {l : Lin} (h : l.Available inputs before) {w} (u : l.Uses w) : Defined inputs before w := by
  obtain ⟨s, v, ne⟩ := u
  refine Classical.byContradiction fun no => ne (h.2 _ _ (fun w' d => ?_) fun _ _ => rfl)
  exact ite_eq_right fun (e : w' = w) => no (e ▸ d)

theorem uses_congr {l : Lin} (h : l.Available inputs before) {s t : State} (hp : s.pub = t.pub)
    (hv : ∀ w, l.Uses w → s.val w = t.val w) : l s = l t := by
  obtain ⟨ws, hw⟩ := defined_finite inputs before
  replace hw : ∀ w, Defined inputs before w → w ∈ ws ∨ s.val w = t.val w := fun w d => .inl (hw w d)
  induction ws generalizing s with
  | nil => exact h.2 _ _ (fun w d => by simpa using hw w d) fun _ _ => by rw [hp]
  | cons a ws ih =>
    by_cases u : l.Uses a
    · exact ih hp hv fun w d => by have := hw w d; have := hv a u; grind
    · rw [← show l (s.set a (t.val a)) = l s from Classical.byContradiction fun ne => u ⟨_, _, ne⟩]
      exact ih hp (fun w x => by have := hv w x; simp only [State.set]; grind)
        fun w d => by have := hw w d; simp only [State.set]; grind

theorem available_at (wf : WellFormed inputs coins branch) {a i b} (e : branch = a ++ i :: b) {p} (hp : p ∈ i.products) :
    ∀ l ∈ p.operands, l.Available inputs a := by
  have := wf.allowed a i b e
  cases i with
  | layer ps => exact (this p hp).1
  | _ => cases hp

theorem available (wf : WellFormed inputs coins branch) {p} (hp : p ∈ products branch) :
    ∃ a, ∀ l ∈ p.operands, l.Available inputs a := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨a, b, e⟩ := List.append_of_mem hi
  exact ⟨a, available_at wf e hp⟩

/-- The masks can be recovered one after the other. -/
theorem mask_induction (wf : WellFormed inputs coins branch) (Q : Wire → Prop) (input : ∀ i j, Q (.input i j)) (coin : ∀ j, Q (.coin j))
    (unused : ∀ n, ¬ Publishes (products branch) n → Q (.mask n))
    (step : ∀ p ∈ products branch, (∀ w, p.Uses w → Q w) → Q (.result p.name) ∧ (p.masked = true → Q (.mask p.name))) :
    ∀ p ∈ products branch, ∀ w, p.Uses w → Q w := by
  have inner : ∀ p ∈ products branch, ∀ w, p.Uses w → (∀ n, Path (products branch) n w → Q (.mask n)) → Q w := by
    refine prefix_induction branch (fun a => ∀ p ∈ products a, ∀ w, p.Uses w → (∀ n, Path (products branch) n w → Q (.mask n)) → Q w)
      (fun _ h => nomatch h) fun a i b e ih p hp w u hm => ?_
    rcases (by simpa [products] using hp : p ∈ products a ∨ p ∈ i.products) with hp | hp
    · exact ih p hp w u hm
    obtain ⟨l, hl, u⟩ := u
    have d := uses_defined (available_at wf e hp l hl) u
    cases w with
    | input i j => exact input i j
    | coin j => exact coin j
    | mask n => exact hm n .start
    | result n =>
      obtain ⟨q, hq, rfl, m⟩ := d
      have hq' : q ∈ products branch := by rw [e, products, List.flatMap_append]; exact List.mem_append_left _ hq
      exact (step q hq' fun w u => ih q hq w u fun n x => hm n (x.through hq' m u)).1
  have outer : ∀ n, Publishes (products branch) n → Q (.mask n) := by
    refine prefix_induction (products branch) (fun a => ∀ n, Publishes a n → Q (.mask n)) (fun _ ⟨_, h, _⟩ => nomatch h)
      fun a p b e ih n ⟨q, hq, en, m⟩ => ?_
    rcases (by simpa using hq : q ∈ a ∨ q = p) with hq | rfl
    · exact ih n ⟨q, hq, en, m⟩
    have hq : q ∈ products branch := by simp [e]
    exact en ▸ (step q hq fun w u => inner q hq w u fun n x => ih n (wf.masks a q b e m n w x u)).2 m
  exact fun p hp w u => inner p hp w u fun n _ => Classical.byCases (outer n) (unused n)

end Faest.Rep3.Three.Priv
