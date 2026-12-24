import Seed.Proof.SessionKemTree
/-! # General steps: hosts that read the draws, guesses at an address, and games that freeze at a call -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α β K A St : Type} {R : Q → Type} [Fintype Ω] [Nonempty Ω]

theorem chance_any (h : Ω → (x : Q) → St → R x × St) (init : St) (𝒜 : Prog Q R α) (E : α → Ω → St → Prop) :
    chance h init 𝒜 E = (prob (fun ω xs x => (h ω x (xs.foldr (fun x s => (h ω x s).2) init)).1) 𝒜
      fun a ω xs => E a ω (xs.foldr (fun x s => (h ω x s).2) init)).toReal := by
  unfold chance prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_before (fun x s => (h ω x s).2) init (fun s x => (h ω x s).1) (fun a s => E a ω s) 𝒜 []
omit [Fintype Ω] [Nonempty Ω] in
theorem val_map (rep : List Q → (x : Q) → R x) (g : β → List Q → ℝ≥0∞) (t : α → β) (p : Prog Q R α) (xs : List Q) :
    val rep g (t <$> p) xs = val rep (fun a => g (t a)) p xs := by
  change val rep g (p.bind fun a => .ret (t a)) xs = _
  induction p generalizing xs with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, val, ih]
  | ask x k ih => simp only [Prog.bind, val, ih]

/-- A call names an address and a value. The value at an address may be swapped for any other that no call has named
there, and no answer changes. Then a call names it by chance alone. -/
theorem guess_at [Fintype K] [Nonempty K] (rep : Rep Ω Q R) (get : A → Ω → K) (set : A → Ω → K → Ω)
    (ask : Q → Option (A × K)) (live : A → Ω → List Q → Prop)
    (get_set : ∀ a ω g, get a (set a ω g) = g) (back : ∀ a ω g, set a (set a ω g) (get a ω) = ω)
    (hl : ∀ a ω xs ys, ys <:+ xs → live a ω xs → live a ω ys)
    (hs : ∀ a ω g xs, live a ω xs → (∀ x ∈ xs, ask x ≠ some (a, get a ω) ∧ ask x ≠ some (a, g)) →
      ∀ x ys, x :: ys <:+ xs → rep (set a ω g) ys x = rep ω ys x)
    (𝒜 : Prog Q R α) (q : ℕ) (hq : 𝒜.Calls (fun _ => true) q) :
    (prob rep 𝒜 fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ ∃ a, ask x = some (a, get a ω) ∧ live a ω ys).toReal ≤
      2 * q / Fintype.card K := by
  have k0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  by_cases ht : Fintype.card K < 2 * q
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one _ _ _)).trans ?_
    rw [ENNReal.toReal_one, le_div_iff₀ k0, one_mul]
    exact_mod_cast ht.le
  let named (xs : List Q) : Finset K := (xs.filterMap fun x => (ask x).map (·.2)).toFinset
  have cn : ∀ xs, #(named xs) ≤ xs.length := fun xs => (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  let hit (ω : Ω) (xs : List Q) (x : Q) : Prop := ∃ a, ask x = some (a, get a ω) ∧ live a ω xs ∧
    (∀ y ∈ xs, ask y ≠ some (a, get a ω)) ∧ xs.length ≤ q
  have b := hits_pot rep hit (fun _ _ => 0) (fun _ => true) (2 * (Fintype.card K : ℝ≥0∞)⁻¹) 0 (fun _ => le_rfl)
    (fun xs x B hB => by
      simp only [sum_const_zero, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
      by_cases hx : xs.length ≤ q
      swap
      · rw [filter_eq_empty_iff.2 fun ω _ ⟨_, _, _, _, h⟩ => hx h]; simp
      rcases e : ask x with _ | ⟨a, s⟩
      · rw [filter_eq_empty_iff.2 fun ω _ ⟨_, h, _⟩ => by rw [e] at h; cases h]; simp
      have key : ∀ ω, hit ω xs x → get a ω = s ∧ live a ω xs ∧ ∀ y ∈ xs, ask y ≠ some (a, get a ω) :=
        fun ω ⟨a', h1, h2, h3, _⟩ => by rw [e] at h1; cases h1; exact ⟨rfl, h2, h3⟩
      have h1 : #({ω ∈ B | hit ω xs x} ×ˢ (named xs)ᶜ) ≤ #B := by
        refine card_le_card_of_injOn (fun y => set a y.1 y.2) (fun y hy => ?_) fun y hy y' hy' he => ?_
        · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hy)
          obtain ⟨h0, h1⟩ := mem_filter.1 h1
          exact hB _ h0 _ (hs a y.1 y.2 xs (key _ h1).2.1 fun t ht => ⟨(key _ h1).2.2 t ht, fun c =>
            mem_compl.1 h2 (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨t, ht, by rw [c]; rfl⟩))⟩)
        · have g1 := (key _ (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).1).2).1
          have g2 := (key _ (mem_filter.1 (mem_product.1 (mem_coe.1 hy')).1).2).1
          have he : set a y.1 y.2 = set a y'.1 y'.2 := he
          exact Prod.ext (by rw [← back a y.1 y.2, he, g1, ← g2, back]) (by rw [← get_set a y.1 y.2, he, get_set])
      rw [card_product, card_compl] at h1
      have h2 : #{ω ∈ B | hit ω xs x} * Fintype.card K ≤ 2 * #B := by
        have := cn xs
        calc _ ≤ #{ω ∈ B | hit ω xs x} * (2 * (Fintype.card K - #(named xs))) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ _ := by rw [mul_left_comm]; omega
      have k1 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl k1) (.inl (by simp))]
      exact_mod_cast h2) 𝒜 q hq
  rw [prob_within rep 𝒜 _ _ q hq]
  refine (ENNReal.toReal_mono (by finiteness) ((prob_mono rep 𝒜 fun _ ω xs h => ?_).trans b)).trans (le_of_eq ?_)
  · obtain ⟨⟨x, ys, h1, a, h2, h3⟩, h4⟩ := h
    rw [List.countP_true] at h4
    have first : ∀ zs, zs <:+ xs → live a ω zs → ∀ x, x :: zs <:+ xs → ask x = some (a, get a ω) →
        ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x := fun zs => by
      induction hn : zs.length using Nat.strong_induction_on generalizing zs with
      | _ n ih =>
        intro hz hv x hx e
        by_cases c : ∀ y ∈ zs, ask y ≠ some (a, get a ω)
        · exact ⟨x, zs, hx, a, e, hv, c, hz.length_le.trans h4⟩
        · simp only [not_forall, not_not] at c
          obtain ⟨y, hy, e'⟩ := c
          obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
          have : y :: t <:+ s ++ y :: t := List.suffix_append _ _
          exact ih t.length (by simp at hn; omega) t rfl (((List.suffix_cons _ _).trans this).trans hz)
            (hl _ _ _ _ ((List.suffix_cons _ _).trans this) hv) y (this.trans hz) e'
    exact first ys ((List.suffix_cons _ _).trans h1) h3 x h1 h2
  · simp [div_eq_mul_inv]
    ring

omit [Fintype Ω] [Nonempty Ω] in
theorem val_frozen (rep rep' : List Q → (x : Q) → R x) (live E E' : List Q → Prop)
    (hl : ∀ xs ys, ys <:+ xs → live xs → live ys) (h0 : live []) (h : ∀ xs x, live (x :: xs) → rep xs x = rep' xs x)
    (hE : ∀ ys, live ys → E ys → E' ys) (p : Prog Q R α) :
    val rep (fun _ zs => if ∃ ys, ys <:+ zs ∧ live ys ∧ E ys then 1 else 0) p [] ≤
      val rep' (fun _ zs => if ∃ ys, ys <:+ zs ∧ live ys ∧ E' ys then 1 else 0) p [] := by
  refine val_couple rep rep' _ _ live (fun _ _ ⟨ys, a, b, c⟩ => ⟨ys, a, b, hE ys b c⟩) (fun xs x hx => ?_) p [] h0
  by_cases h1 : live (x :: xs)
  · exact .inl ⟨h1, h xs x h1⟩
  by_cases h2 : ∃ ys, ys <:+ xs ∧ live ys ∧ E ys
  · obtain ⟨ys, a, b, c⟩ := h2
    exact .inr (.inl fun zs hz => ⟨ys, a.trans ((List.suffix_cons _ _).trans hz), b, hE ys b c⟩)
  · refine .inr (.inr fun zs hz ⟨ys, a, b⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix a hz with c | c
    · rcases List.suffix_cons_iff.1 c with rfl | c
      · exact h1 b.1
      · exact h2 ⟨ys, c, b⟩
    · exact h1 (hl _ _ c b.1)
theorem prob_frozen (rep rep' : Rep Ω Q R) (live E E' : Ω → List Q → Prop)
    (hl : ∀ ω xs ys, ys <:+ xs → live ω xs → live ω ys) (h0 : ∀ ω, live ω [])
    (h : ∀ ω xs x, live ω (x :: xs) → rep ω xs x = rep' ω xs x) (hE : ∀ ω ys, live ω ys → E ω ys → E' ω ys)
    (𝒜 : Prog Q R α) : prob rep 𝒜 (fun _ ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E ω ys) ≤
      prob rep' 𝒜 fun _ ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E' ω ys :=
  prob_le_of_equiv (Equiv.refl Ω) rep rep' 𝒜 _ _ fun ω =>
    val_frozen (rep ω) (rep' ω) (live ω) (E ω) (E' ω) (hl ω) (h0 ω) (h ω) (hE ω) 𝒜
/-- On each path a one-to-one map keeps the answers on the live part, and takes the event E there to E'. -/
theorem frozen_le {rep ideal : Rep Ω Q R} (live live' E E' : Ω → List Q → Prop) (Φ : List Q → Ω → Ω)
    (hl : ∀ ω xs ys, ys <:+ xs → live ω xs → live ω ys) (h0 : ∀ ω, live ω [])
    (hl' : ∀ ω xs ys, ys <:+ xs → live' ω xs → live' ω ys) (h0' : ∀ ω, live' ω [])
    (hΦ : ∀ xs, Function.Injective (Φ xs)) (hv : ∀ xs ω ys, ys <:+ xs → (live' (Φ xs ω) ys ↔ live ω ys))
    (h : ∀ xs ω x ys, x :: ys <:+ xs → live ω (x :: ys) → rep (Φ xs ω) ys x = ideal ω ys x)
    (hE : ∀ xs ω ys, ys <:+ xs → live ω ys → E ω ys → E' (Φ xs ω) ys) (𝒜 : Prog Q R α) :
    prob ideal 𝒜 (fun _ ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E ω ys) ≤
      prob rep 𝒜 fun _ ω xs => ∃ ys, ys <:+ xs ∧ live' ω ys ∧ E' ω ys := by
  let d := ideal (Classical.choice ‹_›)
  let fi : Rep Ω Q R := fun ω xs x => if live ω (x :: xs) then ideal ω xs x else d xs x
  let fr : Rep Ω Q R := fun ω xs x => if live' ω (x :: xs) then rep ω xs x else d xs x
  refine (prob_frozen ideal fi live E E hl h0 (fun _ _ _ hx => (if_pos hx).symm) (fun _ _ _ => id) 𝒜).trans
    (le_trans ?_ (prob_frozen fr rep live' E' E' hl' h0' (fun _ _ _ hx => if_pos hx) (fun _ _ _ => id) 𝒜))
  refine le_trans (prob_mono _ _ fun _ _ _ h => ⟨h, trivial⟩) (good_le (good := fun _ _ => True) Φ
    (fun xs => (hΦ xs).injOn) (fun xs ω _ x ys hx => ?_) (fun _ xs ω _ ⟨ys, a, b, c⟩ =>
      ⟨ys, a, (hv xs ω ys a).2 b, hE xs ω ys a b c⟩) 𝒜)
  exact ite_congr (propext (hv xs ω _ hx)) (fun e => h xs ω x ys hx e) fun _ => rfl
theorem toReal_or' (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E E' : α → Ω → List Q → Prop) :
    (prob rep 𝒜 fun a ω xs => E a ω xs ∨ E' a ω xs).toReal ≤ (prob rep 𝒜 E).toReal + (prob rep 𝒜 E').toReal := by
  rw [← ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, prob_ne_top _ _ _⟩) (prob_or_le _ _ _ _)
theorem toReal_mono' (rep : Rep Ω Q R) (𝒜 : Prog Q R α) {E E' : α → Ω → List Q → Prop}
    (h : ∀ a ω xs, E a ω xs → E' a ω xs) : (prob rep 𝒜 E).toReal ≤ (prob rep 𝒜 E').toReal :=
  ENNReal.toReal_mono (prob_ne_top _ _ _) (prob_mono rep 𝒜 h)
end Seed.Tree
