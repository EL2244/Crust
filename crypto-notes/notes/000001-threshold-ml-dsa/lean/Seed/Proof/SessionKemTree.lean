import Seed.Proof.SessionTree
import Seed.Proof.CapsulesTree
/-! # Three general steps: paths within the counts, guesses of a value that may be swapped, and games that freeze -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α K : Type} {R : Q → Type}

theorem val_within (rep : List Q → (x : Q) → R x) (E : α → List Q → Prop) (o : Q → Bool) (p : Prog Q R α) (n : ℕ)
    (hn : p.Calls o n) (xs : List Q) (m : ℕ) (hm : xs.countP o + n ≤ m) :
    val rep (fun a ys => if E a ys then 1 else 0) p xs =
      val rep (fun a ys => if E a ys ∧ ys.countP o ≤ m then 1 else 0) p xs := by
  induction p generalizing n xs with
  | ret a => simp only [val, show xs.countP o ≤ m by omega, and_true]
  | draw q k ih => simp only [val, fun b => ih b n (hn b) xs hm]
  | ask x k ih =>
    simp only [val]
    refine ih _ _ (hn.2 _) (x :: xs) ?_
    have := hn.1
    rw [List.countP_cons]
    cases h : o x <;> simp [h] at this ⊢ <;> omega

variable [Fintype Ω] [Nonempty Ω]
theorem prob_within (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) (o : Q → Bool) (n : ℕ)
    (hn : 𝒜.Calls o n) : prob rep 𝒜 E = prob rep 𝒜 fun a ω xs => E a ω xs ∧ xs.countP o ≤ n := by
  unfold prob
  congr 1
  exact Finset.sum_congr rfl fun ω _ => (val_within (rep ω) (fun a => E a ω) o 𝒜 n hn [] n (by simp)).trans
    (val_congr _ (fun a ys => by congr) _ _)

/-- The keys of all calls on a path. -/
def seen (keys : List Q → Q → Finset K) : List Q → Finset K
  | [] => ∅
  | x :: xs => keys xs x ∪ seen keys xs
theorem mem_seen {keys : List Q → Q → Finset K} {g : K} {xs : List Q} :
    g ∈ seen keys xs ↔ ∃ x ys, x :: ys <:+ xs ∧ g ∈ keys ys x := by
  induction xs with
  | nil => simp [seen]
  | cons x xs ih =>
    simp only [seen, mem_union, ih, List.suffix_cons_iff]
    constructor
    · rintro (h | ⟨y, ys, h1, h2⟩)
      · exact ⟨x, xs, .inl rfl, h⟩
      · exact ⟨y, ys, .inr h1, h2⟩
    · rintro ⟨y, ys, h1 | h1, h2⟩
      · cases h1; exact .inl h2
      · exact .inr ⟨y, ys, h1, h2⟩
theorem card_seen {keys : List Q → Q → Finset K} {heavy : Q → Bool} {c : ℕ}
    (hk : ∀ xs x, #(keys xs x) ≤ if heavy x then c else 1) (xs : List Q) :
    #(seen keys xs) ≤ xs.countP (fun _ => true) + c * xs.countP heavy := by
  induction xs with
  | nil => simp [seen]
  | cons x xs ih =>
    have := hk xs x
    refine (card_union_le _ _).trans ?_
    rw [List.countP_cons, List.countP_cons]
    cases h : heavy x <;> simp [h, mul_add] at this ih ⊢ <;> omega

/-- The value get ω may be swapped for any g while no call has read either, and no answer changes. Then a call reads
it by chance alone. -/
theorem guess_le [Fintype K] [Nonempty K] (rep : Rep Ω Q R) (get : Ω → K) (set : Ω → K → Ω)
    (keys : Ω → List Q → Q → Finset K) (live : Ω → List Q → Prop) (heavy : Q → Bool) (c : ℕ)
    (get_set : ∀ ω g, get (set ω g) = g) (back : ∀ ω g, set (set ω g) (get ω) = ω)
    (hk : ∀ ω xs x, #(keys ω xs x) ≤ if heavy x then c else 1)
    (hl : ∀ ω xs ys, ys <:+ xs → live ω xs → live ω ys)
    (hs : ∀ ω g xs, live ω xs → get ω ∉ seen (keys ω) xs → g ∉ seen (keys ω) xs →
      (∀ x ys, x :: ys <:+ xs → rep (set ω g) ys x = rep ω ys x) ∧ ∀ x, keys (set ω g) xs x = keys ω xs x)
    (𝒜 : Prog Q R α) (q r : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls heavy r) :
    (prob rep 𝒜 fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ live ω ys ∧ get ω ∈ keys ω ys x).toReal ≤
      2 * (q + c * r) / Fintype.card K := by
  have k0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  by_cases ht : Fintype.card K < 2 * (q + c * r)
  · refine (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one _ _ _)).trans ?_
    rw [ENNReal.toReal_one, le_div_iff₀ k0, one_mul]
    exact_mod_cast ht.le
  let hit (ω : Ω) (xs : List Q) (x : Q) : Prop := live ω xs ∧ get ω ∉ seen (keys ω) xs ∧ get ω ∈ keys ω xs x ∧
    2 * #(seen (keys ω) xs) ≤ Fintype.card K
  have step : ∀ xs x A m, Whole rep xs A → (∀ ω, #(keys ω xs x) ≤ m) →
      (#{ω ∈ A | hit ω xs x} : ℝ≥0∞) ≤ 2 * m * (Fintype.card K : ℝ≥0∞)⁻¹ * #A := fun xs x A m hA hm => by
    have h1 : #({ω ∈ A | hit ω xs x}.sigma fun ω => (seen (keys ω) xs)ᶜ) ≤ #(A.sigma fun ω => keys ω xs x) := by
      refine card_le_card_of_injOn (fun y => ⟨set y.1 y.2, get y.1⟩) (fun y hy => ?_) fun y _ y' _ he => ?_
      · obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hy)
        obtain ⟨h0, h1⟩ := mem_filter.1 h1
        obtain ⟨a, b⟩ := hs y.1 y.2 xs h1.1 h1.2.1 (mem_compl.1 h2)
        exact mem_coe.2 (mem_sigma.2 ⟨hA _ h0 _ a, by rw [b]; exact h1.2.2.1⟩)
      · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
        have e2 := eq_of_heq e2
        have e3 : y.1 = y'.1 := by rw [← back y.1 y.2, e1, e2, back]
        exact Sigma.ext e3 (heq_of_eq (by rw [← get_set y.1 y.2, e1, get_set]))
    rw [card_sigma, card_sigma] at h1
    have h2 : #{ω ∈ A | hit ω xs x} * Fintype.card K ≤ 2 * m * #A := by
      calc _ = ∑ _ω ∈ {ω ∈ A | hit ω xs x}, Fintype.card K := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ ω ∈ {ω ∈ A | hit ω xs x}, 2 * #(seen (keys ω) xs)ᶜ := sum_le_sum fun ω hω => by
          have := (mem_filter.1 hω).2.2.2.2
          rw [card_compl]; omega
        _ ≤ 2 * ∑ ω ∈ A, #(keys ω xs x) := by rw [← mul_sum]; omega
        _ ≤ 2 * m * #A := by
          rw [mul_assoc, mul_comm m]
          exact Nat.mul_le_mul_left _ ((sum_le_card_nsmul _ _ m fun ω _ => hm ω).trans_eq (smul_eq_mul ..))
    have k1 : (Fintype.card K : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl k1) (.inl (by simp))]
    exact_mod_cast h2
  have b1 := hits_pot rep (fun ω xs x => heavy x = true ∧ hit ω xs x) (fun _ _ => 0) heavy
    (2 * c * (Fintype.card K : ℝ≥0∞)⁻¹) 0 (fun _ => le_rfl) (fun xs x A hA => by
      cases h : heavy x
      · simp
      · simpa using step xs x A c hA fun ω => by simpa [h] using hk ω xs x) 𝒜 r hr
  have b2 := hits_pot rep (fun ω xs x => heavy x = false ∧ hit ω xs x) (fun _ _ => 0) (fun _ => true)
    (2 * (1 : ℕ) * (Fintype.card K : ℝ≥0∞)⁻¹) 0 (fun _ => le_rfl) (fun xs x A hA => by
      cases h : heavy x
      · simpa using step xs x A 1 hA fun ω => by simpa [h] using hk ω xs x
      · simp) 𝒜 q hq
  rw [prob_within rep 𝒜 _ _ q hq, prob_within rep 𝒜 _ _ r hr]
  refine (ENNReal.toReal_mono (by finiteness) ((prob_mono rep 𝒜 fun _ ω xs h => ?_).trans
    ((prob_or_le rep 𝒜 _ _).trans (add_le_add b1 b2)))).trans (le_of_eq ?_)
  · obtain ⟨⟨⟨x, ys, h1, h2, h3⟩, h4⟩, h5⟩ := h
    have first : ∀ zs, zs <:+ xs → (∃ x ys, x :: ys <:+ zs ∧ live ω ys ∧ get ω ∈ keys ω ys x) →
        ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x := fun zs => by
      induction zs with
      | nil => exact fun _ ⟨_, _, h, _⟩ => by simp at h
      | cons y zs ih =>
        rintro hz ⟨x, ys, h1, h2, h3⟩
        have hz' := (List.suffix_cons y zs).trans hz
        rcases List.suffix_cons_iff.1 h1 with e | h1
        · cases e
          by_cases hn : get ω ∈ seen (keys ω) zs
          · obtain ⟨x', ys', a, b⟩ := mem_seen.1 hn
            exact ih hz' ⟨x', ys', a, hl ω zs ys' ((List.suffix_cons _ _).trans a) h2, b⟩
          · refine ⟨y, zs, hz, h2, hn, h3, ?_⟩
            have c1 := card_seen (hk ω) zs
            have c2 := hz'.sublist.countP_le (p := fun _ => true)
            have c3 := Nat.mul_le_mul_left c ((hz'.sublist.countP_le (p := heavy)).trans h5)
            omega
        · exact ih hz' ⟨x, ys, h1, h2, h3⟩
    obtain ⟨x, ys, a, b⟩ := first xs List.suffix_rfl ⟨x, ys, h1, h2, h3⟩
    cases h : heavy x
    · exact .inr ⟨x, ys, a, h, b⟩
    · exact .inl ⟨x, ys, a, h, b⟩
  · rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [div_eq_mul_inv]
    ring

omit [Fintype Ω] [Nonempty Ω] in
theorem val_freeze (rep rep' : List Q → (x : Q) → R x) (live E : List Q → Prop)
    (hl : ∀ xs ys, ys <:+ xs → live xs → live ys) (h0 : live []) (h : ∀ xs x, live xs → rep xs x = rep' xs x)
    (p : Prog Q R α) : val rep (fun _ zs => if ∃ ys, ys <:+ zs ∧ live ys ∧ E ys then 1 else 0) p [] ≤
      val rep' (fun _ zs => if ∃ ys, ys <:+ zs ∧ live ys ∧ E ys then 1 else 0) p [] := by
  refine val_couple rep rep' _ _ live (fun _ _ h => h) (fun xs x hx => ?_) p [] h0
  by_cases h1 : live (x :: xs)
  · exact .inl ⟨h1, h xs x hx⟩
  by_cases h2 : ∃ ys, ys <:+ xs ∧ live ys ∧ E ys
  · obtain ⟨ys, a, b⟩ := h2
    exact .inr (.inl fun zs hz => ⟨ys, a.trans ((List.suffix_cons _ _).trans hz), b⟩)
  · refine .inr (.inr fun zs hz ⟨ys, a, b⟩ => ?_)
    rcases List.suffix_or_suffix_of_suffix a hz with c | c
    · rcases List.suffix_cons_iff.1 c with rfl | c
      · exact h1 b.1
      · exact h2 ⟨ys, c, b⟩
    · exact h1 (hl _ _ c b.1)
/-- On each path a one-to-one map keeps the answers on the live part, and takes the event E there to E'. -/
theorem live_le {rep ideal : Rep Ω Q R} (live live' E E' : Ω → List Q → Prop) (Φ : List Q → Ω → Ω)
    (hl : ∀ ω xs ys, ys <:+ xs → live ω xs → live ω ys) (h0 : ∀ ω, live ω [])
    (hl' : ∀ ω xs ys, ys <:+ xs → live' ω xs → live' ω ys) (h0' : ∀ ω, live' ω [])
    (hΦ : ∀ xs, Function.Injective (Φ xs)) (hv : ∀ xs ω ys, ys <:+ xs → (live' (Φ xs ω) ys ↔ live ω ys))
    (h : ∀ xs ω x ys, x :: ys <:+ xs → live ω ys → rep (Φ xs ω) ys x = ideal ω ys x)
    (hE : ∀ xs ω ys, ys <:+ xs → live ω ys → E ω ys → E' (Φ xs ω) ys) (𝒜 : Prog Q R α) :
    prob ideal 𝒜 (fun _ ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E ω ys) ≤
      prob rep 𝒜 fun _ ω xs => ∃ ys, ys <:+ xs ∧ live' ω ys ∧ E' ω ys := by
  let d := ideal (Classical.choice ‹_›)
  let fi : Rep Ω Q R := fun ω xs x => if live ω xs then ideal ω xs x else d xs x
  let fr : Rep Ω Q R := fun ω xs x => if live' ω xs then rep ω xs x else d xs x
  have a := prob_le_of_equiv (Equiv.refl Ω) ideal fi 𝒜 (fun ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E ω ys)
    (fun ω xs => ∃ ys, ys <:+ xs ∧ live ω ys ∧ E ω ys) fun ω =>
    val_freeze (ideal ω) (fi ω) (live ω) (E ω) (hl ω) (h0 ω) (fun xs x hx => (if_pos hx).symm) 𝒜
  have b := prob_le_of_equiv (Equiv.refl Ω) fr rep 𝒜 (fun ω xs => ∃ ys, ys <:+ xs ∧ live' ω ys ∧ E' ω ys)
    (fun ω xs => ∃ ys, ys <:+ xs ∧ live' ω ys ∧ E' ω ys) fun ω =>
    val_freeze (fr ω) (rep ω) (live' ω) (E' ω) (hl' ω) (h0' ω) (fun xs x hx => if_pos hx) 𝒜
  refine a.trans (le_trans ?_ b)
  refine le_trans (prob_mono _ _ fun _ _ _ h => ⟨h, trivial⟩) (good_le (good := fun _ _ => True) Φ
    (fun xs => (hΦ xs).injOn) (fun xs ω _ x ys hx => ?_) (fun _ xs ω _ ⟨ys, a, b, c⟩ =>
      ⟨ys, a, (hv xs ω ys a).2 b, hE xs ω ys a b c⟩) 𝒜)
  exact ite_congr (propext (hv xs ω ys ((List.suffix_cons _ _).trans hx))) (fun e => h xs ω x ys hx e) fun _ => rfl
end Seed.Tree
