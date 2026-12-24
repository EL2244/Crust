import Pingo.Robust.Statement.Tosses
import Pingo.Robust.Proof.Owner.Unshown

/-! # Tosses: guesses before the opening, agreement after it, and sketches -/
noncomputable section
namespace Pingo.Robust.Proof.Rings
open Finset Function Classical Common Common.Subgaussian Seeds Robust.Owner Proof.Owner
open scoped Polynomial ENNReal

theorem agreed : Owner.Agreed := by
  intro n d F _ π Γ g a hΓ h
  have e : whole g a = Γ := Polynomial.eq_of_degrees_lt_of_eval_index_eq _ π.inj.injOn
    ((degree_whole g a).trans_lt (by exact_mod_cast h)) (hΓ.trans_lt (by exact_mod_cast h))
    fun j hj => by rw [whole_at, (mem_filter.1 hj).2, add_sub_cancel]
  exact e ▸ ⟨(whole_zero g a).symm, (upper_whole g a).symm⟩

/-- Some hidden set misses two given honest places. -/
lemma exists_missing {n d : ℕ} {C : Finset (Fin n)} {i l : Fin n} (hi : i ∉ C) (hl : l ∉ C) (hC : #C ≤ d) (hn : d + 2 ≤ n) :
    ∃ U : Sets n d, Hidden C U ∧ i ∉ U.1 ∧ l ∉ U.1 := by
  obtain ⟨U, a, k, e⟩ := exists_subsuperset_card_eq (s := C) (t := univ \ {i, l}) (n := d)
    (fun x hx => by
      simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and]
      rintro (rfl | rfl)
      exacts [hi hx, hl hx]) hC (by have := card_le_two (a := i) (b := l); rw [card_univ_sdiff, Fintype.card_fin]; omega)
  exact ⟨⟨U, e⟩, a, fun m => by simpa using k m, fun m => by simpa using k m⟩

theorem sketches : Sketches := by
  intro n d F _ _ C i l known hi hl hC hn
  obtain ⟨U, a, b, c⟩ := exists_missing hi hl hC hn
  refine ext_mean fun g => ?_
  rw [mean_map, unif_eq_pi, mean_pi_last _ U, ← mean_const (Subgaussian.pi fun _ : Sets n d => unif F) (mean (unif F) g)]
  refine mean_congr _ fun t _ => ?_
  rw [← mean_unif_equiv (Equiv.addLeft (∑ U' ∈ univ \ {U}, without i (without l (mixSets C known t)) U')) g]
  refine mean_congr _ fun x _ => congrArg g ?_
  refine (congrArg value (funext fun U' => ?_)).trans (Seeds.Proof.value_update _ U x)
  by_cases e : U' = U
  · simp [e, without, mixSets, a, b, c]
  · simp [e, without, mixSets]

variable {W M F B α : Type} {n d : ℕ} [Field F] (S : Setting W M F n d) (π : Places n F)

/-- The answer of the protocol with guesses, as a function of the polynomials of all blinds and masks. -/
def guessOf (P : W ⊕ M → F[X]) : (x : Call W M F n ⊕ Finset W × F) → ((W → Option (Scene M F)) × Prop) × Prop →
    Two (Call.Ans d) (fun _ => Prop) x × ((W → Option (Scene M F)) × Prop) × Prop
  | .inl x, u => ((stepOf S π P x u.1).1, (stepOf S π P x u.1).2, u.2)
  | .inr (s, y), u => (y = ∑ w ∈ s, (P (.inl w)).eval 0, u.1,
      u.2 ∨ y = ∑ w ∈ s, (P (.inl w)).eval 0 ∧ ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt ∧ u.1.1 w = none)

variable [Fintype B] [Nonempty B] (fe : B → F) [Fintype W] [Fintype M]

/-- The game runs on independent polynomials. -/
lemma guessing_run {β : Type} (A : Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α) (out : α → Prop → β) :
    ((S.guessing π fe).start.bind fun u => (lawWith (S.guessing π fe).answer A u).map fun z => out z.1 z.2.2) =
      (Subgaussian.pi (first S π fe)).bind fun P =>
        (lawWith (fun x r => .pure (guessOf S π P x r)) A ((fun _ => none, False), False)).map fun z => out z.1 z.2.2 := by
  unfold first
  rw [pi_map, ← unif_eq_pi, PMF.bind_map]
  simp only [Setting.guessing, Setting.real, PMF.bind_map]
  congr 1
  funext t
  refine (congrArg (PMF.map _) (lawWith_abs (h := fun x r => .pure (guessOf S π (S.poly π fun u => fe ∘ t u) x r))
    (h' := (S.guessing π fe).answer) (fun r => (((fun u => fe ∘ t u), r.1), r.2)) (fun x s => ?_) A
    ((fun _ => none, False), False)).symm).trans (PMF.map_comp _ _ _)
  rcases x with x | ⟨s', y⟩
  · simp only [Setting.guessing, Setting.real, PMF.pure_map, step_eq]
    rfl
  · exact PMF.pure_map _ _

variable {S} {γ : ℝ≥0∞}
omit [Fintype W] [Fintype M] in
/-- Some hidden set misses the owner, so the value takes no number with a chance above `γ`. -/
lemma value_le (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) {u : W ⊕ M} (hu : S.owner u ∉ S.corrupt) (b : F) :
    mean (first S π fe u) (fun g => ind (g.eval 0 + b = 0)) ≤ γ := by
  obtain ⟨U, a, hp, -⟩ := exists_missing hu hu hC hn
  let G := fun t => Seeds.poly π (without (S.owner u) (mixSets S.corrupt (S.known u) t))
  rw [show first S π fe u = ((unif (Sets n d → B)).map (fe ∘ ·)).map G from (PMF.map_comp (fe ∘ ·) _ G).symm, strings_eq_pi,
    mean_map, mean_pi_last _ U]
  refine mean_le _ fun t _ => (mean_ind_mono _ fun z _ q => ?_).trans (root_le hγ one_ne_zero
    (∑ U' ∈ univ \ {U}, without (S.owner u) (mixSets S.corrupt (S.known u) t) U' + b))
  rw [Seeds.Proof.eval_poly_zero, show without (S.owner u) (mixSets S.corrupt (S.known u) (update t U z)) =
    update (without (S.owner u) (mixSets S.corrupt (S.known u) t)) U z from funext fun U' => by
      by_cases e : U' = U
      · simp [e, without, mixSets, a, hp]
      · simp [e, without, mixSets], Seeds.Proof.value_update] at q
  linear_combination q

/-- A guess of a sum that holds a value which its honest owner has not shown is right with chance at most `γ`. -/
lemma sum_le (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) {l : W ⊕ M → PMF F[X]}
    {r : W → Option (Scene M F)} (hl : ∀ w, r w = none → l (.inl w) = first S π fe (.inl w)) {s : Finset W} (y : F)
    (ex : ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt ∧ r w = none) :
    mean (Subgaussian.pi l) (fun P => ind (y = ∑ w ∈ s, (P (.inl w)).eval 0)) ≤ γ := by
  obtain ⟨w, hw, o, z⟩ := ex
  rw [mean_pi_last _ (.inl w), hl _ z]
  refine mean_le _ fun P _ => (mean_ind_mono _ fun g _ q => ?_).trans
    (value_le π fe hC hn hγ o (∑ w' ∈ s.erase w, (P (.inl w')).eval 0 - y))
  rw [← add_sum_erase _ _ hw, update_self, sum_congr rfl fun w' h => by rw [update_of_ne (by simpa using ne_of_mem_erase h)]] at q
  linear_combination -q

omit [Fintype W] [Fintype M] in
/-- The value of a corrupt owner is known. -/
lemma value_corrupt {u : W ⊕ M} (hu : S.owner u ∈ S.corrupt) {g : F[X]} (hg : g ∈ (first S π fe u).support) :
    g.eval 0 = value (without (S.owner u) (S.known u)) := by
  obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hg
  rw [Seeds.Proof.eval_poly_zero]
  exact congrArg value (Seeds.Proof.without_congr fun _ hU => if_neg (Seeds.Proof.not_hidden hu hU))

/-- The chance that an early guess has been right at the end of a run on the polynomials `P`. -/
def early (S : Setting W M F n d) (A : Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α)
    (u : ((W → Option (Scene M F)) × Prop) × Prop) (P : W ⊕ M → F[X]) : ℝ≥0∞ :=
  mean (lawWith (fun x u => .pure (guessOf S π P x u)) A u) fun z => ind z.2.2

omit [Fintype W] [Fintype M] in
lemma early_ask (x) (k : Two (Call.Ans d) (fun _ => Prop) x → Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α) (u) :
    early π S (.ask x k) u = fun P => early π S (k (guessOf S π P x u).1) (guessOf S π P x u).2 P :=
  funext fun P => by simp only [early, lawWith, PMF.pure_bind]

omit [Fintype W] [Fintype M] in
lemma early_le_one (A : Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α) (u P) : early π S A u P ≤ 1 :=
  mean_ind_le_one _ _

lemma unguessed_run (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ)
    (A : Prog (Call W M F n ⊕ Finset W × F) (Two (Call.Ans d) fun _ => Prop) α) :
    ∀ m k : ℕ, Law.Calls (Sum.elim Call.tests fun _ => false) A m → Law.Calls Sum.isRight A k → ∀ r b l,
      (∀ w, r w = none → l (.inl w) = first S π fe (.inl w)) → mean (Subgaussian.pi l) (early π S A ((r, b), False)) ≤ (m + k) * γ := by
  have one {x y : ℝ≥0∞} {a b a' b' : ℕ} (h : a' + b' + 1 = a + b) (hx : x ≤ (a' + b') * γ) (hy : y ≤ γ) : x + y ≤ (a + b) * γ :=
    (add_le_add hx hy).trans (le_of_eq (by rw [← add_one_mul]; exact congrArg (· * γ) (by exact_mod_cast h)))
  induction A with
  | ret a => exact fun m k _ _ r b l _ => mean_le _ fun P _ => by simp [early, lawWith]
  | draw p c ih =>
    intro m k hm hk r b l hl
    rw [show early π S (.draw p c) ((r, b), False) = fun P => mean p fun a => early π S (c a) ((r, b), False) P from
      funext fun P => by simp only [early, lawWith, mean_bind], mean_comm]
    exact mean_le _ fun a ha => ih a m k (hm a ha) (hk a ha) r b l hl
  | ask x c ih =>
    intro m k hm hk r b l hl
    rw [early_ask]
    have ih' a := ih a m k (Law.calls_mono (hm.2 a) (Nat.sub_le ..)) (Law.calls_mono (hk.2 a) (Nat.sub_le ..))
    rcases x with (v | ⟨w, s, χ⟩ | ⟨j, x, y⟩) | ⟨s, y⟩
    · exact quiet π fe hl (fun P => (P (.inr v)).eval 0) (fun a => early π S (c a) ((r, b), False)) (fun P P' a _ => by rw [a])
        fun a => ih' a r b
    · by_cases h : S.Shows (fun w => (r w).map (·.mask)) w s
      · simp only [guessOf, stepOf, if_pos h]
        refine quiet π fe (r' := update r w (some s)) (fun w' z => hl w' ?_) _
          (fun a => early π S (c a) ((update r w (some s), b), False)) (fun P P' a b => by rw [a, b w (by simp)]) fun a => ih' a _ b
        rwa [update_of_ne (by rintro rfl; simp at z)] at z
      · simp only [guessOf, stepOf, if_neg h]
        exact ih' none r b l hl
    · by_cases h : ∃ p, ∃ i ∈ x p, r i.sm = none
      · refine (mean_le_add_bad _ (fun P => early_le_one π _ _ P) fun P _ z => ?_).trans
          (one (Nat.add_right_comm .. ▸ congrArg (· + k) (Nat.sub_add_cancel hm.1)) (ih False _ k (hm.2 _) (hk.2 _) r b l hl)
            (guess_le π fe hC hn hγ hl (j := j) y h))
        simp only [guessOf, stepOf, eq_false z, false_and, or_false, le_refl]
      · refine (mean_congr _ fun P _ => ?_).le.trans (quiet π fe hl
          (fun P => S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r j)) (fun a => early π S (c a) ((r, b), False))
          (fun P P' a b => by rw [terms_congr π a b h]) fun a => ih' a r b)
        simp only [guessOf, stepOf, eq_false h, and_false, or_false]
    · by_cases h : ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt ∧ r w = none
      · refine (mean_le_add_bad _ (fun P => early_le_one π _ _ P) fun P _ z => ?_).trans
          (one (congrArg (m + ·) (Nat.sub_add_cancel hk.1)) (ih False m _ (hm.2 _) (hk.2 _) r b l hl) (sum_le π fe hC hn hγ hl y h))
        simp only [guessOf, eq_false z, false_and, or_false, le_refl]
      · refine (mean_congr _ fun P hP => ?_).le.trans (quiet π fe hl (fun P => y = ∑ w ∈ s,
            if r w = none then value (without (S.owner (.inl w)) (S.known (.inl w))) else (P (.inl w)).eval 0)
          (fun a => early π S (c a) ((r, b), False))
          (fun P P' _ e => congrArg _ (sum_congr rfl fun w _ => ite_congr rfl (fun _ => rfl) fun z => by rw [e w z])) fun a => ih' a r b)
        simp only [guessOf, eq_false h, and_false, or_false]
        rw [sum_congr rfl fun w hw => show (P (.inl w)).eval 0 = if r w = none then _ else _ by
          split_ifs with z
          · exact value_corrupt π fe (not_not.1 fun o => h ⟨w, hw, o, z⟩) (hl w z ▸ mem_pi hP _)
          · rfl]

theorem unguessed : Unguessed := by
  intro n d W M F B α _ _ _ _ _ π S fe γ A m k hC hn hγ hm hk
  rw [guessing_run S π fe A fun _ r => r, ← mean_ind_true, mean_bind]
  simp only [mean_map]
  exact unguessed_run π fe hC hn hγ A m k hm hk _ _ _ fun _ _ => rfl

end Pingo.Robust.Proof.Rings
