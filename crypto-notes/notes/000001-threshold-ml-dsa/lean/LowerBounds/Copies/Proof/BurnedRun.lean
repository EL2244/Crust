import LowerBounds.Copies.Proof.Burned
/-! # The whole run: the mean loss, designs that list all free parties, and timely links -/
noncomputable section
namespace LowerBounds.Copies.Burned
open Classical Finset Function
variable {N ℓ f : ℕ} {h : ℕ → ℕ} {D : Design N} {S : Scheduler N}

theorem past_fst (xs : List (Fin N)) : (past D S xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [past, ih]

theorem past_length (xs : List (Fin N)) : (past D S xs).length = xs.length := by
  simpa using congrArg List.length (past_fst (D := D) (S := S) xs)

theorem Robust.after (hD : Robust D ℓ f h) {xs : List (Fin N)} (hx : xs.length < f) :
    Progress (D (past D S xs)) xs.toFinset (h xs.length) := by
  have p := hD.progress (past D S xs) (by rwa [past_length])
  rwa [past_length, past_fst] at p

theorem Robust.open (hD : Robust D ℓ f h) {A : Finset (Fin N)} (hA : #A < ℓ) {xs : List (Fin N)} (hx : xs.length < f) :
    let E := D (past D S xs)
    let s := schedule (holdOne A (h xs.length)) E
    (∀ H ∈ s, #H ≤ h xs.length ∧ Disjoint H A) ∧ (∀ r ∈ rounds E s, r.2 ≠ ∅) ∧ h xs.length < (rounds E s).length :=
  openRounds N _ _ A (hD.after hx).empty fun s L hL => hA.trans_le (hD.lists _ s L hL)

theorem quiet_of {k : ℕ} (H : ∀ x xs, xs.length < k → ∀ r ∈ stage D S x xs, r.2 ≠ ∅) :
    ∀ xs : List (Fin N), xs.length ≤ k → Quiet D S xs
  | [], _ => trivial
  | x :: xs, hx => ⟨quiet_of H xs (Nat.le_of_succ_le hx), H x xs hx⟩

theorem quiet_of_nodup {k : ℕ} (H : ∀ x xs, xs.Nodup → xs.length < k → ∀ r ∈ stage D S x xs, r.2 ≠ ∅) :
    ∀ xs : List (Fin N), xs.Nodup → xs.length ≤ k → Quiet D S xs
  | [], _, _ => trivial
  | x :: xs, nd, hx =>
    ⟨quiet_of_nodup H xs (List.nodup_cons.1 nd).2 (Nat.le_of_succ_le hx), H x xs (List.nodup_cons.1 nd).2 hx⟩

theorem card_rest {xs : List (Fin N)} (hx : xs.Nodup) : #{x | x ∉ xs} = N - xs.length := by
  have : ({x | x ∉ xs} : Finset (Fin N)) = xs.toFinsetᶜ := by ext; simp
  rw [this, card_compl, List.toFinset_card_of_nodup hx, Fintype.card_fin]

/-- Double counting: lists that do not depend on the new cheater. -/
theorem sum_spoiled {xs : List (Fin N)} (hx : xs.Nodup) (hN : ℓ + xs.length ≤ N)
    (R : List (Finset (Fin N) × Finset (Fin N))) (hR : ∀ r ∈ R, ℓ ≤ #r.1) :
    R.length * ℓ ≤ ∑ x with x ∉ xs, R.countP fun r => ∃ y ∈ x :: xs, y ∈ r.1 := by
  induction R with
  | nil => simp
  | cons r R ih =>
    have one : ℓ ≤ ∑ x with x ∉ xs, if ∃ y ∈ x :: xs, y ∈ r.1 then 1 else 0 := by
      rw [← card_filter]
      by_cases old : ∃ y ∈ xs, y ∈ r.1
      · obtain ⟨y, hy, hr⟩ := old
        rw [filter_true_of_mem fun x _ => ⟨y, List.mem_cons_of_mem _ hy, hr⟩, card_rest hx]
        omega
      · refine (hR r List.mem_cons_self).trans (card_le_card fun x hr => ?_)
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun hx => old ⟨x, hx, hr⟩⟩, x, List.mem_cons_self, hr⟩
    have := ih fun q hq => hR q (List.mem_cons_of_mem _ hq)
    simp only [List.countP_cons, decide_eq_true_eq, sum_add_distrib, List.length_cons, add_mul, one_mul]
    omega

/-- An order of `k + 1` cheaters is an order of `k` and one more party. -/
theorem sum_orders (k : ℕ) (g : List (Fin N) → ℝ) :
    ∑ c : Fin (k + 1) → Fin N with Injective c, g (List.ofFn c) =
      ∑ c : Fin k → Fin N with Injective c, ∑ x with x ∉ List.ofFn c, g (x :: List.ofFn c) := by
  rw [sum_filter, ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type, sum_comm, sum_filter]
  refine sum_congr rfl fun c _ => ?_
  have e : ∀ x, List.ofFn (Fin.cons x c : Fin (k + 1) → Fin N) = x :: List.ofFn c := fun x => by simp [List.ofFn_succ]
  by_cases hc : Injective c
  · simp only [hc, if_true, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have : Injective (Fin.cons x c : Fin (k + 1) → Fin N) ↔ x ∉ List.ofFn c := by
      simp [Fin.cons_injective_iff, hc, List.mem_ofFn]
    exact if_congr this (congrArg g (e x)) rfl
  · rw [if_neg hc]
    exact sum_eq_zero fun x _ => if_neg fun hi => hc (Fin.cons_injective_iff.1 hi).2

theorem card_orders (k : ℕ) : (#{c : Fin (k + 1) → Fin N | Injective c} : ℝ) =
    (N - k : ℕ) * #{c : Fin k → Fin N | Injective c} := by
  have := sum_orders (N := N) k fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [this, sum_congr rfl fun c hc => by
    rw [card_rest (List.nodup_ofFn.2 (mem_filter.1 hc).2), List.length_ofFn]]
  simp [mul_comm]

theorem orders_pos {k : ℕ} (hk : k ≤ N) : (0 : ℝ) < #{c : Fin k → Fin N | Injective c} :=
  Nat.cast_pos.2 (card_pos.2 ⟨Fin.castLE hk, mem_filter.2 ⟨mem_univ _, Fin.castLE_injective hk⟩⟩)

/-- From a bound for each stage, summed over the new cheater, to the mean of the whole loss. The sign `t` serves both directions. -/
theorem mean_lost_sign (hN : f ≤ N) (t : ℝ) (b : ℕ → ℝ) (hb : ∀ xs : List (Fin N), xs.Nodup → xs.length < f →
    b xs.length ≤ t * (∑ x with x ∉ xs, (stage D S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1 : ℕ)) :
    ∑ j ∈ range f, b j / (N - j : ℝ) ≤ t * mean f (lost D S) := by
  have main : ∀ k ≤ f, (∑ j ∈ range k, b j / (N - j : ℝ)) * #{c : Fin k → Fin N | Injective c} ≤
      t * ∑ c : Fin k → Fin N with Injective c, (lost D S (List.ofFn c) : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [lost]
    | succ k ih =>
      have ih := ih (by omega)
      have pos : (0 : ℝ) < N - k := sub_pos.2 (Nat.cast_lt.2 (by omega))
      have step : ∀ c ∈ ({c | Injective c} : Finset (Fin k → Fin N)), (N - k) * (t * (lost D S (List.ofFn c) : ℝ)) + b k ≤
          t * ∑ x with x ∉ List.ofFn c, (lost D S (x :: List.ofFn c) : ℝ) := fun c hc => by
        have nd := List.nodup_ofFn.2 (mem_filter.1 hc).2
        have len : (List.ofFn c).length = k := List.length_ofFn
        have cnt := hb _ nd (by omega)
        simp only [lost, Nat.cast_add, sum_add_distrib, sum_const, nsmul_eq_mul, card_rest nd]
        rw [len] at cnt ⊢
        rw [Nat.cast_sub (by omega), ← Nat.cast_sum]
        linarith
      have total := sum_le_sum step
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at total
      rw [sum_orders k fun xs => (lost D S xs : ℝ), card_orders, sum_range_succ, Nat.cast_sub (by omega)]
      refine le_trans (le_of_eq ?_) (le_trans (add_le_add (mul_le_mul_of_nonneg_left ih pos.le) le_rfl) total)
      have : ∀ B M a : ℝ, (B + a / (N - k)) * ((N - k) * M) = (N - k) * (B * M) + M * a := by intros; field_simp
      exact this _ _ _
  rw [mean, ← mul_div_assoc]
  exact (le_div_iff₀ (orders_pos hN)).2 (main f le_rfl)

theorem mean_lost (hN : f ≤ N) (b : ℕ → ℝ) (hb : ∀ xs : List (Fin N), xs.Nodup → xs.length < f →
    b xs.length ≤ (∑ x with x ∉ xs, (stage D S x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1 : ℕ)) :
    ∑ j ∈ range f, b j / (N - j : ℝ) ≤ mean f (lost D S) := by
  simpa only [one_mul] using mean_lost_sign hN 1 b fun xs nd len => by simpa only [one_mul] using hb xs nd len

theorem average : Average := fun N ℓ f h D hℓ hN hD => by
  have opens := fun {xs} => hD.open (S := blind h) (A := ∅) (xs := xs) (by simpa using hℓ)
  refine ⟨quiet_of fun x xs hx => (opens hx).2.1, mean_lost (by omega) (fun j => (h j + 1) * ℓ) fun xs nd len => ?_⟩
  have cnt := sum_spoiled nd (ℓ := ℓ) (by omega) _ fun r
      (hr : r ∈ rounds (D (past D (blind h) xs)) (schedule (holdOne ∅ (h xs.length)) (D (past D (blind h) xs)))) => by
    obtain ⟨t, -, ht⟩ := mem_rounds hr
    exact hD.lists _ t _ ht
  exact_mod_cast (Nat.mul_le_mul_right ℓ (Nat.succ_le_of_lt (opens len).2.2)).trans cnt

theorem coins {Ω : Type} [Fintype Ω] {w g : Ω → ℝ} {b : ℝ} (hw : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1) (hg : ∀ ω, b ≤ g ω) :
    b ≤ ∑ ω, w ω * g ω :=
  le_trans (le_of_eq (by rw [← sum_mul, one, one_mul])) (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg ω) (hw ω))

theorem sum_slots (f : ℕ) : ∀ k ≤ f, 2 * ∑ j ∈ range k, (f - j + 1) + k * k = k * (2 * f + 3)
  | 0, _ => by simp
  | k + 1, hk => by
    have := sum_slots f k (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, f = k + d := ⟨f - k, by omega⟩
    rw [sum_range_succ, Nat.add_sub_cancel_left]
    nlinarith

theorem slots (f : ℕ) : 2 * ∑ j ∈ range f, (f - j + 1) = f * (f + 3) := by
  have := sum_slots f f le_rfl
  nlinarith

theorem slots_real (f : ℕ) : (f * (f + 3) / 2 : ℝ) = ∑ j ∈ range f, ((f - j : ℕ) + 1 : ℝ) := by
  have : (2 * ∑ j ∈ range f, ((f - j : ℕ) + 1 : ℝ)) = f * (f + 3) := by exact_mod_cast slots f
  linarith

theorem noClock : NoClock := fun f Ω _ w D hw one hD => by
  refine coins hw one fun ω => le_trans ?_ (average _ _ f _ (D ω) (by omega) (by omega) (hD ω)).2
  rw [slots_real, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj : (j : ℝ) < f := Nat.cast_lt.2 (mem_range.1 hj)
  have f0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  rw [mul_comm, mul_div_assoc]
  gcongr
  · linarith
  · linarith

theorem timely : Timely := by
  refine ⟨fun N ℓ f D hℓ hN hD => ?_, fun N C listed T named H => ?_⟩
  · have main : ∀ k ≤ f, ∃ xs : List (Fin N), xs.Nodup ∧ xs.length = k ∧ k ≤ lost D (blind fun _ => 0) xs := by
      intro k hk
      induction k with
      | zero => exact ⟨[], List.nodup_nil, rfl, le_rfl⟩
      | succ k ih =>
        obtain ⟨xs, nd, len, le⟩ := ih (by omega)
        have many := (hD.open (S := blind fun _ => 0) (A := ∅) (xs := xs) (by simpa using hℓ) (by omega)).2.2
        obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos many
        obtain ⟨t, -, ht⟩ := mem_rounds hr
        obtain ⟨y, hy⟩ := card_pos.1 (hℓ.trans_le (hD.lists _ t _ ht))
        obtain ⟨x, hx, z, hz, hzr⟩ : ∃ x ∉ xs, ∃ z ∈ x :: xs, z ∈ r.1 := by
          by_cases old : y ∈ xs
          · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #{x | x ∉ xs} by rw [card_rest nd]; omega)
            exact ⟨x, (mem_filter.1 hx).2, y, List.mem_cons_of_mem _ old, hy⟩
          · exact ⟨y, old, y, List.mem_cons_self, hy⟩
        refine ⟨x :: xs, List.nodup_cons.2 ⟨hx, nd⟩, by simp [len], ?_⟩
        have : 0 < (stage D (blind fun _ => 0) x xs).countP fun r => ∃ y ∈ x :: xs, y ∈ r.1 :=
          List.countP_pos_iff.2 ⟨r, hr, decide_eq_true ⟨z, hz, hzr⟩⟩
        simp only [lost]
        omega
    obtain ⟨xs, nd, len, le⟩ := main f le_rfl
    exact ⟨xs, nd, len, quiet_of (k := f) (fun x xs hx =>
      (hD.open (S := blind fun _ => 0) (A := ∅) (by simpa using hℓ) hx).2.1) xs len.le, le⟩
  · refine card_le_card_of_injOn named (fun t ht => (mem_inter.1 (H t ht).1).1) fun t ht u hu e => ?_
    rcases lt_trichotomy t u with l | l | l
    · exact absurd (e ▸ (mem_inter.1 (H u hu).1).2) ((H t ht).2 u l)
    · exact l
    · exact absurd (e ▸ (mem_inter.1 (H t ht).1).2) ((H u hu).2 t l)
end LowerBounds.Copies.Burned
