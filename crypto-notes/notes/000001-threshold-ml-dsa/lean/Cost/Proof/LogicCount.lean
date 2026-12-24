import Cost.Proof.Shape
/-! # Quantifiers and counts up to a number that the run computes

The bound is held by upto N, so the loop takes at most N rounds. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val Finset
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n N : ℕ}

/-! ## Numbers with a bound on their value -/
theorem upto_sized {x : ℕ} (h : upto N x w) : sized (wd N) x w :=
  sized_num.2 ⟨h.1, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size h.2)⟩
/-- A fact bounds the value. -/
theorem Ev.upto {x : ℕ} (h : Ev E v x (sized b) c m) (e : x ≤ N) : Ev E v x (upto N) c m := h.as fun _ u => ⟨u.1, e⟩
instance (priority := 800) : Ev E v (lit n) (upto n) (.num n) (wd n) := Ev.upto inferInstance le_rfl
instance (priority := 800) {i : Fin n} [h : Ev E v i (sized b) c m] : Ev E v i.val (upto n) c m :=
  Ev.upto (h.as fun _ => id) i.isLt.le
instance (priority := 800) {x y : ℕ} [h : Ev E v (min x y) (sized b) c m] [h' : Ev E v y (upto N) c' m'] :
    Ev E v (min x y) (upto N) c m := h.upto ((min_le_right x y).trans (let ⟨_, _, _, u, _⟩ := h'.out; u.2))

/-! ## Loops -/
/-- The body of a round, which reads v and the number of the round. -/
theorem Ev.inRound {e : α} {r : Rep α} {u s : Val} (h : Ev E u e r c m) : Ev E (pair u s) e r (.comp c .fst) (1 + m + 1) :=
  Ev.comp (e := ()) (r := fun _ t => t = u) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t => t ▸ h
variable {f : ℕ → Prop}
instance evAllBelow [hn : Up E v n N c' m'] [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∀ i, i < n → f i) (sized 2) (upToBy c' (.num 1) (.ite .snd (.comp c .fst) (.num 0)))
      (N * (1 + max (1 + m + 1) 1 + 1 + 2 * N.size + 17) + 2 + m' + 9) :=
  Ev.upToBy (x := True) (fun i s => sized 2 (∀ j < i, f j) s) hn.ev (ev_true trivial) (fun _ u => by simpa using u)
    (fun i e s u => Ev.as (r := sized 2) (e := ∀ j < i + 1, f j)
      (Ev.branch (⟨_, _, rfl, u, le_rfl⟩ : Ev E (pair (pair v (num i)) s) (∀ j < i, f j) (sized 2) .snd 1) (fun _ => test_zero)
        (fun hp => ((h ⟨i, num i, rfl, e.le.trans hn.ev.most⟩).test
          (by rw [Nat.forall_lt_succ_right]; exact ⟨fun g => ⟨hp, g⟩, fun g => g.2⟩)).inRound)
        fun hp => ev_false fun g => hp fun j hj => g j (by omega)) fun _ => id)
    fun _ u => u
instance [h : Ev E v ((∀ i, i < n → f i) ∧ f n) (sized a) c m] : Ev E v (∀ i, i ≤ n → f i) (sized 2) c m :=
  h.test (by rw [← Nat.forall_lt_succ_right]; simp)
instance [h : Ev E v (∀ i, i < n → f i) (sized a) c m] : Ev E v (∀ i, i ∈ range n → f i) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (∀ i, i ≤ n → k ≤ i → f i) (sized a) c m] : Ev E v (∀ i, i ∈ Icc k n → f i) (sized 2) c m :=
  h.test (by simp only [mem_Icc]; tauto)
instance [h : Ev E v (¬ ∀ i, i < n → ¬ f i) (sized a) c m] : Ev E v (∃ i, i < n ∧ f i) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (¬ ∀ i, i ≤ n → ¬ f i) (sized a) c m] : Ev E v (∃ i, i ≤ n ∧ f i) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (∃ i, i < n ∧ f i) (sized a) c m] : Ev E v (∃ i, i ∈ range n ∧ f i) (sized 2) c m := h.test (by simp)
instance [h : Ev E v (∃ i, i ≤ n ∧ k ≤ i ∧ f i) (sized a) c m] : Ev E v (∃ i, i ∈ Icc k n ∧ f i) (sized 2) c m :=
  h.test (by simp only [mem_Icc]; tauto)

/-! ## Counts -/
theorem count_step {p : Prop} {j i : ℕ} {u s : Val} (h : Ev E u p (sized b) c m) (hs : s = num j) (hj : j ≤ i) (hi : i < N) :
    Ev E (pair u s) (j + if p then 1 else 0) (fun x t => t = num x) (ap .add .snd (.comp c .fst)) (1 + (1 + m + 1) + 1 + (wd N + 2) + 1) :=
  have h1 : Ev E (pair u s) j (sized (wd N)) .snd 1 := ⟨_, _, rfl, upto_sized ⟨hs, by omega⟩, le_rfl⟩
  have h2 : Ev E (pair u s) (if p then 1 else 0 : ℕ) (sized 2) (.comp c .fst) (1 + m + 1) := (h.test Iff.rfl).inRound.as fun _ => id
  (inferInstance : Ev E _ (j + if p then 1 else 0) _ _ _).as fun _ t => t.1
instance evCountBelow {d : ∀ a, PLift (Decidable (f a))} [hn : Up E v n N c' m']
    [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v #(@filter _ f (fun a => (d a).down) (range n)) (upto N) (upToBy c' (.num 0) (ap .add .snd (.comp c .fst)))
      (N * (1 + (1 + m + 1) + 1 + (wd N + 2) + 1 + 2 * N.size + 17) + 1 + m' + 9) :=
  letI : DecidablePred f := fun a => (d a).down
  have le (i : ℕ) : #(filter f (range i)) ≤ i := (card_filter_le ..).trans (card_range i).le
  Ev.upToBy (x := ()) (fun i s => s = num #(filter f (range i))) hn.ev inferInstance (fun _ u => u.1)
    (fun i e s u => (count_step (h ⟨i, num i, rfl, e.le.trans hn.ev.most⟩) u (le i) (e.trans_le hn.ev.most)).as fun _ t => by
      rw [t, range_add_one, filter_insert]; split_ifs <;> simp)
    fun _ u => ⟨u, (le n).trans hn.ev.most⟩
instance {d : ∀ a, PLift (Decidable (f a))}
    [h : Ev E v (#(filter (fun i => k ≤ i ∧ f i) (range n)) + if k ≤ n ∧ f n then 1 else 0) (sized a) c m] :
    Ev E v #(@filter _ f (fun a => (d a).down) (Icc k n)) (sized a) c m := h.as fun _ u => by
  have : #(@filter _ f (fun a => (d a).down) (Icc k n)) = #(filter (fun i => k ≤ i ∧ f i) (range (n + 1))) := by
    congr 1; ext i; simp; tauto
  rw [this, range_add_one, filter_insert]; split_ifs at u ⊢ <;> simpa using u
/-- A count over Fin n. -/
instance evCount {g : Fin n → Prop} {d : ∀ a, PLift (Decidable (g a))} [hn : Up E v n N c' m']
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (g i.a) (sized b) c m] :
    Ev E v #(@filter _ g (fun a => (d a).down) univ) (upto N) (upToBy c' (.num 0) (ap .add .snd (.comp c .fst)))
      (N * (1 + (1 + m + 1) + 1 + (wd N + 2) + 1 + 2 * N.size + 17) + 1 + m' + 9) :=
  letI : DecidablePred g := fun a => (d a).down
  let f (j : ℕ) : Prop := ∃ e : j < n, g ⟨j, e⟩
  have le (i : ℕ) : #(filter f (range i)) ≤ i := (card_filter_le ..).trans (card_range i).le
  Ev.upToBy (x := ()) (fun i s => s = num #(filter f (range i))) hn.ev inferInstance (fun _ u => u.1)
    (fun i e s u => (count_step (h (index ⟨i, e⟩ hn.ev.most)) u (le i) (e.trans_le hn.ev.most)).as fun _ t => by
      rw [t, range_add_one, filter_insert]; by_cases hg : g ⟨i, e⟩ <;> simp [f, e, hg, index])
    fun _ u => ⟨by
      rw [u, card_filter, card_filter, sum_range]; simp, (card_filter_le ..).trans (by simpa using hn.ev.most)⟩
end Cost
