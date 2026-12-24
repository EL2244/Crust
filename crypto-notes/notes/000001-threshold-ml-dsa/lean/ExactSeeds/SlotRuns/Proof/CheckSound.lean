import ExactSeeds.SlotRuns.Proof.CheckMoves
/-! On a path with no lucky call, an error of zero shows true rows and true kept values. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Checks
open Classical Finset Function Common Engine Setup
variable {X : Setup} {V : X.Vals} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g m n : ℕ} {c : Rg} {k : Check}

/-- An error of zero after n levels shows true rows and true kept values below n. -/
def Shown (V : X.Vals) (u : X.G.Sight) (a : ℕ) (c : Rg) (n : ℕ) : Prop :=
  V.error (u.seen a) u.one c n = 0 → V.Rows (u.seen a) false .first c ∧ V.Kept (u.seen a) u.one c n
theorem shown_same {v : X.G.Sight} (l : c ≠ .long) (o : v.one = u.one) (s : Same c n n (u.seen a) (v.seen a)) (h : Shown V u a c n) :
    Shown V v a c n := fun z => by
  rw [o] at z ⊢
  obtain ⟨r, q⟩ := h ((error_same s l le_rfl le_rfl).trans z)
  exact ⟨rows_same s l r, kept_same s l (by omega) le_rfl q⟩
/-- While check 1 folds on an attempt, the claim after the levels so far shows the rows and the kept values. -/
theorem shown_clock (h : V.Fair u) (l : c ≠ .long) : ∀ m n, u.clock X.t = some (a, m) → m ≤ X.G.levels u.one + 1 →
    m + (X.G.blocks u.one c).length = X.G.levels u.one + 1 + n → Shown V u a c n := by
  induction h with
  | first f => intro m n p; simp [Sight.clock, f.step.2] at p
  | @next u e y h t luck ih =>
    intro m n p b s
    have G := fair_grown h
    have f := clock_fast (grown_next G t) p
    obtain ⟨ne, -, -, len, -⟩ := X.fits.engine.folds f u.one c l
    have pos := List.length_pos_iff.2 ne
    change m ≤ X.G.levels u.one + 1 at b
    change m + (X.G.blocks u.one c).length = X.G.levels u.one + 1 + n at s
    have lv {i} (q : (X.next u e y).level X.t c = some (a, i)) : i = n := by
      obtain ⟨m', p', -, -, -, r⟩ := level_iff.1 q
      obtain rfl : m = m' := by simpa [p] using p'
      change i = m + (X.G.blocks u.one c).length - (X.G.levels u.one + 1) at r
      omega
    rcases n with _ | n
    · refine fun z => ⟨by_contra fun r => luck ⟨c, .inl ⟨a, level_iff.2 ⟨m, p, l, ?_, ?_, ?_⟩, r, z⟩⟩, fun i j q => by omega⟩
      · exact s.ge
      · change m ≤ X.G.levels u.one; omega
      · change 0 = m + (X.G.blocks u.one c).length - (X.G.levels u.one + 1); omega
    · have one : X.G.levels u.one < (X.G.blocks u.one c).length → u.one = true ∧ c = .short := fun q => by
        by_contra r
        rw [if_neg r] at len
        omega
      have len' : (X.G.blocks u.one c).length ≤ X.G.levels u.one + 1 := len.trans (by split_ifs <;> omega)
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have p' := clock_back G t.1 f p fun q => (one (by omega)).1
      have q : u.level X.t c = some (a, n) := level_iff.2 ⟨m, p', l, by omega, by omega, by omega⟩
      have same : Same c n n (u.seen a) ((X.next u e y).seen a) := same_next G t p' l (fun q => (one (by omega)).2)
        (fun r => by have := lv r; omega) fun i b r => by
          obtain rfl : n = i := by simpa [q] using r
          omega
      intro z
      obtain ⟨z', kept⟩ : _ ∧ _ := by_contra fun r => luck ⟨c, .inr (.inr ⟨a, n, q, z, r⟩)⟩
      obtain ⟨r, w⟩ := shown_same (u := u) (v := X.next u e y) l rfl same (ih m n p' (by omega) (by omega)) z'
      exact ⟨r, kept w⟩
theorem check_first (f : X.Γ.fast = false) (q : u.check X.t = some (k, a)) : ∃ g, u.step X.t = .verdict k a g := by
  unfold Sight.check at q
  split at q
  · rename_i p; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj q); exact ⟨_, p⟩
  · simp [Profile.short, f] at q
  · cases q
/-- At the Verdict of check 1 the last claim shows the rows and all kept values. -/
theorem shown_last (h : V.Fair u) (f : X.Γ.fast = false) (l : c ≠ .long) (p : u.step X.t = .verdict .first a g) :
    Shown V u a c (X.G.blocks u.one c).length := by
  cases h with
  | first f => rw [f.step.2] at p; cases p
  | @next u e y h t luck =>
    have G := fair_grown h
    have p' := first_back G f p
    refine shown_same (u := u) l rfl (same_next G t p' l (by omega) (fun r => ?_) fun i _ r => ?_)
      (shown_clock h l _ _ p' le_rfl rfl)
    · obtain ⟨m, r, -⟩ := level_iff.1 r
      simp [Sight.clock, p] at r
    · obtain ⟨m, r, -, -, b, -⟩ := level_iff.1 r
      obtain rfl : X.G.levels u.one + 1 = m := by simpa [p'] using r
      omega
theorem sound (h : V.Fair u) (q : u.check X.t = some (k, a)) (n : ∀ i, V.tested u k a c i = 0) : V.True u k a c := by
  by_cases F : Folds X.Γ k c
  · obtain ⟨z, o⟩ := (tested_iff F u.last).1 n
    obtain ⟨f, rfl, l⟩ := F
    obtain ⟨g, p⟩ := check_first f q
    obtain ⟨r, w⟩ := shown_last h f l p z
    exact ⟨by simpa [Profile.short, f] using r, fun _ => ⟨w, o⟩⟩
  · refine ⟨?_, fun f => absurd f F⟩
    cases h with
    | first f => simp [Sight.check, f.step.2] at q
    | next h t luck => exact by_contra fun r => luck ⟨c, .inr (.inl ⟨k, a, q, F, r, n none⟩)⟩
theorem complete (w : V.True u k a c) (i) : V.tested u k a c i = 0 := by
  by_cases F : Folds X.Γ k c
  · refine (tested_iff F u.last).2 ⟨?_, (w.2 F).2⟩ i
    obtain ⟨f, rfl, l⟩ := F
    exact error_kept f l (by simpa [Profile.short, f] using w.1) le_rfl (w.2 ⟨f, rfl, l⟩).1
  · cases i with
    | none =>
      rw [Vals.tested, tested_plain _ _ _ F]
      exact sum_eq_zero fun x hx => by rw [w.1 x (mem_filter.1 hx).2, map_zero, mul_zero]
    | some t => exact sum_eq_zero fun n _ => by rw [Seen.tested, if_neg F, if_neg (Option.some_ne_none t)]
end ExactSeeds.SlotRuns.Proof.Checks
