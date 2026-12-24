import ExactSeeds.Robust.Proof.CheckMoves
import ExactSeeds.Robust.Proof.CheckLevels
/-! On a path with no lucky call, an error of zero shows true rows and true kept values. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Checks
open Classical Finset Function Common Engine Setup
open Shares (Rg Seat Place Product Wire)
variable {X : Setup} {V : X.Vals} {u : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a g m n : ℕ} {c : Rg} {k : Check} {x x' : X.G.Test}

theorem covers_even {σ : Slots} {short : Bool} {P j n j' n'} (h : Covers (σ := σ) short k .short (.fetch ⟨P, j⟩ n)) :
    Covers (σ := σ) short k .short (.fetch ⟨P, j'⟩ n') := by cases k <;> exact h
theorem left_even (w : Refusal X.Γ) {P j n j' n'} (h : w.Left .short (.fetch ⟨P, j⟩ n)) : w.Left .short (.fetch ⟨P, j'⟩ n') := by
  unfold Refusal.Left at h ⊢
  generalize w.view.getLast? = o at h ⊢
  rcases o with _ | o
  · dsimp only at h ⊢; split_ifs at h ⊢ <;> exact h
  · cases o <;> dsimp only at h ⊢ <;> first | exact h | (split_ifs at h ⊢ <;> exact h)
/-- The tests of a view have the shape that the layout of products needs. -/
theorem shaped : Shaped (u.test k a) := by
  unfold Sight.test
  cases u.task
  · exact ⟨fun _ _ _ h _ => h.1, fun _ _ _ _ _ _ h => ⟨h.1, covers_even h.2⟩⟩
  · exact ⟨fun _ _ _ _ h => absurd rfl h, fun _ _ _ _ _ _ ⟨w, p, h⟩ => ⟨w, p, left_even w h⟩⟩
theorem check_shaped (q : u.check X.t = some x) : Shaped x := by
  rw [check_eq] at q
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 q
  exact shaped
theorem height_bounds (l : c ≠ .long) : 0 < height u c ∧ height u c ≤ u.levels + if u.mode = .one ∧ c = .short then 1 else 0 :=
  let ⟨ne, _, _, len, _⟩ := X.fits.engine.folds #u.O u.mode c l
  ⟨List.length_pos_iff.2 ne, len⟩

/-- A round of a test that folds leaves the rows, the weights and the earlier levels. -/
theorem same_next (h : X.Grown u) (t : X.Takes u e y) (p : u.clock X.t = some (a, m)) (l : c ≠ .long) (s : m = 0 → c = .short)
    (w : (X.next u e y).level X.t c ≠ some (a, 0)) (k : ∀ i < n, u.level X.t c ≠ some (a, i)) :
    Same c n n (u.test .first a) ((X.next u e y).test .first a) := by
  have short (b x) : ¬ u.Holds X.t b (.plain .short x) := by
    obtain p | ⟨g, p, -⟩ := clock_iff.1 p
    · cases x <;> simp [Sight.Holds, p.1]
    · cases x <;> simp [Sight.Holds, p]
  have top : u.step X.t ≠ .top := fun q => by simp [Sight.clock, q] at p
  obtain ⟨f1, f2, f3⟩ := test_frame (u := u) (v := X.next u e y) (k := .first) (a := a) rfl
  have z : (u.test .first a).seen 0 = u.seen a := seen_clock rfl p
  have z' : ((X.next u e y).test .first a).seen 0 = (X.next u e y).seen a := seen_clock (u := u) (v := X.next u e y) rfl p
  refine ⟨f1.symm, f2.symm, f3.symm, fun i => ?_, ?_, fun i j => ?_, fun i j b => ?_⟩
  · rw [test_seen, test_seen]
    refine ⟨rfl, rfl, rfl, rfl, rfl, (next_chal h top _).symm, fun x => got_stays t ?_, fun x => got_stays t (short _ _)⟩
    cases c
    · obtain p | ⟨g, p, -⟩ := clock_iff.1 p
      · cases s p.2.2.2
      · cases x <;> simp [Sight.Holds, p]
    · exact short _ x
    · exact absurd rfl l
  · rw [z, z', next_wt, if_neg w]
  · rw [z, z', next_z, if_neg (k i j)]
  · rw [z, z']
    exact got_stays t fun q => k i b q.2.1

/-- An error of zero after n levels shows true rows and true kept values below n. -/
def Shown (V : X.Vals) (x : X.G.Test) (c : Rg) (n : ℕ) : Prop := V.error x c n = 0 → V.Rows x c ∧ V.Kept x c n
theorem shown_same (l : c ≠ .long) (s : Same c n n x x') (h : Shown V x c n) : Shown V x' c n := fun z =>
  let ⟨r, q⟩ := h ((error_same s l le_rfl le_rfl).trans z)
  ⟨rows_same s l r, kept_same s l (by omega) le_rfl q⟩
/-- Weights that hide no false row make the first claim show the rows. -/
theorem shown_zero (h : ¬ V.Hidden u) (p : u.level X.t c = some (a, 0)) : Shown V (u.test .first a) c 0 := fun z => by
  obtain ⟨m, q, -⟩ := level_iff.1 p
  rw [← folding_clock q] at z ⊢
  exact ⟨by_contra fun r => h ⟨c, .inl ⟨a, p, r, z⟩⟩, fun i j q => by omega⟩
/-- While a test folds, the claim after the levels so far shows the rows and the kept values. -/
theorem shown_clock (h : V.Fair u) : Bends u c → ∀ m n, u.clock X.t = some (a, m) → m ≤ u.levels + 1 →
    m + height u c = u.levels + 1 + n → Shown V (u.test .first a) c n := by
  have zero {u : X.G.Sight} (h : V.Fair u) (f : Bends u c) {m} (p : u.clock X.t = some (a, m)) (s : m + height u c = u.levels + 1 + 0) :
      Shown V (u.test .first a) c 0 :=
    have := (height_bounds (u := u) f.long).1
    shown_zero (fair_hidden h) (level_iff.2 ⟨m, p, f, by omega, by omega, by omega⟩)
  induction h with
  | @first u o d =>
    intro f m n p b s
    rcases n with _ | n
    · exact zero (.first o d) f p s
    obtain o | ⟨z, zs, w, rfl, -⟩ := o
    · simp [Sight.clock, o.step.2] at p
    have len := (height_bounds (u := auditing X.t z zs w) f.long).2
    have au : (auditing X.t z zs w).mode = .audit := rfl
    rw [au, if_neg (by simp)] at len
    obtain p | ⟨g, -, p⟩ := clock_iff.1 p
    · rw [au] at p; cases p.2.1
    · change m = 0 + 1 at p
      omega
  | @next u e y h t luck ih =>
    intro f' m n p b s
    rcases n with _ | n
    · exact zero (.next h t luck) f' p s
    have G := fair_grown h
    have f : Bends u c := f'.task rfl
    have l := f.long
    obtain ⟨pos, len⟩ := height_bounds (u := u) l
    change m ≤ u.levels + 1 at b
    change m + height u c = u.levels + 1 + (n + 1) at s
    have lv {i} (q : (X.next u e y).level X.t c = some (a, i)) : i = n + 1 := by
      obtain ⟨m', p', -, -, -, r⟩ := level_iff.1 q
      obtain rfl : m = m' := by simpa [p] using p'
      change i = m + height u c - (u.levels + 1) at r
      omega
    have one : u.levels < height u c → u.mode = .one ∧ c = .short := fun q => by
      by_contra r
      rw [if_neg r] at len
      omega
    have len' : height u c ≤ u.levels + 1 := len.trans (by split_ifs <;> omega)
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have p' := clock_back G t.1 f p fun q => (one (by omega)).1
    have q : u.level X.t c = some (a, n) := level_iff.2 ⟨m, p', f, by omega, by omega, by omega⟩
    have same : Same c n n (u.test .first a) ((X.next u e y).test .first a) := same_next G t p' l (fun q => (one (by omega)).2)
      (fun r => by have := lv r; omega) fun i b r => by
        obtain rfl : n = i := by simpa [q] using r
        omega
    intro z
    obtain ⟨z', kept⟩ : _ ∧ _ := by_contra fun r => luck (.inr ⟨c, a, n, q, z, r⟩)
    obtain ⟨r, w⟩ := shown_same l same (ih f m n p' (by omega) (by omega)) z'
    exact ⟨r, kept w⟩
/-- At the commit of a test that folds, the last claim shows the rows and all kept values. -/
theorem shown_last (h : V.Fair u) (f : Bends u c) (p : u.step X.t = .commit .first a g) : Shown V (u.test .first a) c (height u c) := by
  cases h with
  | first o =>
    obtain o | ⟨z, zs, w, rfl, -⟩ := o
    · rw [o.step.2] at p; cases p
    · have := (audit_commit rfl p).2.2
      rw [auditing, Sight.arm] at this
      simp only [List.nil_append] at this
      rw [skips_nil (f.task (by rfl))] at this
      cases this
  | @next u e y h t luck =>
    have G := fair_grown h
    have f : Bends u c := f.task rfl
    have p' := first_back G f p
    refine shown_same f.long (same_next G t p' f.long (by omega) (fun r => ?_) fun i _ r => ?_) (shown_clock h f _ _ p' le_rfl rfl)
    · obtain ⟨m, r, -⟩ := level_iff.1 r
      simp [Sight.clock, p] at r
    · obtain ⟨m, r, -, -, b, -⟩ := level_iff.1 r
      obtain rfl : u.levels + 1 = m := by simpa [p'] using r
      omega
theorem sound (h : V.Fair u) (q : u.check X.t = some x) (n : ∀ i, V.tested x u.last c i = 0) : V.True x c := by
  by_cases F : x.Folds c
  · obtain ⟨z, o⟩ := (tested_iff F u.last).1 n
    obtain ⟨a, g, p, rfl⟩ := check_folds q F
    have := shown_last h ((folds_task rfl).1 F) p
    rw [← test_height (k := .first) (a := a)] at this
    exact ⟨(this z).1, fun _ => ⟨(this z).2, o⟩⟩
  · exact ⟨by_contra fun r => fair_hidden h ⟨c, .inr ⟨x, q, F, r, n none⟩⟩, fun f => absurd f F⟩
theorem complete (S : Shaped x) (w : V.True x c) (l i) : V.tested x l c i = 0 := by
  by_cases F : x.Folds c
  · exact (tested_iff F l).2 ⟨error_kept S F.2.1 w.1 le_rfl (w.2 F).1, (w.2 F).2⟩ i
  · cases i with
    | none =>
      rw [Vals.tested, tested_plain _ _ F]
      exact sum_eq_zero fun i _ => sum_eq_zero fun y hy => by rw [w.1 i y (mem_filter.1 hy).2, map_zero, mul_zero]
    | some t => exact sum_eq_zero fun n _ => by rw [Test.tested, if_neg F, if_neg (Option.some_ne_none t)]
end ExactSeeds.Robust.Proof.Checks
