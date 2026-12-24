import Seed.Proof.SessionInvLate
/-! # The invariant holds on each path -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

/-- A member posts a file only if a party is missing. -/
theorem round_missing {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x y}
    (h : round q e m x = some (m', y)) (h5 : m'.last = some .file) : missing e m' ≠ ∅ := by
  have hs : ∀ m, settle q e m = some (m', y) → missing e m' ≠ ∅ := fun m h => by
    unfold settle plain at h
    dsimp only at h
    split_ifs at h with c1 c2 <;> cases h
    · cases h5
    · exact c2
  unfold round at h
  split at h
  · cases h; cases h5
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; cases h5
  · cases h; cases h5
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · exact hs _ h
    · cases h; cases h5
  · exact hs _ h
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h; cases h5
  · unfold coin at h
    split_ifs at h <;> cases h <;> cases h5
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; cases h5
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; cases h5
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; cases h5
  · cases h

variable (z σ) in
def Files : Prop := ∀ π, (σ.mem π).last = some .file → missing (w.env z π) (σ.mem π) ≠ ∅

theorem good_round (hw : w.Ok N B ε η) (hi : Inv z σ) (h5 : Files z σ) (hle : σ.Le σ') {π x m y}
    (ho : out z σ π x = some (m, y)) (hm : σ'.mem π = m) : Good z σ' π ∧ Said z σ' π y.1 y.2.1 := by
  obtain ⟨⟨hn, -⟩, ho⟩ := Option.ite_none_right_eq_some.1 ho
  have hx : ∀ j b, (x j).filter (fun y => Counts z σ π j y.1) = some b → Counts z σ π j b.1 := fun j b e =>
    of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
  unfold round at ho
  split at ho <;> rename_i hl
  · exact good_join hi hle hl ho hm
  · exact good_deal hw hi hle hl hx ho hm
  · exact good_state hi hle hl hn hx ho hm
  · exact good_answer hw hi hle hl hx ho hm
  · exact good_file hi hle hl ho hm
  · exact good_echo hw hi hle hl (h5 π hl) hx ho hm
  · exact good_coin hi hle hl hx ho hm
  · exact good_spread hw hi hle hl hx ho hm
  · exact good_gather hw hi hle hl hx ho hm
  · exact good_show hw hi hle hl hx ho hm
  · cases ho

/-- A call that moves no process keeps the invariant. -/
theorem inv_still (hi : Inv z σ) (hle : σ.Le σ') (hb : BookOk σ'.book) (h1 : σ'.mem = σ.mem) (h2 : σ'.log = σ.log)
    (h3 : σ'.record = σ.record) : Inv z σ' := by
  refine ⟨hb, fun π c b h => (hi.log π c b (h2 ▸ h)).mono hi hle, fun π => good_same hi hle (by rw [h1]), ?_, ?_⟩
  · simpa only [State.run, h1, h3] using hi.record
  · simpa only [State.run, h1, h3] using hi.recorded

theorem inv_step (hw : w.Ok N B ε η) (hi : Inv z σ) (h5 : Files z σ) (x : w.Call)
    (hb : BookOk (step z σ rule x).book) : Inv z (step z σ rule x) ∧ Files z (step z σ rule x) := by
  have hle : σ.Le (step z σ rule x) := le_step x
  cases x
  case round π x =>
    simp only [step] at hle hb ⊢
    split at hle
    swap
    · exact ⟨hi, h5⟩
    rename_i m y ho
    obtain ⟨g1, g2⟩ := good_round hw hi h5 hle ho (by simp)
    have hg : ∀ ρ, Good z _ ρ := fun ρ => if e : ρ = π then e ▸ g1 else good_same hi hle (by simp [e])
    refine ⟨⟨hi.book, fun ρ c b h => ?_, hg, fun r D h => ?_, fun ρ h => ?_⟩, fun ρ h => ?_⟩
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact g2
      · exact (hi.log ρ c b h).mono hi hle
    · dsimp only at h
      split_ifs at h with c
      · cases h
        have := g1.passed
        simp only [Function.update_self] at this
        exact ⟨π, by simp [State.run, c.2.1], by simpa using this.1 c.1, by simp⟩
      · obtain ⟨ρ, a1, a2, a3⟩ := hi.record r D h
        exact ⟨ρ, (hle.run (by omega)).trans a1, a2.trans (hle.mem ρ).rank,
          by rw [(hle.mem ρ).counted (by omega), (hle.mem ρ).files (by omega)]; exact a3⟩
    · by_cases e : ρ = π
      · subst e
        have := g1.passed.2 h
        simp only [Function.update_self, State.run] at this ⊢
        split_ifs with c
        · nofun
        · exact fun a => c ⟨this, trivial, a⟩
      · simp only [Function.update_of_ne e] at h
        obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (hi.recorded ρ h)
        rw [hle.run (by omega), hle.record _ D hD]
        nofun
    · by_cases e : ρ = π
      · subst e
        simp only [Function.update_self] at h ⊢
        exact round_missing (Option.ite_none_right_eq_some.1 ho).2 h
      · simp only [Function.update_of_ne e] at h ⊢
        exact h5 ρ h
  case fix t =>
    simp only [step] at hle hb ⊢
    split_ifs at hle hb ⊢
    · exact ⟨inv_still hi hle hb rfl rfl rfl, h5⟩
    · exact ⟨hi, h5⟩
  all_goals exact ⟨inv_still hi hle hb rfl rfl rfl, h5⟩

theorem inv_files (hw : w.Ok N B ε η) : Inv z (after rule z xs) ∧ Files z (after rule z xs) := by
  induction xs with
  | nil =>
    have r0 : ∀ π, ((after rule z []).mem π).rank = 0 := fun _ => rfl
    refine ⟨⟨bookOk_after (rule := rule) (xs := []), nofun, fun π => ?_, nofun, fun π h => ?_⟩, nofun⟩
    · constructor <;> first | (rw [r0]; omega) | exact fun _ => rfl | (rw [r0]; simp [after]) | nofun
    · rw [r0] at h
      omega
  | cons x xs ih =>
    exact inv_step hw ih.1 ih.2 x (by rw [← after_cons, book_after]; exact bookOk_after)
theorem inv_after (hw : w.Ok N B ε η) : Inv z (after rule z xs) := (inv_files hw).1

/-- One process at most has dealt at a point of a run. -/
theorem At.unique (h : Inv z σ) {ρ ρ' : Pr} {j : F} (h1 : At σ ρ r j) (h2 : At σ ρ' r j) : ρ = ρ' :=
  keys_inj (Option.some.inj ((h1.joins h).1.symm.trans (h2.joins h).1))
set_option linter.unusedVariables false in
/-- A process in a run is exposed exactly if its point is. -/
theorem At.mem_C (hw : w.Ok N B ε η) (h : Inv z σ) {ρ : Pr} {j : F} (h1 : At σ ρ r j) :
    j ∈ σ.C r ↔ ρ ∈ σ.book.exposed := h1.mem_exposedIn h _
set_option linter.unusedVariables false in
theorem At.mem_tail (hw : w.Ok N B ε η) (h : Inv z σ) {ρ : Pr} {j : F} (h1 : At σ ρ r j) :
    j ∈ w.exposedIn σ.book.exposedTail r ↔ ρ ∈ σ.book.exposedTail := h1.mem_exposedIn h _
/-- In a run with a process, exposed parties are corrupt. -/
theorem At.tail_subset (h : Inv z σ) {ρ : Pr} {j : F} (h1 : At σ ρ r j) :
    w.exposedIn σ.book.exposedTail r ⊆ σ.corruptIn r.1 := fun i hi => by
  obtain ⟨rfl, -, h2⟩ := h1
  obtain ⟨a1, x, a2, a3⟩ := mem_filter.1 hi
  refine mem_filter.2 ⟨a1, (((h.good ρ).joins h2).2.2 i x a2).2.elim id fun ⟨π, b1, b2, b3⟩ => ?_⟩
  have := h.book.owner π (by_contra fun hn => a3 ⟨π, hn, b1, b2, b3⟩)
  rwa [b1, b2] at this
/-- A table that became final beside at most f corrupt parties was built by a process by then. -/
theorem fixed_origin (hw : w.Ok N B ε η) {t : w.τ.Root} (h : (t, true) ∈ (after rule z xs).fixed) :
    ∃ ys, ys <:+ xs ∧ #((after rule z ys).corruptIn t.s) ≤ p.f t.s ∧
      ∃ ρ, w.attempt ρ = t.s ∧ ((after rule z ys).mem ρ).table = some t := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    have old : (t, true) ∈ (after rule z xs).fixed → ∃ ys, ys <:+ x :: xs ∧
        #((after rule z ys).corruptIn t.s) ≤ p.f t.s ∧
          ∃ ρ, w.attempt ρ = t.s ∧ ((after rule z ys).mem ρ).table = some t := fun a =>
      (ih a).imp fun ys b => ⟨b.1.trans (List.suffix_cons x xs), b.2⟩
    rw [after_cons] at h
    cases x
    case round π x =>
      simp only [step] at h
      split at h <;> exact old h
    case fix t' =>
      simp only [step] at h
      split_ifs at h with c
      swap
      · exact old h
      refine (List.mem_cons.1 h).elim (fun e => ?_) old
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      replace e : #((after rule z xs).corruptIn t.s) ≤ p.f t.s := of_decide_eq_true e.symm
      obtain ⟨j, j1, j2⟩ := exists_mem_notMem_of_card_lt_card ((e.trans_lt (hw.lt _)).trans_le c)
      obtain ⟨j3, -, j4⟩ := mem_filter.1 j1
      obtain ⟨ρ, a1, -, a3⟩ := j4.resolve_left fun a => j2 (mem_filter.2 ⟨j3, a⟩)
      exact ⟨xs, List.suffix_cons _ xs, e, ρ, a1, ((inv_after hw).log _ _ _ a3).2.2⟩
    all_goals exact old h
end Seed.Session.Frame
