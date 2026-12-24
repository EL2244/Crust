import Seed.Proof.EpochBase
import Common.Tools.Calls
import Common.Tools.Law
import Common.Tools.Mean
/-! # What a reduction can tell from the session's replies: the book, the log, records and who keeps tails -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed
open Classical Finset Common
section General
variable {Q Q' α β σ τ υ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- A program served by hd under the host H runs as under the host G, along a relation that each call keeps. -/
theorem law_rel (H : (y : Q') → τ → R' y × τ) (hd : (x : Q) → σ → Prog Q' R' (R x × σ)) (G : (x : Q) → υ → R x × υ)
    (Rel : υ → σ → τ → Prop) (hstep : ∀ u s t x, Rel u s t → ∃ s' t',
      lawWith (fun y t => .pure (H y t)) (hd x s) t = .pure (((G x u).1, s'), t') ∧ Rel (G x u).2 s' t')
    (ψ : υ → τ) (hψ : ∀ u s t, Rel u s t → ψ u = t) (p : Prog Q R α) {u s t} (h : Rel u s t) :
    (lawWith (fun y t => .pure (H y t)) (p.serve hd s) t).map (fun r => (r.1.1, r.2)) =
      (lawWith (fun x u => .pure (G x u)) p u).map fun r => (r.1, ψ r.2) := by
  induction p generalizing u s t with
  | ret a => simp only [Prog.serve, lawWith, PMF.pure_map, hψ _ _ _ h]
  | draw q k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih _ h]
  | ask x k ih =>
    obtain ⟨s', t', e, hr⟩ := hstep u s t x h
    have hb := lawWith_seq (h := fun y t => PMF.pure (H y t)) (hd x s) (fun r => (k r.1).serve hd r.2) t
    rw [e, PMF.pure_bind] at hb
    show (lawWith _ (hd x s >>= fun r => (k r.1).serve hd r.2) t).map _ = _
    rw [hb, lawWith, PMF.pure_bind]
    exact ih _ hr

/-- Runs one program for each index of a list, and collects the values. -/
def gather (g : ι → Prog Q R β) (d : β) : List ι → Prog Q R (ι → β)
  | [] => pure fun _ => d
  | i :: l => g i >>= fun b => gather g d l >>= fun v => pure (Function.update v i b)
theorem law_gather {h : (x : Q) → τ → PMF (R x × τ)} {g : ι → Prog Q R β} {v : ι → β} {t : τ}
    (e : ∀ i, lawWith h (g i) t = .pure (v i, t)) (d : β) (l : List ι) :
    lawWith h (gather g d l) t = .pure (fun i => if i ∈ l then v i else d, t) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [gather, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih, PMF.pure_bind, lawWith_pure]
    congr 2
    funext j
    by_cases c : j = i
    · simp [c]
    · simp [c]
theorem law_gather_univ [Fintype ι] {h : (x : Q) → τ → PMF (R x × τ)} {g : ι → Prog Q R β} {v : ι → β} {t : τ}
    (e : ∀ i, lawWith h (g i) t = .pure (v i, t)) (d : β) : lawWith h (gather g d univ.toList) t = .pure (v, t) := by
  rw [law_gather e]
  simp
theorem calls_gather {o : Q → Bool} {g : ι → Prog Q R β} (e : ∀ i, (g i).Calls o 0) (d : β) (l : List ι) :
    (gather g d l).Calls o 0 := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih => exact .bind_le (e i) (fun _ => .bind_le ih (fun _ => .pure _ 0) le_rfl) le_rfl
end General

namespace Session
variable {F S U V P : Type} [Field F] {p : Setup F S U V P}
theorem round_passed {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x y}
    (h : round q e m x = some (m', y)) (hp : m'.passed) : m.passed ∨ ∃ o, y.2.1 = .coin o := by
  unfold round at h
  split at h
  · cases h; exact .inl hp
  · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; exact .inl hp
  · cases h; exact .inl hp
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · obtain ⟨c, l, -, rfl⟩ := settle_eq h; exact .inl hp
    · cases h; exact .inl hp
  · obtain ⟨c, l, -, rfl⟩ := settle_eq h; exact .inl hp
  · obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.1 h
    cases h; exact .inl hp
  · obtain ⟨-, h⟩ := Option.ite_none_left_eq_some.1 h
    cases h; exact .inr ⟨_, rfl⟩
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h; exact .inl hp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact .inl hp
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h; exact .inl hp
  · cases h

namespace Frame
variable {Pr K G Col Y : Type} {A : Kinds} {k : ℕ} {w : Frame p Pr A K G Col k} [Fintype Pr] {rule : w.Rule}
  {z : w.Draws Y} {σ : w.State} {xs : List w.Call}
variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G]
  [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
theorem coined (π : Pr) (h : ((after rule z xs).mem π).passed) : ∃ c o, (π, c, .coin o) ∈ (after rule z xs).log := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [after_cons] at h ⊢
    cases x
    case round ρ x =>
      simp only [step] at h ⊢
      split at h
      · rename_i m y e
        by_cases c : π = ρ
        · subst c
          simp only [Function.update_self] at h
          rcases round_passed (Option.ite_none_right_eq_some.1 e).2 h with a | ⟨o, a⟩
          · obtain ⟨c, o, a⟩ := ih a
            exact ⟨c, o, List.mem_cons_of_mem _ a⟩
          · exact ⟨y.1, o, a ▸ List.mem_cons_self⟩
        · simp only [Function.update_of_ne c] at h
          obtain ⟨c, o, a⟩ := ih h
          exact ⟨c, o, List.mem_cons_of_mem _ a⟩
      · exact ih h
    case fix t =>
      simp only [step] at h ⊢
      split_ifs at h ⊢ <;> exact ih h
    all_goals exact ih h

/-- The book and the log after a call, from its reply. -/
def track (s : w.State) : (x : w.Call) → x.Reply Y → w.State
  | .round π _, y => { s with log := (y.map fun y => (π, y.1, y.2.1)).toList ++ s.log }
  | x, _ => { s with book := s.book.step rule x }
theorem track_step {s : w.State} (h : s.book = σ.book ∧ s.log = σ.log) (real : Bool) (x : w.Call) :
    (track (rule := rule) s x (reply z σ real (step z σ rule x) x)).book = (step z σ rule x).book ∧
      (track (rule := rule) s x (reply z σ real (step z σ rule x) x)).log = (step z σ rule x).log := by
  cases x
  case round π x =>
    simp only [track, reply, step]
    split <;> rename_i e <;> rw [e] <;> exact ⟨h.1, by simp [h.2]⟩
  case fix t =>
    refine ⟨by rw [book_step, ← h.1]; rfl, ?_⟩
    simp only [track, step]
    split_ifs <;> exact h.2
  all_goals exact ⟨congrArg (Book.step rule · _) h.1, h.2⟩

/-- A post of the coin in the run r at the point j. -/
def Coined (s : w.State) (r : w.τ.Run) (j : F) (whole : Bool) : Prop :=
  ∃ π e o, (π, Ctx.echoed e, Body.coin o) ∈ s.log ∧ e.1.1 = r ∧ w.point π = j ∧ (whole → o.isSome)
theorem coined_iff (hw : w.Ok N B ε η) (r : w.τ.Run) (j : F) (b : Bool) : Coined (after rule z xs) r j b ↔
    ∃ π, (after rule z xs).run π = r ∧ w.point π = j ∧ ((after rule z xs).mem π).passed ∧
      (b → Whole (w.env z π) ((after rule z xs).mem π)) := by
  have hi := inv_after (rule := rule) (z := z) (xs := xs) hw
  constructor
  · rintro ⟨π, e, o, a, rfl, rfl, c⟩
    obtain ⟨h1, h2, h3⟩ := hi.log _ _ _ a
    cases h2
    refine ⟨π, rfl, rfl, (hi.good π).passed.2 h1, fun d => ?_⟩
    by_contra n
    rw [h3, if_neg n] at c
    cases c d
  · rintro ⟨π, rfl, rfl, a, c⟩
    obtain ⟨x, o, l⟩ := coined π a
    obtain ⟨-, rfl, h3⟩ := hi.log _ _ _ l
    exact ⟨π, _, o, l, rfl, rfl, fun d => by rw [h3, if_pos (c d)]; rfl⟩
theorem record_iff (hw : w.Ok N B ε η) (r : w.τ.Run) :
    (after rule z xs).record r ≠ none ↔ ∃ j, Coined (after rule z xs) r j false := by
  have hi := inv_after (rule := rule) (z := z) (xs := xs) hw
  simp only [coined_iff hw]
  constructor
  · intro h
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨π, a, b, -⟩ := hi.record r D hD
    exact ⟨_, π, a, rfl, (hi.good π).passed.2 b, nofun⟩
  · rintro ⟨j, π, rfl, -, a, -⟩
    exact hi.recorded π ((hi.good π).passed.1 a)

/-- All tested rows are safe. -/
def Ruled (b : w.Book) : Prop := (∀ y ∈ b.seedTests, Safe b y.1 (p.row y.2) false) ∧ ∀ y ∈ b.tailTests, Safe b y.1 y.2
    true
theorem Ruled.step {b : w.Book} (h : Ruled b) (x : w.Call) : Ruled (b.step Safe x) := by
  unfold Book.step
  split_ifs with c
  · exact c
  · exact h
theorem Ruled.tail {b : w.Book} (h : Ruled b) {r v} (hv : (r, v) ∉ b.tailTests) :
    b.step Safe (.tail r v) = { b with tails := insert (r, v) b.tails } := by
  have e : b.move (.tail r v) = { b with tails := insert (r, v) b.tails } := if_pos hv
  rw [Book.step, e]
  exact if_pos h
theorem Book.step_mono (b : w.Book) (x : w.Call) : b.exposedTail ⊆ (b.step Safe x).exposedTail ∧
    b.tails ⊆ (b.step Safe x).tails ∧ b.tailTests ⊆ (b.step Safe x).tailTests ∧
    ((∀ r v, x ≠ .testTail r v) → (b.step Safe x).tailTests = b.tailTests) := by
  unfold Book.step
  split_ifs
  · cases x <;> simp only [Book.move] <;> (try split_ifs) <;> simp
  · simp
theorem exposedIn_mono' {X X' : Finset Pr} (h : X ⊆ X') (r : w.τ.Run) : w.exposedIn X r ⊆ w.exposedIn X' r :=
  fun _ hj => let ⟨a, x, b, c⟩ := mem_filter.1 hj
    mem_filter.2 ⟨a, x, b, fun ⟨π, d, e⟩ => c ⟨π, fun f => d (h f), e⟩⟩
end Frame
end Session
end Seed
