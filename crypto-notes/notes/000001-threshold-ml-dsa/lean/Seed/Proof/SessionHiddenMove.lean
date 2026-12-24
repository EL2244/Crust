import Seed.Proof.SessionShift
import Seed.Proof.SessionHiddenGuess
import Seed.Proof.HiddenAlg
/-! # The shift that moves P_v(0) on closed rows -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

open HiddenAlg (vanish vanish_zero vanish_mem natDegree_vanish)

/-- The parties that are corrupt or exposed, or have voted on the row. -/
def closed (b : w.Book) (r : w.τ.Run) (v : V) : Finset F := {j ∈ p.committee r.1 |
  p.party r.1 j ∈ b.corrupt ∨ j ∈ w.exposedIn b.exposed r ∨ (r, v, j) ∈ b.votes}
/-- The true coin of a run's record. -/
def coinOfH (σ : w.State) (r : w.τ.Run) : p.Coin := ((σ.record r).map fun D => (trueTable σ r D).coin).getD 0
abbrev Amounts (w : Frame p Pr A K G Col k) := w.τ.Run → (v : V) → p.Pad v
/-- A pad with the mask that keeps its check value under the coin g. -/
def masked (g : p.Coin) (v : V) : p.Pad v →ₗ[F] p.Pair v := LinearMap.id.prod (- p.mac v g)
/-- The shift by ζ, which vanishes at the dealers in closed and at the holders in X. -/
def move (b : w.Book) (g : w.τ.Run → p.Coin) (X : w.τ.Run → Finset F) (ζ : w.Amounts) : w.Shift := fun r i x =>
  (fun v => masked (g r) v (((vanish (closed b r v)).eval i * (vanish (X r)).eval x) • ζ r v), 0)
/-- The amounts move closed rows alone, and leave the tails that parties outside X still hold. -/
structure Fits (b : w.Book) (X : w.τ.Run → Finset F) (ζ : w.Amounts) : Prop where
  few : ∀ r v, ζ r v ≠ 0 → #(X r) ≤ p.f r.1 ∧ #(closed b r v) < p.T r.1
  sub : ∀ r, w.exposedIn b.exposed r ⊆ X r
  tail : ∀ r, ∀ h ∈ w.exposedIn b.exposedTail r, h ∈ X r ∨ ∀ v, (ζ r v).2 = 0

variable {b : w.Book} {g : w.τ.Run → p.Coin} {X : w.τ.Run → Finset F} {ζ ζ' : w.Amounts}
theorem move_add : move b g X ζ + move b g X ζ' = move b g X (ζ + ζ') := by
  funext r i x
  refine Prod.ext (funext fun v => ?_) (add_zero _)
  simp only [move, Pi.add_apply, Prod.fst_add, smul_add, map_add]
theorem move_of_zero (h : ∀ v, ζ r v = 0) : move b g X ζ r = 0 := by
  funext i x
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [move, h v, smul_zero, map_zero]
  rfl
theorem move_zero : move b g X 0 = 0 := funext fun _ => move_of_zero fun _ => rfl
theorem move_origin (v : V) : ((move b g X ζ r 0 0).1 v).1 = ζ r v := by
  simp [move, masked, vanish_zero]
theorem Fits.shape (h : Fits b X ζ) : Shape (move b g X ζ) := by
  refine ⟨fun r i => poly_prod (poly_pi fun v => Uq.Poly.map _ ?_) poly_zero,
    fun r x => poly_pi fun v => Uq.Poly.map _ ?_⟩
  · by_cases e : ζ r v = 0
    · simpa [e] using poly_zero
    · have := (poly_eval (Nat.lt_succ_of_le ((natDegree_vanish _).trans (h.few r v e).1)) (ζ r v)).smul
        ((vanish (closed b r v)).eval i)
      simpa only [smul_smul] using this
  · by_cases e : ζ r v = 0
    · simpa [e] using poly_zero
    · have := (poly_eval ((natDegree_vanish _).trans_lt (h.few r v e).2) (ζ r v)).smul ((vanish (X r)).eval x)
      simpa only [smul_smul, mul_comm] using this
theorem ne_zero_of_exposed (hw : w.Ok N B ε η) {E : Finset Pr} {h : F} (hh : h ∈ w.exposedIn E r) : h ≠ 0 :=
  fun e => hw.zero _ (e ▸ (mem_filter.1 hh).1)
theorem move_dealer (hw : w.Ok N B ε η) {v : V} {j : F} (hj : j ∈ closed b r v) (x : F) :
    (move b g X ζ r j x).1 v = 0 := by
  simp only [move, vanish_mem hj fun e => hw.zero _ (e ▸ (mem_filter.1 hj).1), zero_mul, zero_smul, map_zero]
theorem move_holder {h : F} (hh : h ∈ X r) (h0 : h ≠ 0) (i : F) : move b g X ζ r i h = 0 := by
  refine Prod.ext (funext fun v => ?_) rfl
  simp only [move, vanish_mem hh h0, mul_zero, zero_smul, map_zero]
  rfl
theorem Fits.spares (hw : w.Ok N B ε η) (h : Fits b X ζ) : Spares (move b g X ζ) b := by
  refine ⟨fun r i hi x => Prod.ext (funext fun v => move_dealer hw ?_ x) rfl,
    fun r x hx i => move_holder (h.sub r hx) (ne_zero_of_exposed hw hx) i, fun r x hx v => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hi).1, .inr (.inl hi)⟩
  · rcases h.tail r x hx with a | a
    · rw [move_holder a (ne_zero_of_exposed hw hx)]; rfl
    · simp [move, masked, a v]
theorem Fits.shown (hw : w.Ok N B ε η) (h : Fits b X ζ) {v : V} {j i : F} (hj : j ∈ p.committee r.1)
    (hs : Shown b r v j i) : (move b g X ζ r j i).1 v = 0 := by
  rcases hs with a | a | a
  · exact move_dealer hw (mem_filter.2 ⟨hj, .inl a⟩) i
  · rw [move_holder (h.sub r a) (ne_zero_of_exposed hw a)]; rfl
  · exact move_dealer hw (mem_filter.2 ⟨hj, .inr (.inr a)⟩) i

theorem two_le_rank {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x y}
    (h : round q e m x = some (m', y)) (hl : m'.last = some .spread) : 2 ≤ m.rank := by
  unfold round at h
  split at h <;> rename_i hm
  · cases h; cases hl
  · unfold deal at h
    dsimp only at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; cases hl
  all_goals simp [Member.rank, hm, Step.rank]
theorem Fits.few_at (h : Fits (bookAfter rule xs) X ζ) (hy : ys <:+ xs) {v : V} (hv : ζ r v ≠ 0) :
    #((after rule z ys).C r) ≤ p.f r.1 := by
  refine (card_le_card ((exposedIn_mono (le_after hy).exposed).trans ?_)).trans (h.few r v hv).1
  rw [book_after]
  exact h.sub r
theorem Fits.quiet (hw : w.Ok N B ε η) (h : Fits (bookAfter rule xs) X ζ) (hf : Fit (after rule z xs)) {x : w.Call}
    (hx : x :: ys <:+ xs) :
    Quiet z (after rule z ys) (move (bookAfter rule xs) (coinOfH (after rule z xs)) X ζ) x := by
  cases x with
  | round π x =>
    intro m y ho
    refine ⟨fun _ => sum_eq_zero fun _ _ => rfl, fun hl c hc j v => ?_⟩
    by_cases e : ζ ((after rule z ys).run π) v = 0
    · simp [move, e, tag]
    have hm : (after rule z (.round π x :: ys)).mem π = m := by
      rw [after_cons, step, ho]
      simp only [Function.update_self]
    have h2 : 2 ≤ ((after rule z ys).mem π).rank := by
      unfold out at ho
      split_ifs at ho
      exact two_le_rank ho hl
    have hr : (after rule z (.round π x :: ys)).run π = (after rule z ys).run π := by
      rw [State.run, State.run, hm, (out_ext ho).1.joins h2]
    have hi := inv_after (rule := rule) (z := z) (xs := .round π x :: ys) hw
    have l := le_after (rule := rule) (z := z) hx
    have hC := h.few_at (z := z) hx e
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (hi.recorded π (by simp [hm, Member.rank, hl, Step.rank]))
    have hc := coin_true hw hi (hf.of_le hi l) (π := π) (hr ▸ hC) (hm ▸ hc) hD
    rw [hr] at hD hc
    have : coinOfH (after rule z xs) ((after rule z ys).run π) = c := by
      rw [coinOfH, l.record _ _ hD, Option.map_some, Option.getD_some,
        trueTable_stable hi l hf (settled hw hi hC hD), hc]
    simp [move, this, masked, tag]
  | _ => trivial

/-- A run that the shift leaves alone keeps its true values. -/
theorem truth_idle {δ : w.Shift} (h : δ r = 0) : truth (shiftS σ δ) r D = truth σ r D := by
  have : family (shiftS σ δ) r = family σ r := by
    funext i d
    refine family_congr (fun _ => rfl) fun π a => ?_
    have a : σ.run π = r := a
    simp [shiftS, shiftM, a, h]
  unfold truth
  rw [this]

/-- The call does not read P_v(0). -/
def Plain : w.Call → Prop | .tail .. | .testSeed .. | .testTail .. => False | _ => True

section Path
variable (hw : w.Ok N B ε η) (h : Fits (bookAfter rule xs) X ζ) (hf : Fit (after rule z xs))
include hw h hf
theorem after_move (hy : ys <:+ xs) :
    after rule (shiftZ z (move (bookAfter rule xs) (coinOfH (after rule z xs)) X ζ)) ys =
      shiftS (after rule z ys) (move (bookAfter rule xs) (coinOfH (after rule z xs)) X ζ) := by
  have s := h.spares (g := coinOfH (after rule z xs)) hw
  have l := le_after (rule := rule) (z := z) hy
  have e1 : (bookAfter rule ys).exposed ⊆ (bookAfter rule xs).exposed := by simpa only [book_after] using l.exposed
  have e2 : (bookAfter rule ys).exposedTail ⊆ (bookAfter rule xs).exposedTail := by
    simpa only [book_after] using l.exposedTail
  exact after_shift hw h.shape ⟨fun r i a => s.dealer r i (exposedIn_mono e1 a),
    fun r i a => s.holder r i (exposedIn_mono e1 a), fun r i a => s.tail r i (exposedIn_mono e2 a)⟩
    fun x _ hx => h.quiet hw hf (hx.trans hy)
theorem value_move (hy : ys <:+ xs) (hD : (after rule z ys).record r = some D) (v : V) :
    value (shiftS (after rule z ys) (move (bookAfter rule xs) g X ζ)) r D v 0 =
      value (after rule z ys) r D v 0 + ζ r v := by
  by_cases e : ∀ v, ζ r v = 0
  · simp only [value, column, truth_idle (move_of_zero e), e v, add_zero]
  · obtain ⟨v', e⟩ := not_forall.1 e
    have hi := inv_after (rule := rule) (z := z) (xs := ys) hw
    rw [value, column_shift hw hi h.shape (hf.of_le hi (le_after hy)) (settled hw hi (h.few_at hy e) hD),
      value, ← move_origin (b := bookAfter rule xs) (g := g) (X := X) (ζ := ζ) v]
    rfl
theorem coinOf_move : coinOfH (shiftS (after rule z xs) (move (bookAfter rule xs) g X ζ)) =
    coinOfH (after rule z xs) := by
  funext r
  show ((((after rule z xs).record r).map _).getD 0 : p.Coin) = (((after rule z xs).record r).map _).getD 0
  cases hD : (after rule z xs).record r with
  | none => simp only [Option.map_none]
  | some D =>
    simp only [Option.map_some, Option.getD_some]
    by_cases e : ∀ v, ζ r v = 0
    · simp only [trueTable, truth_idle (move_of_zero e)]
    · obtain ⟨v', e⟩ := not_forall.1 e
      have hi := inv_after (rule := rule) (z := z) (xs := xs) hw
      rw [coin_shift hw hi h.shape hf (settled hw hi (h.few_at List.suffix_rfl e) hD)]
      exact add_eq_left.2 (sum_eq_zero fun _ _ => rfl)
theorem rep_move (hn : NoEarly rule z xs) (real : Bool) {x : w.Call} (hx : x :: ys <:+ xs)
    (hval : Plain x) :
    rep rule real (shiftZ z (move (bookAfter rule xs) (coinOfH (after rule z xs)) X ζ)) ys x =
      rep rule real z ys x := by
  by_cases hp : ∃ r j, x = .tailPoint r j
  · obtain ⟨r, j, rfl⟩ := hp
    have hy := (List.suffix_cons _ ys).trans hx
    have hi := inv_after (rule := rule) (z := z) (xs := ys) hw
    unfold rep
    rw [after_move hw h hf hy]
    refine Option.bind_congr fun D hD =>
      if_ctx_congr Iff.rfl (fun hj => congrArg some (funext fun v => ?_)) fun _ => rfl
    by_cases e : ∀ v, ζ r v = 0
    · simp only [column, truth_idle (move_of_zero e)]
    · obtain ⟨v', e⟩ := not_forall.1 e
      rw [column_shift hw hi h.shape (hf.of_le hi (le_after hy)) (settled hw hi (h.few_at hy e) hD)]
      refine (congrArg (_ + ·) ((h.spares hw).tail r j (exposedIn_mono ?_ hj) v)).trans (add_zero _)
      exact book_after (z := z) ▸ (le_after hy).exposedTail
  refine rep_shift hw h.shape (h.spares hw) (fun x _ hx => h.quiet hw hf hx) real hx (fun r v j i κ e hj hk => ?_)
    (by cases x <;> first | exact hval.elim | exact Bool.false_ne_true | exact absurd ⟨_, _, rfl⟩ hp)
  subst e
  refine h.shown hw hj (Shown.mono ((List.suffix_cons _ ys).trans hx) z ?_)
  by_contra a
  exact hn _ _ hx ⟨a, hk⟩
end Path
end Seed.Session.Frame
