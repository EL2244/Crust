import RobustTables.Proof.Joined.Game.Tower
import RobustTables.Proof.Sworn.Join

/-! # Joined accounts beside the run: the steps joined beside logged signatures -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open RobustTables.Sworn (run_until under_inv law_byFun ind_four)
namespace Joining
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g g' : Fns J C} {ε : ℝ} {N N' : Note J C}

theorem noted_grows (z : J.More C) (v) (N : Note J C) : N ⊆ noted z v N := by
  cases z <;> first | exact List.subset_cons_self .. | exact List.Subset.refl _
theorem clash_mono {D : Type} {f : (z : J.More C) × z.Val → Option D} (h : Clash f N) (m : N ⊆ N') : Clash f N' :=
  let ⟨x, a, y, b, c⟩ := h; ⟨x, m a, y, m b, c⟩
theorem bad_mono {t : PairKeys X} (h : Bad t N) (m : N ⊆ N') : Bad t N' :=
  h.imp (clash_mono · m) (Or.imp (clash_mono · m) fun ⟨l, e, v, a, b⟩ => ⟨l, e, v, m a, b⟩)
theorem inner_stays (t : PairKeys X) (z) (u : Note J C × J.Inside C × Unit) (e : Bad t u.1) : ∀ r ∈ (inner U w Q key g z u).support, Bad t r.2.1 := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases z with z | z | z <;> obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hy
  exacts [e, bad_mono e (noted_grows ..), e]
theorem right_stays (t : PairKeys X) (x) (u : Right J C) (e : Bad t u.2.2.2.1) : ∀ r ∈ (right U w Q key g x u).support, Bad t r.2.2.2.2.1 :=
  under_inv (P := fun u : Log J C × Keys J.Y × Note J C × J.Inside C × Unit => Bad t u.2.2.1)
    (under_inv (P := fun u : Keys J.Y × Note J C × J.Inside C × Unit => Bad t u.2.1) (under_inv (inner_stays t) _) _) _ x u e
/-- Code that calls the hash alone runs alike in both games. -/
theorem fixed_hashing (k : Linked g g') {α : Type} (c : P α) : fixed g (hashing c) = fixed g' (hashing c) := by
  rw [hashing, fixed_via g _ (fun z => low g (.inl (.inl (.inl z)))) (fun _ => rfl) c, fixed_via g' _ (fun z => low g' (.inl (.inl (.inl z)))) (fun _ => rfl) c]
  congr 1
  exact funext fun z => k.base _ (by rintro ⟨l, e | e⟩ <;> cases e)

/-- Under linked functions. -/
theorem fixed_le (core : KeepsCore) (all : ∀ x, Matches U w Q key g g' x) (fine : X.Fine C U.1 ε) (k : Linked g g') {α : Type} (A : J.Player C α) (test : X.Test α) :
    mean (fixed g (realRun U w Q key A test)) ind ≤ mean (fixed g' (simRun U w Q key A test)) fun r => ind (r.1 ∨ Bad (keysIn g') r.2) := by
  rw [After.mean_fixed, After.mean_fixed, realRun, simRun, mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, Knitting.core,
    mean_lawWith_sample_seq]
  refine mean_mono _ fun b hb => ?_
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  simp only [mean_lawWith_seq, lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map, fixed_hashing k]
  have := run_until (B := fun u : Right J C => Bad (keysIn g') u.2.2.2.1) (right_stays _) all A
    (s := ((first J C, fun _ _ => none, {}), .start, ⟨v, [], ∅⟩, ())) (t := ((({}, ∅, False), {}), .start, ⟨v, [], ∅⟩, [], first J C, ()))
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, by simp [first]⟩, rfl, rfl⟩, (core p X J C U w Q ε key _ fine).1, id, nofun, nofun, fun _ _ e => (e rfl).elim, nofun⟩
  refine (this _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro r r' (c | ⟨c, d⟩)
  · exact (mean_ind_le_one _ _).trans (by simp [c])
  · rw [c, d.state]
    exact mean_mono _ fun t _ => ind_mono fun e => .inl (e.resolve_left d.books.fair)
end Joining
open Joining

theorem logs_of (real : Real) (feigned : Feigned) (early : Early) (tables : Tables) (clashes : Clashes) (guesses : Guesses) (core : KeepsCore)
    (a₁ : OnMove) (a₂ : OnSmall) (a₃ : OnProve) (a₄ : OnAnswer) (a₅ : OnSign) (a₆ : OnPoint) : Logs := by
  intro p X J _ _ C U Q ε η ν key α A test h h' m fine ok calls
  have all (w : Hid J C) (g g') (k : Linked g g') (x : Bytes ⊕ J.Deed C) : Matches U w Q key g g' x := by
    rcases x with z | x
    · exact a₁ p X J C U w Q ε key g g' _ fine ok k (.inl ⟨z, rfl⟩)
    cases x with
    | move y => exact a₁ p X J C U w Q ε key g g' _ fine ok k (.inr ⟨y, rfl⟩)
    | prove => exact a₃ p X J C U w Q ε key g g' _ fine ok k ⟨_, _, rfl⟩
    | answer => exact a₄ p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, rfl⟩
    | sign => exact a₅ p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, _, _, rfl⟩
    | point => exact a₆ p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, _, _, _, _, _, rfl⟩
    | _ => exact a₂ p X J C U w Q ε key g g' _ fine ok k (by simp)
  have one (w : Hid J C) : drawn (η, ν) (realRun U w Q key A test) True ≤ mean (drawn (η, ν) (Prod.fst <$> simRun U w Q key A test)) ind + slack J h' m := by
    have back (φ : Prop × Note J C → ℝ≥0∞) : (mean (unif (PairKeys X)) fun t => mean (drawn (η, ν) ((simRun U w Q key A test).via (plant t))) φ) =
        mean (drawn (η, ν) (simRun U w Q key A test)) φ := by rw [early p X J C (η, ν) _ (simRun U w Q key A test), mean_bind]
    obtain ⟨d₁, d₂⟩ := clashes p X J C U w Q (η, ν) key α A test h h' m calls
    rw [← mean_ind_true]
    refine (tables p X J C (η, ν) _ _ _ (simRun U w Q key A test) _ (fun t r => ind (r.1 ∨ Bad t r.2))
      fun g g' k => fixed_le core (all w g g' k) fine k _ test).trans ?_
    calc _ ≤ mean (unif (PairKeys X)) fun t => mean (drawn (η, ν) ((simRun U w Q key A test).via (plant t))) fun r =>
          ind r.1 + (ind (Guess t r.2) + ind (Clash digestOf r.2) + ind (Clash summaryOf r.2)) :=
        mean_mono _ fun t _ => mean_mono _ fun r _ => ind_four ..
      _ ≤ _ := by
        simp only [mean_add, back]
        refine add_le_add (le_of_eq ?_) (add_le_add (add_le_add (guesses p X J C U w Q (η, ν) key α A test h h' m calls) d₁) d₂)
        rw [drawn, drawn, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, mean_map, mean_map, mean_map]
  refine (real p X J C U Q (η, ν) key α A test ok).trans ?_
  rw [← feigned p X J C U Q (η, ν), ← mean_ind_true, mean_bind, ← mean_add_const]
  refine mean_mono _ fun w₁ _ => ?_
  rw [mean_bind, ← mean_add_const]
  exact mean_mono _ fun w₂ _ => one (w₁, w₂)

end RobustTables.Knitting
