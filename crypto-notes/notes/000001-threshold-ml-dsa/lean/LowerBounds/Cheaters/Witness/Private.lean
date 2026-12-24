import LowerBounds.Cheaters.Proof.Private
import LowerBounds.Cheaters.Statement.Search
/-! # Controls: durable state, a budget of restarts, and failures that name a spoiler -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common Finset
open scoped ENNReal

/-- One party whose state says whether it was lost, and which reports this to the judge. -/
def reporter : Unit → Code Unit Bool Unit Bool := fun _ => ⟨fun _ _ => none, fun s _ => s, id⟩

/-- The judge that names the party if it reports lost state. -/
def strict (o : Unit → Bool) : PMF (Option Unit) := PMF.pure (if o () then some () else none)

/-- **Control: restarts of honest parties are needed.** If honest parties never restart, this judge spares the honest party
and names the one that wipes its state. -/
theorem durable_names :
    names strict (PMF.pure fun _ => false) 1 reporter () = 0 ∧
    names strict (PMF.pure fun _ => false) 1
      (Function.update reporter () ((reporter ()).feign (fun _ => true) fun _ => True)) () = 1 := by
  constructor <;> simp [names, strict, handed, states, reporter, Code.feign, PMF.pure_apply]

/-- A durable count of past losses, and a flag for a fresh loss. -/
def counter : Unit → Code Unit (ℕ × Bool) Unit ℕ := fun _ =>
  ⟨fun _ _ => none, fun s _ => (s.1 + (if s.2 then 1 else 0), false), fun s => s.1 + (if s.2 then 1 else 0)⟩
/-- A restart raises the flag. -/
def wipeFlag (s : ℕ × Bool) : ℕ × Bool := (s.1, true)
/-- The judge names the party at two losses. -/
def twice (o : Unit → ℕ) : PMF (Option Unit) := PMF.pure (if 2 ≤ o () then some () else none)

/-- **Control: a budget of restarts.** With at most one restart of the honest party, a count of two never frames it, and always
names the cheater. -/
theorem one_restart_convicts :
    (∀ crash : ℕ → (Unit → Option Unit) → Prop, (∃ t₀, ∀ t m, crash t m → t = t₀) →
      (mean (PMF.pure fun _ => ((0, false) : ℕ × Bool)) fun s₀ =>
        twice (fun k => (counter k).hand (restarted counter () wipeFlag crash s₀ 2 k)) (some ())) = 0) ∧
    names twice (PMF.pure fun _ => (0, false)) 2
      (Function.update counter () ((counter ()).feign wipeFlag fun _ => True)) () = 1 := by
  constructor
  · rintro crash ⟨t₀, h⟩
    by_cases h0 : crash 0 (fun _ => none) <;> by_cases h1 : crash 1 (fun _ => none)
    · have := h _ _ h0; have := h _ _ h1; omega
    all_goals simp [restarted, counter, wipeFlag, twice, h0, h1, PMF.pure_apply]
  · simp [names, twice, handed, states, counter, wipeFlag, Code.feign, PMF.pure_apply]

/-- A durable secret bit, and a flag for a loss. -/
def keeper : Unit → Code Unit (Bool × Bool) Unit (Bool × Bool) := fun _ => ⟨fun _ _ => none, fun s _ => s, id⟩
/-- The judge names the party when flag and bit agree. -/
def agree (o : Unit → Bool × Bool) : PMF (Option Unit) := PMF.pure (if (o ()).1 = (o ()).2 then some () else none)
/-- A uniform bit. -/
def bitStart : PMF (Unit → Bool × Bool) := (unif Bool).map fun b _ => (b, false)

/-- **Control: a cue on the party's own state.** The claim fails for it, with one half against one. -/
theorem state_cue_fails :
    (∀ crash : ℕ → (Unit → Option Unit) → Prop, (mean bitStart fun s₀ =>
        agree (fun k => (keeper k).hand (restarted keeper () (fun s => (s.1, true)) crash s₀ 1 k)) (some ())) = 2⁻¹) ∧
    names agree bitStart 1 (fun _ => (⟨fun _ _ => none, fun s _ => if s.1 then (s.1, true) else s, id⟩ :
      Code Unit (Bool × Bool) Unit (Bool × Bool))) () = 1 := by
  constructor
  · intro crash
    by_cases h0 : crash 0 (fun _ => none) <;>
      simp [bitStart, mean_unif, restarted, keeper, agree, h0, PMF.pure_apply]
  · simp [names, bitStart, mean_unif, handed, states, agree, PMF.pure_apply]
    rw [one_add_one_eq_two]; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- A set of `T` parties that misses the known spoilers `K`, if there is one. -/
def avoid (N T : ℕ) (K : Finset (Fin N)) : Finset (Fin N) :=
  if h : ∃ S : Finset (Fin N), S.card = T ∧ Disjoint S K then h.choose else ∅

/-- The search can still be going after `n` more sessions, when each failure names some spoiler of the set that failed. -/
def stillSearching (N T : ℕ) (J : Finset (Fin N)) : ℕ → Finset (Fin N) → Prop
  | 0, _ => True
  | n + 1, K => ∃ s ∈ avoid N T K ∩ J, stillSearching N T J n (insert s K)

theorem avoid_spec {N T : ℕ} {K : Finset (Fin N)} (h : T + K.card ≤ N) :
    (avoid N T K).card = T ∧ Disjoint (avoid N T K) K := by
  have : ∃ S : Finset (Fin N), S.card = T ∧ Disjoint S K := by
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := Kᶜ) (n := T) (by rw [card_compl, Fintype.card_fin]; omega)
    exact ⟨S, hc, disjoint_left.2 fun a ha => mem_compl.1 (hS ha)⟩
  rw [avoid, dif_pos this]
  exact this.choose_spec

/-- **Control: evidence ends the search.** If each failure names a spoiler, whichever one, then sets of `T` that avoid the named
parties reach a clean session within `j + 1` sessions. -/
theorem evidence_ends {N T : ℕ} (J : Finset (Fin N)) (h : T + J.card ≤ N) :
    (∀ K ⊆ J, (avoid N T K).card = T) ∧ ¬ stillSearching N T J (J.card + 1) ∅ := by
  refine ⟨fun K hK => (avoid_spec (by have := card_le_card hK; omega)).1, fun c => ?_⟩
  have : ∀ n (K : Finset (Fin N)), K ⊆ J → stillSearching N T J n K → n + K.card ≤ J.card := fun n => by
    induction n with
    | zero => exact fun K hK _ => by simpa using card_le_card hK
    | succ n ih =>
      rintro K hK ⟨s, hs, c⟩
      have hd := (avoid_spec (T := T) (K := K) (by have := card_le_card hK; omega)).2
      have := ih _ (insert_subset (mem_inter.1 hs).2 hK) c
      rw [card_insert_of_notMem (disjoint_left.1 hd (mem_inter.1 hs).1)] at this
      omega
  have := this _ _ (empty_subset _) c
  omega

end LowerBounds.Cheaters
