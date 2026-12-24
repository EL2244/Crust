import LargeFew.Proof.Plan
import LargeTables.Proof.Signer.Counts

/-! # Counts of calls around the adversary, and the calls of the forger -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open LargeTables.Signer.Counting (costs_each costs_mapM elim_of price costs_simHost)
variable {p : Profile} {α : Type} {C : Finset p.Helper} {Cs : Finset p.Signer} {Q : ℕ} {c : Bytes ⊕ Ask p → ℕ} {n j a : ℕ}

theorem costs_pick (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a) (k l e i) : Costs c (pick (p := p) k l e i) (a + 34 * j) := by
  have hh (x) : Costs c (hash (p := p) x) j := Costs.call (four x)
  unfold pick
  refine (Costs.call (plus _ _ _)).bind (fun y => Costs.bind (a := j + j) (b := 16 * (j + j)) ?_ (fun mu => Costs.bind (b := 0) (costs_each fun _ => ?_)
    (fun _ => Costs.pure _ 0) le_rfl) (by omega)) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl

theorem costs_step (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a)
    (one : ∀ x, c (.inr x) ≤ n) (hn : 16 * (a + 34 * j) ≤ n) (gate : Prop) (x : Call p) (B : Book p) : Costs c (Book.step C Cs Q gate x B) n := by
  have v (y : Ask p) : Costs c (vault y) n := Costs.call (one y)
  unfold Book.step
  split
  swap
  · split
    · exact Costs.ite trivial (v _).map
    · trivial
  cases x with
  | nonce | kit => exact Costs.ite trivial (v _).map
  | commit => exact Costs.ite (v _).map trivial
  | plus => exact (v _).map
  | list => exact Costs.ite (Costs.ite (Costs.ite (v _).map (v _).map) (v _).map) trivial
  | step l m numbers count said =>
    simp only [Book.act]
    refine elim_of (P := (Costs c · n)) trivial fun o => ?_
    split
    · split_ifs with g
      · refine (costs_mapM (costs_pick four plus _ _ _) _).bind (b := 0) (fun π => Costs.ite trivial trivial) ?_
        rw [List.length_range']
        exact (Nat.mul_le_mul_right _ g.2.2.1).trans hn
      · trivial
    · trivial
  | number m i π =>
    simp only [Book.act]
    exact elim_of (P := (Costs c · n)) trivial fun r => Costs.ite (v _).map trivial
  | ask m =>
    simp only [Book.act]
    exact elim_of (P := (Costs c · n)) trivial fun r => elim_of (P := (Costs c · n)) trivial fun y => Costs.ite (v _).map trivial
  | _ => trivial

theorem costs_around (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a)
    (one : ∀ x, c (.inr x) ≤ n) (hn : 16 * (a + 34 * j) ≤ n) {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) :
    Costs c (around C Cs Q A) (j * h + n * m) := by
  refine Costs.serve ?_ (Costs.two hA.1 hA.2 j n) _
  rintro (x | x) B
  exacts [(Costs.call (four x)).map, (costs_step four plus one hn _ x B).map]

/-- The price of a call of the vault here, in calls below the adapter. -/
def weight (j a n : ℕ) : Bytes ⊕ Ask p → ℕ | .inl _ => j | .inr (.plus ..) => a | .inr _ => n
theorem costs_adapt {c' : Bytes ⊕ LargeTables.Ask p.makers → ℕ} (four : ∀ x, c' (.inl x) ≤ j) (plus : ∀ e l i, c' (.inr (.plus e l i)) ≤ a)
    (one : ∀ x, c' (.inr x) ≤ n) (two : ∀ m l, c' (.inr (.coin m)) + c' (.inr (.complete l)) ≤ n)
    (x : Bytes ⊕ Ask p) (s : Link p) : Costs c' (adapt x s) (weight j a n x) := by
  rcases x with x | x
  · exact (Costs.call (four x)).map
  cases x with
  | plus e l i =>
    simp only [adapt]
    split
    · exact Costs.ite (Costs.map (Costs.call (plus ..))) (Costs.sample _ _).map
    · exact (Costs.sample _ _).map
  | commit => exact Costs.ite (Costs.map (Costs.call (one _))) (Costs.sample _ _).map
  | seed => exact (Costs.sample _ _).map
  | complete l i known =>
    refine (Costs.sample _ 0).bind (b := n) (fun u => elim_of (P := (Costs c' · n)) trivial fun e => ?_) (Nat.zero_add n).le
    exact (Costs.call le_rfl).bind (fun _ => (Costs.call le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) (two _ _)
  | _ => exact Costs.map (Costs.call (one _))

theorem costs_adapted {c' : Bytes ⊕ LargeTables.Ask p.makers → ℕ} (four : ∀ x, c' (.inl x) ≤ j) (plus : ∀ e l i, c' (.inr (.plus e l i)) ≤ a)
    (one : ∀ x, c' (.inr x) ≤ n) (two : ∀ m l, c' (.inr (.coin m)) + c' (.inr (.complete l)) ≤ n)
    (hn : 16 * (a + 34 * j) ≤ n) {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) : Costs c' ((around C Cs Q A).serve adapt {}) (j * h + n * m) :=
  Costs.serve (costs_adapt four plus one two) (costs_around (c := weight j a n) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun x => by cases x <;> simp only [weight] <;> omega) hn hA) _

theorem stepCounts : StepCounts := fun p C Cs Q A h m hA =>
  ⟨costs_iff.1 ((costs_adapted (j := 1) (a := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) le_rfl hA).map.le (by omega)),
  costs_iff.1 ((costs_adapted (j := 0) (a := 1) (n := 16) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => by simp) (fun _ _ => by simp) le_rfl hA).map.le (by omega))⟩
theorem forgerCalls : ForgerCalls := by
  intro p C Cs Q A h m k hA
  have one : Costs price ((around C Cs Q A).serve adapt {}) (1 * h + 544 * m) :=
    costs_adapted (j := 1) (a := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun x => by cases x <;> simp [price]) (fun _ _ => by simp [price]) le_rfl hA
  exact costs_iff.1 ((Costs.serve (costs_simHost k) one.map _).map.le (by omega))

end LargeFew.Ideal
