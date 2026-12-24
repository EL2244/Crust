import OutsideTables.Proof.Plan
import MoulinTables.Proof.Counts

/-! # Counts of calls around the adversary, and the calls of the forger -/
noncomputable section
namespace OutsideTables.Ideal
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff)
open MoulinTables.Counted (costs_each elim_of price costs_simHost)
variable {p : Profile} {α : Type} {C : Finset p.Helper} {Cs : Finset p.Holder} {Q : ℕ} {c : Bytes ⊕ Ask p → ℕ} {n j a b : ℕ}

theorem costs_pick (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a) (k l e i) : Costs c (pick (p := p) k l e i) (a + 34 * j) := by
  have hh (x) : Costs c (hash (p := p) x) j := Costs.call (four x)
  unfold pick
  refine (Costs.call (plus _ _ _)).bind (fun y => Costs.bind (a := j + j) (b := 16 * (j + j)) ?_ (fun mu => Costs.bind (b := 0) (costs_each fun _ => ?_)
    (fun _ => Costs.pure _ 0) le_rfl) (by omega)) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
  · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl

theorem costs_step (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a) (mask : ∀ x κ y, c (.inr (.mask x κ y)) ≤ b)
    (one : ∀ x, c (.inr x) ≤ n) (hn : a + 34 * j + b ≤ n) (gate : Prop) (x : Call p) (B : Book p) : Costs c (Book.step C Cs Q gate x B) n := by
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
  | list => exact Costs.ite (Costs.ite (v _).map trivial) trivial
  | mask l m i =>
    simp only [Book.act]
    refine elim_of (P := (Costs c · n)) trivial fun o => ?_
    split
    · refine Costs.ite ((costs_pick four plus ..).bind (b := b) (fun π => ?_) hn) trivial
      split
      · trivial
      · exact elim_of (P := (Costs c · b)) trivial fun r => Costs.ite (Costs.map (Costs.call (mask ..))) trivial
    · trivial
  | ask m i =>
    simp only [Book.act]
    exact elim_of (P := (Costs c · n)) trivial fun r => elim_of (P := (Costs c · n)) trivial fun y => Costs.ite (v _).map trivial
  | _ => trivial

theorem costs_around (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ e l i, c (.inr (.plus e l i)) ≤ a) (mask : ∀ x κ y, c (.inr (.mask x κ y)) ≤ b)
    (one : ∀ x, c (.inr x) ≤ n) (hn : a + 34 * j + b ≤ n) {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) :
    Costs c (around C Cs Q A) (j * h + n * m) := by
  refine Costs.serve ?_ (Costs.two hA.1 hA.2 j n) _
  rintro (x | x) B
  exacts [(Costs.call (four x)).map, costs_step four plus mask one hn _ x B]

/-- The price of a call of the vault here, in calls below the adapter. -/
def weight (j a b n : ℕ) : Bytes ⊕ Ask p → ℕ | .inl _ => j | .inr (.plus ..) => a | .inr (.mask ..) => b | .inr _ => n
theorem costs_adapt {c' : Bytes ⊕ MoulinTables.Ask p.helpers → ℕ} (four : ∀ x, c' (.inl x) ≤ j) (plus : ∀ e l i, c' (.inr (.plus e l i)) ≤ a)
    (mask : ∀ x κ y, c' (.inr (.mask x κ y)) ≤ b) (one : ∀ x, c' (.inr x) ≤ n) (two : ∀ m l, c' (.inr (.coin m)) + c' (.inr (.complete l)) ≤ n)
    (x : Bytes ⊕ Ask p) (s : Link p) : Costs c' (adapt x s) (weight j a b n x) := by
  rcases x with x | x
  · exact (Costs.call (four x)).map
  cases x with
  | plus e l i =>
    simp only [adapt]
    split
    · exact Costs.ite (Costs.map (Costs.call (plus ..))) (Costs.sample _ _).map
    · exact (Costs.sample _ _).map
  | mask => exact Costs.map (Costs.call (mask ..))
  | complete l D named =>
    refine (Costs.sample _ 0).bind (b := n) (fun u => Costs.ite trivial ?_) (Nat.zero_add n).le
    exact (Costs.call le_rfl).bind (fun _ => (Costs.call le_rfl).bind (fun _ => Costs.pure _ 0) le_rfl) (two _ _)
  | _ => exact Costs.map (Costs.call (one _))

theorem costs_adapted {c' : Bytes ⊕ MoulinTables.Ask p.helpers → ℕ} (four : ∀ x, c' (.inl x) ≤ j) (plus : ∀ e l i, c' (.inr (.plus e l i)) ≤ a)
    (mask : ∀ x κ y, c' (.inr (.mask x κ y)) ≤ b) (one : ∀ x, c' (.inr x) ≤ n) (two : ∀ m l, c' (.inr (.coin m)) + c' (.inr (.complete l)) ≤ n)
    (hn : a + 34 * j + b ≤ n) {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) : Costs c' ((around C Cs Q A).serve adapt {}) (j * h + n * m) :=
  Costs.serve (costs_adapt four plus mask one two) (costs_around (c := weight j a b n) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun x => by cases x <;> simp only [weight] <;> omega) hn hA) _

theorem stepCounts : StepCounts := fun p C Cs Q A h m hA =>
  ⟨costs_iff.1 ((costs_adapted (j := 1) (a := 0) (b := 0) (n := 34) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) le_rfl hA).map.le (by omega)),
  costs_iff.1 ((costs_adapted (j := 0) (a := 1) (b := 1) (n := 2) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => by simp) (fun _ _ => le_rfl) le_rfl hA).map.le (by omega))⟩
theorem forgerCalls : ForgerCalls := by
  intro p C Cs Q A h m k hA
  have one : Costs price ((around C Cs Q A).serve adapt {}) (1 * h + 34 * m) :=
    costs_adapted (j := 1) (a := 0) (b := 0) (n := 34) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun x => by cases x <;> simp [price]) (fun _ _ => by simp [price]) le_rfl hA
  exact costs_iff.1 ((Costs.serve (costs_simHost k) one.map _).map.le (by omega))
/-- Each call of the adversary makes at most one call of `H₊`. -/
theorem plus_calls {A : Adversary p α} {h m : ℕ} (hA : A.Calls h m) :
    Law.Calls (fun | .inr (.plus ..) => true | _ => false) (around C Cs Q A) m :=
  costs_iff.1 ((costs_around (j := 0) (a := 1) (b := 0) (n := 1) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun x => by cases x <;> simp) le_rfl hA).le (by omega))

end OutsideTables.Ideal
