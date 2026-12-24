import Glaze.Families.Proof.Top

/-! # Points that name their store, and the choice of party and store -/

noncomputable section

namespace Glaze.Families.Witness

open Common Finset Glaze.Lasting
open scoped Classical ENNReal

section
variable {N : Size} {W X Z : Type} {V : Z → Type} {Y : X → Type}

/-- Points name their store, and a store has no rare value at a point of another store. -/
def named (Γ : Table N W V Y) (store : X → Fin N.R) : Table N W V Y :=
  ⟨Γ.ω, Γ.ν, Γ.μ, fun h r J w x => if store x = r then Γ.rare h r J w x else .ret ∅⟩
/-- Each store reads the set of the store that the point names. -/
def wide (Γ : Table N W V Y) (store : X → Fin N.R) : Table N W V Y :=
  ⟨Γ.ω, Γ.ν, Γ.μ, fun h _ J w x => Γ.rare h (store x) J w x⟩

theorem wide_one (Γ : Table N W V Y) (store : X → Fin N.R) : (wide Γ store).OneSet := fun _ _ _ => rfl
theorem wide_rare {Γ : Table N W V Y} (store : X → Fin N.R) {ε : ℝ} (h : Γ.Rare ε) : (wide Γ store).Rare ε :=
  fun p _ J w x => h p (store x) J w x
theorem named_rare {Γ : Table N W V Y} (store : X → Fin N.R) {ε : ℝ} (h : Γ.Rare ε) : (named Γ store).Rare ε := by
  intro p r J w x
  dsimp only [named]
  split_ifs
  · exact h p r J w x
  · exact ⟨trivial, (MeasureTheory.measure_empty (μ := PMF.toOuterMeasure _)).trans_le zero_le⟩

theorem named_le [∀ z, Countable (V z)] [∀ x, Countable (Y x)] {Γ : Table N W V Y} (store : X → Fin N.R) {ε : ℝ}
    (hΓ : Γ.Rare ε) (A : Player N W V Y) : (named Γ store).chance A ≤ (wide Γ store).chance A := by
  have : ∀ c, Countable (Search.Both V Y c) := fun c => by cases c <;> infer_instance
  rw [Table.chance, Table.chanceWith, Table.chance, Table.chanceWith, ← mean_true, ← mean_true]
  refine (averaged_sum _ _ _ {()} (fun _ => 1) (fun _ => _) _ fun g => ?_).trans_eq (by rw [sum_singleton, one_mul]; rfl)
  rw [sum_singleton, one_mul]
  let B (ρ : W → (x : X) → Prog Z V (Set (Y x))) (w x) := valueAt g (Search.others (Y := Y) (ρ w x))
  have test {ρ : W → (x : X) → Prog Z V (Set (Y x))} (hρ : Search.Game.Ok ⟨Γ.ω, Γ.ν, Γ.μ, ρ⟩ fun _ => .ofReal ε) (w x) (y : Y x) :
      fixed g ((fun B => decide (y ∈ B)) <$> Search.others (ρ w x)) = .pure (decide (y ∈ B ρ w x)) := by
    refine (fixed_bind' g _ _).trans ?_
    rw [fixed_value g (Search.noDraw_others (Y := Y) (hρ w x).1), PMF.pure_bind]; rfl
  rw [mean_draw, mean_draw]
  refine mean_mono _ fun w _ => ?_
  rw [mean_draw, mean_draw]
  refine mean_mono _ fun Δ _ => ?_
  rw [mean_seq, mean_seq]
  refine mean_mono _ fun r _ => ?_
  rw [fixed_anyM g _ _ fun e : (Fin N.R × N.Family) × Record N Y => test (named_rare store hΓ e.2.1 e.1.1 e.1.2) w e.2.2.1 e.2.2.2,
    fixed_anyM g _ _ fun e : (Fin N.R × N.Family) × Record N Y => test (wide_rare store hΓ e.2.1 e.1.1 e.1.2) w e.2.2.1 e.2.2.2]
  refine Common.ind_mono fun ⟨e, he, b⟩ => ⟨e, he, ?_⟩
  dsimp only [B, named, wide] at b ⊢
  split_ifs at b with c
  · rwa [c]
  · exact absurd b (Set.notMem_empty _)

end

/-- The bound for tables whose points name their store, where a record counts only on the store that its point names. It takes
no premise on the empty family. -/
theorem named_bound {N : Size} {W X Z : Type} {V : Z → Type} {Y : X → Type} [∀ z, Countable (V z)]
    [∀ x, Countable (Y x)] (Γ : Table N W V Y) (store : X → Fin N.R)
    (A : Player N W V Y) (l : ℕ) (ε e : ℝ) (hΓ : Γ.Rare ε) (hl : Law.Calls (Move.looks N) A l)
    (hs : Search.Resists (Move.oracle N) A 1 l ε e) : (named Γ store).chance A ≤ .ofReal (N.phi * e) :=
  (named_le store hΓ A).trans (familyClaim N W X Z V Y _ A l ε e (wide_rare store hΓ) (wide_one Γ store) hl hs)

/-- One point whose value is a party and a store. The player asks, records as this party and passes on this store. -/
def picker (N : Size) : Player N Unit (fun _ : Empty => Unit) fun _ : Unit => Fin N.m × Fin N.R :=
  .ask (.ask ()) fun y => .ask (.look y.1 ()) fun _ => .ask (.pass y.1 y.2 ∅) .ret

theorem picker_wins (N : Size) [Nonempty (Fin N.m × Fin N.R)]
    (ρ : Fin N.m → Fin N.R → Set (Fin N.m × Fin N.R)) (hρ : ∀ y : Fin N.m × Fin N.R, y ∈ ρ y.1 y.2) :
    Table.chance ⟨.pure (), fun _ => .pure (), fun _ => unif _, fun h r _ _ _ => .ret (ρ h r)⟩ (picker N) = 1 := by
  rw [Table.chance, Table.chanceWith, ← mean_true]
  refine (mean_bind (.pure ()) _ _).trans ?_
  rw [mean_pure]
  refine (mean_bind (unif (N.Pair → N.Row)) _ _).trans ((mean_congr _ fun Δ _ => ?_).trans (mean_const _ _))
  refine (mean_bind (unif (Fin N.m × Fin N.R)) _ _).trans ((mean_congr _ fun y _ => ?_).trans (mean_const _ _))
  simp [Prog.serve, host, call, Functor.map, Prog.bind, lazy, Search.others, List.anyM, bind, pure, hρ]

theorem picker_calls (N : Size) : Law.Calls (Move.oracle N) (picker N) 1 ∧ Law.Calls (Move.looks N) (picker N) 1 :=
  ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩

/-- Control: rare sets of the empty family that read the store, at 17 of 25 and `2^10` stores. With one call and one record at
the share `1/9216` a player wins for sure, where the bound is under 0.55. -/
theorem one_set_real : let N : Size := ⟨9, 2 ^ 10, 16, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Fin 9 × Fin (2 ^ 10)) (A : _), Γ.Rare (1 / 9216) ∧
      Law.Calls (Move.oracle N) A 1 ∧ Law.Calls (Move.looks N) A 1 ∧ Γ.chance A = 1 ∧ N.phi * ((1 + 1) * (1 / 9216)) < 0.55 := by
  intro N
  refine ⟨⟨.pure (), fun _ => .pure (), fun _ => unif _, fun h r _ _ _ => .ret {(h, r)}⟩, picker N,
    fun h r _ _ _ => ⟨trivial, ?_⟩, (picker_calls N).1, (picker_calls N).2,
    picker_wins N (fun h r => {(h, r)}) fun _ => rfl, by norm_num [Size.phi, theta, N]⟩
  show (unif (Fin 9 × Fin (2 ^ 10))).toOuterMeasure {(h, r)} ≤ _
  rw [PMF.toOuterMeasure_apply_singleton, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

/-- Control: the count of parties is needed. With three parties, one store, no prover, one call and one record at the share
`1/3` a player wins for sure, over the bound `2/3` for one party. -/
theorem parties_needed : let N : Size := ⟨3, 1, 0, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Unit => Fin 3 × Fin 1) (A : _), Γ.Rare (1 / 3) ∧ Γ.OneSet ∧
      Law.Calls (Move.oracle N) A 1 ∧ Law.Calls (Move.looks N) A 1 ∧ Γ.chance A = 1 ∧
      Size.phi ⟨1, 1, 0, 31, 11⟩ * ((1 + 1) * (1 / 3)) = 2 / 3 := by
  intro N
  refine ⟨⟨.pure (), fun _ => .pure (), fun _ => unif _, fun h r _ _ _ => .ret {(h, r)}⟩, picker N,
    fun h r _ _ _ => ⟨trivial, ?_⟩, fun h r r' => by rw [Subsingleton.elim (α := Fin 1) r r'],
    (picker_calls N).1, (picker_calls N).2, picker_wins N (fun h r => {(h, r)}) fun _ => rfl, by norm_num [Size.phi]⟩
  show (unif (Fin 3 × Fin 1)).toOuterMeasure {(h, r)} ≤ _
  rw [PMF.toOuterMeasure_apply_singleton, unif_apply, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

end Glaze.Families.Witness

end
