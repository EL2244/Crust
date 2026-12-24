import Moulin.Proof.Lines.Chain.SetAll
import Moulin.Proof.Lines.Rows.Games
open Common.Hop Shared.Gauss.Core.Anew Moulin.Proof.Chain.SetAt
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.SetAt.Mix
export Moulin.Proof.Lines.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Common (Nothing)
open Shared.Gauss.Core.Anew (Low askLow down look fixed_peek fixed_sample down_askLow)
attribute [local irreducible] least moved first
variable (C : Caps)
def host : (x : Ask) → Pair × State → Low W (x.Reply × Pair × State)
  | .f y, σ => (·, σ) <$> askLow y
  | .opens cls rho, σ =>
    pure (if σ.2.named = none then (some σ.2.T, σ.1, { σ.2 with named := some (cls, rho) }) else (none, σ))
  | .use u, σ => match σ.2.named with
    | some (_, rho) => (fun | some x => (some x.1, σ.1, { σ.2 with tries := x.2 }) | none => (none, σ)) <$>
        tries C σ.1 (kind (number u)).row (σ.2.pk rho) σ.2.T u σ.2.tries
    | none => pure (none, σ)
def kept (σ : Pair × State) : Bool := decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → ∀ k, Good k σ.2.A))
def close (o : Claim) (σ : Pair × State) : Low W Bool := (· && kept σ) <$> (ending o σ.2).via askLow
variable {G : Bytes → Out}
attribute [local irreducible] pickOffset digest
variable (new : Bool) (g : (z : Empty ⊕ Bytes) → Two Nothing (fun _ => Out) z)
theorem host_eq (x : Ask) (σ : Pair × State) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (host C x (proj σ).1) (proj σ).2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (fixed (fun y => g (.inr y)) ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode new) σ.1) x σ.2)).map
        fun r => (r.1, proj r.2) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y =>
    simp only [host, reply, down_map, down_askLow, fixed_map, PMF.pure_map]
    rw [show fixed _ (read set y) = _ from fixed_peek _ set y]
    simp only [PMF.pure_map]; rfl
  | opens cls rho =>
    simp only [host, reply, down_pure, map_pure, fixed_pure, PMF.pure_map]
    cases named <;> rfl
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · simp only [host, reply, proj, down_pure, map_pure, fixed_pure, PMF.pure_map]
    · simp only [host, reply, proj, down_map, code_eq, tries_eq, fixed_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun y => by cases y <;> rfl)
theorem close_eq (o : Claim) (σ : Pair × State) :
    (Shared.Gauss.Core.Anew.down C.opens eCell new g (close o (proj σ).1) (proj σ).2).map Prod.fst =
      fixed (fun y => g (.inr y)) ((· && kept σ) <$> ending o σ.2) := by
  rw [close, down_map, down_via, fixed_map, ← via_ending o σ.2, fixed_read, PMF.map_comp, PMF.map_comp]; rfl
theorem chance_eq (T : Tools) (B : Inner) :
    (Redraw.game Out new C.opens eCell).chance ((layer begin (host C) close).run B) = (core C (mode new) true).chance B := by
  refine chance_proj T proj (fun G => ?_) (host_eq C new) (close_eq C new) B
  refine (PMF.map_bind ..).trans (Eq.trans (congrArg _ (funext fun A => ?_)) (PMF.map_bind ..).symm)
  refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  exact congrArg keyLaw.bind (funext fun s => (PMF.pure_map (fun y : Mat × Pair × State => (y.1, proj y.2)) (A, s, State.start A (image A s))).symm)
end Moulin.Proof.Lines.Chain.SetAt.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Chain.SetAt.Mix
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open Shared.Gauss.Core.Anew (Low askLow asks)
variable (C : Caps)
attribute [local irreducible] opening
theorem host_counts (x : Ask) (σ : Pair × State) (hx : ¬ x.isOra) : ∃ c, Law.Calls asks (host C x σ) c ∧ c ≤ left C σ ∧
    Leaves (fun y => left C y.2 + c ≤ left C σ) (host C x σ) := by
  obtain ⟨s, A, T, named, t, set⟩ := σ
  cases x with
  | f y => exact (hx rfl).elim
  | opens cls rho => exact ⟨0, trivial, Nat.zero_le _, by cases named <;> exact le_rfl⟩
  | use u =>
    rcases named with _ | ⟨cls, rho⟩
    · exact ⟨0, trivial, Nat.zero_le _, le_rfl⟩
    obtain ⟨c, a, b, d⟩ := tries_counts C s (kind (number u)).row ⟨rho, A, high T⟩ T u t
    refine ⟨c, Law.calls_map.2 a, b.trans (Nat.le_add_right ..), leaves_bind d fun y hy => ?_⟩
    cases y <;> simp only [Option.elim] at hy <;> (show _ + 6 + c ≤ _ + 6; dsimp only; omega)
theorem close_counts (o : Claim) (σ : Pair × State) : Law.Calls asks (close o σ) (left C σ) :=
  Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (calls_ending o σ.2) asks_one) (Nat.le_add_left ..))
theorem sets (T : Tools) : Sets := fun C B v bounds => by
  have := near (m := C.opens) (ε := eCell) (new := false) (f := begin) (h := host C) (l := close) T Ask.isOra (left C)
    (34 * C.opens + 6) (by unfold eCell; positivity) (fun x s hx => ?_) (fun y _ => by unfold left; omega) (host_counts C)
    (close_counts C) B v bounds
  · rw [chance_eq C false T, chance_eq C (!false) T] at this; exact this
  · cases x with
    | f y => exact ⟨y, id, rfl⟩
    | opens => cases hx
    | use => cases hx
end Moulin.Proof.Lines.Chain.SetAt.Mix

end
