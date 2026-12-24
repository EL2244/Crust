import Ogive.Statement.Three.Game
/-! # The game of three signers takes, shows and counts what it says

The runs of this folder name zeros for the corrupt party and use small pools. These claims hold on each state. -/
noncomputable section
namespace Ogive.Witness.Moves
open Classical Common Function Three

/-- Deal shows the image of the hidden piece, and the key holds the pieces that the adversary names. -/
def Deals : Prop := ∀ (Γ : Setting) a y rest (σ : State Γ), σ.dealt = false → Checked (update rest Γ.u y) →
  Leaves (fun r => r.1 = some (image a.2 y) ∧ r.2.key = some (update rest Γ.u y)) (answer a (some y) (.deal rest) σ)
/-- On a key, each set gets a pool of up to 4,096 attempts and kits, whatever pools exist, and a toss is taken up to the cap. -/
def Pools : Prop := ∀ (Γ : Setting) a x (σ : State Γ),
  (∀ S m m', σ.key.isSome → Seated .three S → 1 ≤ m → m ≤ m' → m' ≤ 256 → Leaves (·.1.isSome) (answer a x (.pool S (16 * m) (16 * m')) σ)) ∧
  ∀ pid named, ∀ P ∈ σ.making pid, P.tossed = none → σ.attempts + P.J ≤ Γ.Qa → Leaves (·.1.isSome) (answer a x (.toss pid named) σ)
/-- For the groups of the corrupt party the kits hold the masks that the adversary names, and its pieces of verdict bits but in the group that
completes the sums. -/
def Names : Prop := ∀ (Γ : Setting) pid (S : Three.Seats Γ) x n g, Γ.u ∈ S.group g →
  mask pid S x n g = pure (x.mask n g) ∧ (g ≠ last S → piece pid S x n g = pure (x.piece n g))
/-- The reply to List does not read earlier Lists. A message stays new if each list on it lacks the answer of one honest party of its set. -/
def Lists : Prop := ∀ Γ : Setting, (∀ a x i r (σ : State Γ) log,
    Prod.fst <$> answer a x (.list i r) σ = Prod.fst <$> answer a x (.list i r) { σ with log := log }) ∧
  ∀ f (log : List (Entry f Γ)) msg, (∀ e ∈ log, e.r.msg = msg → ∃ l, e.r.S l ≠ Γ.u ∧ ⟨e.r.S l, e.d₁, e.r⟩ ∉ log) → Unopened log msg

theorem deals : Deals := fun Γ a y rest σ h c => by
  simp only [answer, h]
  exact show _ ∧ _ by simp [c]
theorem pools : Pools := fun Γ a x σ => by
  refine ⟨fun S m m' k s b c d => ?_, fun pid named P h t c => ?_⟩
  · simp only [answer]
    rw [if_pos ⟨k, s, by omega, by omega, by omega, by omega, by omega⟩]
    exact fun _ => rfl
  · simp only [answer, Option.mem_def.1 h]
    rw [Option.filter_some, if_pos (by simp [t, c])]
    exact fun _ => rfl
theorem names : Names := fun Γ pid S x n g h => by
  refine ⟨?_, fun e => ?_⟩ <;> simp [mask, piece, loose, Hidden, *]
theorem lists : Lists := fun Γ => by
  refine ⟨fun a x i r σ log => ?_, fun f log msg h => ?_⟩
  · simp only [answer, orElse, need, OptionT.run_bind, OptionT.run_mk, Option.elimM]
    rcases σ.key with _ | s
    · rfl
    show Prod.fst <$> _ <$> (OptionT.run (Three.list _ _ r) >>= _) = Prod.fst <$> _ <$> (OptionT.run (Three.list _ _ r) >>= _)
    generalize OptionT.run (Three.list (σ.keepers i) (PK.of a (vector a.2 s)) r) = p
    induction p with
    | ret y => cases y <;> rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · rintro ⟨e, he, m, all⟩
    obtain ⟨l, u, n⟩ := h e he m
    exact n (all l u)
end Ogive.Witness.Moves
