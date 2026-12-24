import Aggregate.Counted.Statement.Planted
/-! A control: the caps of the counted claims admit a corruption and count it, and its answer reaches the player. -/
noncomputable section
namespace Aggregate.Planted.Witness
open Classical Common Cost Form
open Cost.Data (code)

/-- A player that corrupts key 1 and puts out `y` of the secret key. -/
def seizing (X : Setting) (y : X.Γ.SK → X.Y) : Player X 2 := fun _ => .ask (.inl (.inl (.inr (.inl 1)))) fun sk => .ret (y sk)
/-- With outputs of at most `o` bits it meets some caps with one move to honest parties and no request, and fails all caps with no such move. As a
reader it makes the same move and hands in what `y` gives. -/
def Seized : Prop := ∀ (X : Setting) (y : X.Γ.SK → X.Y) o, (∀ sk, (code (y sk)).size ≤ o) →
  (∃ t, Capped (seizing X y) ⟨1, 0, 0, 0, t, o, 0, 0⟩) ∧ (∀ k r n t g m, ¬ Capped (seizing X y) ⟨0, k, r, n, t, o, g, m⟩) ∧
  ∀ pk s, reader (seizing X y) pk s = .ask (.inl (.inl (.corrupt 1))) fun sk => .ret (X.said (y sk))
theorem seized : Seized := fun X y o h => by
  obtain ⟨pk⟩ := X.somePk; obtain ⟨s⟩ := X.F.inhabited
  exact ⟨⟨(code (.inl (.inl (.inr (.inl 1))) : Move X 2)).size, fun _ => ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.one_mul _).le, fun _ => trivial⟩, h, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    ⟨le_rfl, fun _ => trivial⟩, ⟨(Nat.zero_mul _).le, fun _ => trivial⟩⟩⟩,
    fun _ _ _ _ _ _ c => Nat.not_succ_le_zero 0 (c (fun _ => pk, s)).1.1, fun _ _ => rfl⟩
end Aggregate.Planted.Witness
