import Graupel.Adaptive.Quantum.Proof.Seals
import Graupel.Moves.Proof.NatSeals
import Graupel.Moves.Quantum.Proof.ToolSteady
/-! # Across resharing: openers are drawn late, for a caller with gains -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof Judge
open Common (onBelow)
open Graupel.Falls.Wide.Steady (weigh_cell)
open Graupel.Falls.Wide.Steady.SealHop (weigh_gate)
variable {E : Evaluator} {L : Line} (S : Source) (F : Primitives E) (rel : Bool)

/-- A call in superposition costs one call of the box's oracles or one private call. -/
theorem committed_profile {o : Commit.Call (seals caps engine) → Bool} (h : ∀ z, o (.ora z)) :
    (committed L S F rel).Profile (steady S) o (max · 1) :=
  have below (z k) : Weigh o k (box (L := L) (.ora z)) (max k 1) := Falls.Wide.Steady.weigh_below (h _) (le_max_left ..)
  have cell (z : Table' L) (k) : Weigh o k (table (R := Sealed) z) (max k 1) := weigh_cell (le_max_right ..)
  vault_profile S F rel (fun _ => ⟨fun z => below (.inl z), fun st x _ => below (.inr (st, x)), fun _ _ p => cell (.coin p),
    fun d i κ a s k => weigh_map _ (weigh_map _ (weigh_map _ (weigh_gate (fun z => cell (.gate z) k) s.1 d i κ a))),
    fun z => cell (.place z)⟩) fun z => cell (.deal z)
theorem committed_own (a t : ℕ) {c : Commit.Call (seals caps engine) → Bool} (le : ∀ x, (c x).toNat ≤ sealRate a t x)
    {B : Asker L S E} {m : ℕ} (h : Sends (steady S) B m) :
    (committed L S F rel).Own (steady S) (onBelow c) B (11 * a + (128 * t + 38 * a) * m) :=
  vault_own S F rel (w := Whole.sided (sealRate a t) 0) (by rintro (x | z); exacts [le x, le_rfl]) ⟨a, a, 0, t, 6 * a, 0, 0⟩
    (fun k _ _ _ n => k ≤ n) (fun _ _ _ z => box_pays a t (.ora (.inl z))) (fun _ _ _ z => side_free _ (Table'.deal z))
    (fun κ => sealing_follows a t _ κ) (a := 0) (b := 0) (fun _ _ _ => goes_pure) (fun _ _ _ => goes_pure) (by dsimp only; omega)
    (fun _ => le_rfl) h
set_option exponentiation.threshold 600 in
theorem seals_le : Seals := fun L S _ F rel B _ v m pos gains sends x e parts signs => by
  intro t
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (committed L S F rel).σ := .inl (false, κ, (.start, .start 0 0), .start, .start, fun _ => none)
  have profile := committed_profile (L := L) S F rel (o := Commit.Call.isOra) fun _ => rfl
  have own : (committed L S F rel).Own (steady S) (onBelow Commit.Call.isOra) B (128 * m + 512) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m sends).2.2 _ _ (by omega)
      (committed_own S F rel 1 0 (fun y => by cases y <;> simp [sealRate, Commit.Call.isOra]) sends)
  have tests : Law.Calls Commit.Call.tests ((committed L S F rel).run B ()) (128 * m) := by
    have := Pass.sends_layer (committed_profile S F rel (o := (!Commit.Call.tests ·)) fun _ => rfl)
      (committed_own S F rel 0 1 (fun y => by cases y <;> simp [sealRate, Commit.Call.tests]) sends) ()
    simpa only [Bool.not_not, mul_zero, mul_one, add_zero, zero_add] using this
  have sum : 128 * m + 1 * (128 * m + 512) = t := by simp only [t]; omega
  have near := Commit.bound _ _ _ _ _ _ tests (Pass.bounds_layer s₀ profile own gains)
    ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ ⟨s₀⟩ profile own parts) (pos _ _ 0 _ (by rw [r]; positivity)).2.2.2
    (signs _ _).1 (signs _ _).2
  simp only [Gains.under, max_self, sum] at near
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c] at near
  refine near.mono le_rfl ?_
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have : (t : ℝ) = 2 ^ 8 * (m + 2) := by simp only [t]; push_cast; ring
  rw [this]; push_cast
  linarith
end Graupel.Reshare.Moves.Wide.Steady
