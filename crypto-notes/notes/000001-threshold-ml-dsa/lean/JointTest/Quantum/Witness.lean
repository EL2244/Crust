import JointTest.Quantum.Proof.Assembled
import JointTest.Witness.Toy
/-! # The premises are met with a query in superposition, where the count of calls is not -/
noncomputable section
namespace JointTest.Quantum.Witness
open Classical Common Common.KeyOnly _root_.Quantum JointTest.Witness
/-- One slot over two inputs, with answers in the group of 256 bytes. -/
abbrev regs : Regs := { X := Fin 2, V := Out, W := Unit, K := 1 }
/-- A player that asks for the key, queries the hash at two strings in equal superposition, and outputs a fixed pair. -/
def player (T : Test) : Player T (Bytes × Sig) :=
  ⟨regs, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun _ => .ask (.inr (.inl ())) fun _ =>
    .layer {0} (fun x => .ask (.inl [x.castLE (by decide)]) .ret) (.ret ([], ⟨[], 0, fun _ => false⟩))⟩
def code (T : Test) : (x : Bytes ⊕ T.Call) → Two (fun _ => Out) T.Reply x → Out | .inl _, o => o | .inr _, _ => 0
/-- Both strings have a nonzero amplitude. The player makes one query and one call of the game in each design, and meets the premise on gains. Its
shadow does not meet the count of one call that the classical claims ask for. -/
def Queries : Prop := (∀ T, (∀ x, (player T).start (x, 0, ()) ≠ 0) ∧ (player T).Usual Sum.isLeft (code T) 1 1 0 ∧
  Gained (player T).shadow (sharp 1 1 0) 1) ∧ ∀ m, ¬ Test.Player.Calls (T := toy) (player _).shadow 1 m
/-- All premises of `Forges` and `Assembled` hold together at the toy, with a key of the standard that no open value shows and this player. The key has
the form that ends in MLWE at the standard's distribution. -/
def AllMet : Prop := ∀ α, 1 < α → let deal := Stock.key.map ((), ·); let known := PMF.pure (); let A := player toy
  Test.Meets { toy with tilted := toy.tilted } good (figures α 1) ∧ (∀ B e c, Fit c → statDist (toy.tilted B e c) (toy.tilted B e c) ≤ 0) ∧
  (deal.toOuterMeasure {_d | True}).toReal * 1 = 1 ∧ Gained A.shadow (sharp 1 1 0) 1 ∧ A.Caps Sum.isLeft 1 1 1 0 ∧
  Sends Sum.isLeft A.shadow 1 ∧ deal.map (fun d => (toy.seen d.1, d.2)) = do let κ ← known; pure (κ, (← Stock.key) + 0)
theorem queries : Queries := by
  refine ⟨fun T => ?_, fun m h => ?_⟩
  · have c : (player T).Usual Sum.isLeft (code T) 1 1 0 := by
      refine ⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨_, rfl, rfl⟩, le_rfl, le_rfl, trivial⟩⟩⟩
      show ∑ z : regs.Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
      have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → Out) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
        rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
    have s : Sends Sum.isLeft (player T).shadow 1 := fun _ =>
      ⟨le_rfl, fun _ => calls_bind_add (a := 0) (b := 0) (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (by simp)) fun _ => trivial⟩
    refine ⟨fun x => ?_, c, (Proof.met T _ 1).1 _ 1 1 0 (usualCaps _ _ _ _ _ _ _ _ _ _ c) s⟩
    have r : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
    simp only [player]
    exact fun e => r ((if_pos (Eq.refl _)).symm.trans e)
  · have one := ((h ()).1.2 (((0, 0), 0) : Public))
    have two (n : ℕ) (e : n = 2) (f : Fin n → Bytes) (k) : ¬ Law.Calls (Q := Bytes ⊕ toy.Call)
        (R := Two (fun _ => Out) toy.Reply) (α := Bytes × Sig) Sum.isLeft
        (each n (fun i => Prog.ask (.inl (f i)) Prog.ret) >>= k) 1 := by
      subst e; exact fun c => absurd (c.2 0).1 (by simp)
    simp only [Attacker.shadow, Tree.shadow, every, bind_map_left] at one
    exact two _ (Fintype.card_fin 2) _ _ one
theorem allMet : AllMet := fun α hα => by
  intro deal known A
  obtain ⟨-, c, g⟩ := queries.1 toy
  refine ⟨toyMeets.1 α hα, fun _ _ _ _ => (statDist_self _).le, ?_, g, usualCaps _ _ _ _ _ _ _ _ _ _ c, g.2, ?_⟩
  · show (deal.toOuterMeasure Set.univ).toReal * 1 = 1
    rw [(PMF.toOuterMeasure_apply_eq_one_iff deal Set.univ).2 (Set.subset_univ _)]; simp
  · refine (PMF.map_comp ..).trans (.trans ?_ (PMF.pure_bind ..).symm)
    simp only [add_zero]; rfl
/-- The two claims apply there, the second down to its last clause. -/
example (N : Test.Counts) (hL : 0 < N.L) (α : ℝ) (hα : 1 < α) := (allMet α hα).elim fun a ⟨b, c, d, e, f, g⟩ =>
  And.intro (Proof.forges toy _ 0 good _ N _ _ 1 _ _ 1 a le_rfl b hL c d)
    ((Proof.assembled toy _ 0 good _ N _ _ 1 _ 1 1 0 1 a le_rfl b hL c e f).2.2.2 (.pure ()) Stock.key (fun _ => 0) g)
end JointTest.Quantum.Witness
