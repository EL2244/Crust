import RobustTools.Proof.FormsNamed
import SeedEngine.Witness.Chain
/-! # Accounts under hashed coins: the values must stand before the coins

In the game for soundness the points of the prover are those that the program names with its first call on a statement. If a later
call may replace them, a program reads the weights first, and then names points on which two false rows cancel. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Checks
open SeedEngine (Hashing residues)
open SeedEngine.Proof.Chain
open scoped ENNReal

namespace Late
variable {Name Val Dg Str : Type} (Coins : Type)
/-- The game keeps the values of the last call on each name. -/
def keep : (z : Named.Ask Name Val Dg Str) → (Name → Option Val) →
    Prog (Hashing Name Dg Str) (Hashing.Ans Coins) (z.Ans Coins × (Name → Option Val))
  | .name x v, s => (·, update s x (some v)) <$> call (Hashing.name x)
  | .step r g e, s => (·, s) <$> call (Hashing.step r g e)
/-- The game of `Named.cheats` on these values. -/
def cheats (Wins : Name → Val → Dg → List (Str × Coins) → Prop) (A : Prog (Named.Ask Name Val Dg Str) (Named.Ask.Ans Coins) (Name × List Str)) :
    Prog (Hashing Name Dg Str) (Hashing.Ans Coins) Prop := do
  let (y, s) ← A.serve (keep Coins) fun _ => none
  let g : Dg ← call (Hashing.name y.1)
  let t ← Hashing.walk Coins y.2 g []
  pure (∃ v, s y.1 = some v ∧ Wins y.1 v g t)

variable {Coins}
/-- The program reads the coins of the first reply, and then names its values again. -/
def late (x : Name) (v : Val) (e e' : Str) (fit : Coins → Val) : Prog (Named.Ask Name Val Dg Str) (Named.Ask.Ans Coins) (Name × List Str) :=
  .ask (.name x v) fun g => .ask (.step 1 g e) fun a => .ask (.name x (fit a.2)) fun _ => .ret (x, [e, e'])

theorem late_run [Fintype Dg] [Nonempty Dg] [Fintype Coins] [Nonempty Coins] {Wins : Name → Val → Dg → List (Str × Coins) → Prop}
    {x : Name} (v : Val) {e e' : Str} {fit : Coins → Val} (h : ∀ g a a', Wins x (fit a) g [(e, a), (e', a')]) :
    (cheats Coins Wins (late x v e e' fit)).Calls (fun _ => true) 6 ∧
      (Hashing.oracle Coins).law (cheats Coins Wins (late x v e e' fit)) True = 1 := by
  refine ⟨⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩⟩⟩,
    law_eq_one _ _ fun f b hb => ?_⟩
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb
  exact ⟨fit (f (.step 1 (f (.name x)) e)).2, by simp only [update_self], h _ _ _⟩

local instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
/-- One ring, the residues modulo 8380417, with hands of two points and two rows. -/
abbrev checks : Checks where
  Rg := Unit
  K _ := ZMod 8380417
  η _ := ZMod 8380417 × ZMod 8380417
  A _ := Fin 2
  B _ := Unit
  forms _ := ⊤
  node _ := Nat.cast
  pair _ p := (if p = 0 then 0 else 1, ())
  cap := 2

theorem checks_ok : checks.Ok := fun _ => ⟨trivial, SeedEngine.Witness.numbers_are_nodes, fun p hp q hq e => by
  have hp : p < 2 := hp
  have hq : q < 2 := hq
  interval_cases p <;> interval_cases q <;> simp_all⟩

/-- The statement that both points are zero. -/
def both : checks.Statement := fun _ => ⟨[], 0, [⟨[], (·.1.1)⟩, ⟨[], (·.1.2)⟩], []⟩
/-- Points on which the rows cancel under the weights `a` and `b`, and which are not both zero. -/
def cancel (a b : ZMod 8380417) : checks.Hand := fun _ => (if a = 0 ∧ b = 0 then (1, 0) else (b, -a), 0)
/-- The weights of the two rows. -/
def fitted (a : checks.Coins) : checks.Hand := cancel ((a ()).1.1 0 * (a ()).1.2 ()) ((a ()).1.1 1 * (a ()).1.2 ())

theorem fooled (a a' : checks.Coins) : Fooled both [(0, a), (0, a')] (fitted a) := by
  have plain : (both ()).Plain := rfl
  refine ⟨fun _ => ⟨le_rfl, by rw [if_pos plain]; rfl⟩, by simp [depth, both], (), fun h => ?_, ?_⟩
  · have h₁ := h (⟨[], (·.1.1)⟩, 0) (by simp [Claim.all, both])
    have h₂ := h (⟨[], (·.1.2)⟩, 1) (by simp [Claim.all, both])
    simp only [Quad.eval, List.map_nil, List.sum_nil, zero_add, Claim.wires, fitted, cancel] at h₁ h₂
    split_ifs at h₁ h₂ with k
    · exact one_ne_zero h₁
    · exact k ⟨neg_eq_zero.1 h₂, h₁⟩
  · rw [delta, if_pos plain]
    simp only [both, List.length_nil, folded, Claim.start, Claim.all, List.mapIdx_nil, List.nil_append, List.zipIdx_cons,
      List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Checks.omega, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Claim.wires, fitted, cancel, zero_add, one_ne_zero, if_true, if_false]
    split_ifs with k
    · rw [k.1, k.2]; ring
    · ring

theorem perCall_eq : checks.perCall = 14 / 8380417 := by
  have k : residues (ZMod 8380417) = 8380417 :=
    (Nat.card_congr (Equiv.ofBijective _ ⟨(IsLocalRing.residue _).injective, IsLocalRing.residue_surjective⟩)).symm.trans (Nat.card_zmod _)
  rw [perCall, Fintype.sum_unique, k, Nat.cast_ofNat]
end Late

/-- The claim on accounts under hashed coins, for a game that keeps the values of the last call on a name. -/
def AccountsSoundLate : Prop := ∀ (G : Checks) (Name Dg : Type) [Fintype Dg] [Nonempty Dg] (claim : Name → G.Statement), G.Ok →
  ∀ (A : Prog (Named.Ask Name (Dg → G.Hand) Dg G.Part) (Named.Ask.Ans G.Coins) (Name × List G.Part)) (Q : ℕ),
    let game := Late.cheats G.Coins (fun x v g t => Fooled (claim x) t (v g)) A
    game.Calls (fun _ => true) Q → (Hashing.oracle _).law game True ≤ Q * G.perCall + 2 * Q ^ 2 / Fintype.card Dg

/-- **The game is won if values may follow the coins.** A program with six calls in all gets `Δ(j) = 0` on a false row with chance one. -/
theorem late_wins : ∃ A, (Late.cheats _ (fun (_ : Unit) (v : Fin 256 → Late.checks.Hand) g t => Fooled Late.both t (v g)) A).Calls
    (fun _ => true) 6 ∧ (Hashing.oracle _).law (Late.cheats _ (fun _ v g t => Fooled Late.both t (v g)) A) True = 1 :=
  ⟨_, Late.late_run (x := ()) 0 (fit := fun a _ => Late.fitted a) fun _ a a' => Late.fooled a a'⟩

/-- **Control.** The bound on accounts fails if a later call on a name may replace the points of the prover. -/
theorem not_accountsSoundLate : ¬ AccountsSoundLate := fun h => by
  obtain ⟨A, calls, wins⟩ := late_wins
  have le : (1 : ℝ≥0∞) ≤ (6 : ℕ) * Late.checks.perCall + 2 * (6 : ℕ) ^ 2 / Fintype.card (Fin 256) := by
    rw [← wins]
    convert h Late.checks Unit (Fin 256) (fun _ => Late.both) Late.checks_ok A 6 calls
  rw [Late.perCall_eq, Fintype.card_fin] at le
  refine absurd le (not_le.2 ?_)
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top, ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- **The game on values of the first call can be played and won.** Under some function in place of the hash, some program gets `Δ(j) = 0`
on a false row. -/
theorem named_won : ∃ (A : Prog _ _ (Unit × List Late.checks.Part)) (f : (z : Hashing Unit (Fin 256) Late.checks.Part) → Hashing.Ans _ z),
    fixed f (Named.cheats _ (fun _ (v : Fin 256 → Late.checks.Hand) g t => Fooled Late.both t (v g)) A) = .pure True :=
  ⟨.ask (.name () fun _ => Late.fitted 0) fun _ => .ret ((), [0, 0]), fun | .name _ => 0 | .step .. => (0, 0),
    congrArg PMF.pure (eq_true ⟨fun _ => Late.fitted 0, by simp, Late.fooled 0 0⟩)⟩
end RobustTools.Witness
