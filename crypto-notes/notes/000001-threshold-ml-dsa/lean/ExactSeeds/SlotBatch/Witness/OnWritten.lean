import ExactSeeds.SlotBatch.Statement.OnWritten
import ExactSeeds.SlotBatch.Proof.Prep.WiredTop
import ExactSeeds.SlotBatch.Witness.GivenJoin
/-! # Key generation and batches on the written programs, among 25 holders on nine slots -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Written
open Classical Finset Common Prep Prep.Design Full
open ExactSeeds.Witness (layouts chain25)
open ExactSeeds.Prep.Sizes (schedule)
open scoped BigOperators

/-- What the program reads: the code, the sortings, the rounds, the counts of lines, and the rule for slots. -/
def plan : Plan 25 := (bare Join.nobody 0).plan (rule Join.nobody 0) most (request false)
variable (κ : Eight) (A : Mat)
theorem plan_eq : (bare κ A).plan (rule κ A) most (request false) = plan := rfl
/-- The design on the written program. -/
@[reducible] def design : Design 25 := (bare κ A).written (rule κ A) most (request false)
theorem times_eq : (design κ A).times = schedule 4 28 := congrArg (schedule 4) (Gates.sortRounds_eq (D := bare κ A) ⟨rfl, rfl, rfl⟩)
theorem thin : (bare κ A).Thin 17 152 11221 := ⟨Prep.Key.Wide.terms_le, by decide, by decide, (by decide : ∀ P, let T := layouts P
  19 * T.block ≤ 152 ∧ 3 * ExactSeeds.Prep.Wiring.spread T + 13 ≤ 152 ∧ (2 * T.size + 24) * ExactSeeds.Prep.Wiring.spread T + 3 * 17 + 106 ≤ 11221)⟩
theorem facts : let W := design κ A
    (∀ x, 1 ≤ W.round x ∧ W.round x ≤ W.times.depth) ∧ W.Computes ∧ Pattern.Keeps (D := W) (Wired.rule (rule κ A) most (request false)) (fun _ x => x.1) ∧
    ∀ s, (#{x : W.Node | x.1 = s} ≤ 1803711 ∧ ∀ r, ∑ x : W.Node with x.1 = s, (W.prods r x).length ≤ 5279619) ∧ (plan.run s).2.length ≤ 1803711 :=
  let ⟨a, b, c, _, d⟩ := Wired.written 25 (bare κ A) (rule κ A) most (request false) 17 152 11221 (narrow κ A)
    ⟨within κ A, (by decide : 1536 * ((layouts .low).slots * 36 / (layouts .low).slots) ≤ 1536 * 36)⟩ (drops κ A) (fun _ _ => ⟨rfl, rfl, rfl⟩) (thin κ A)
  ⟨a.2.2, b, c, fun s => ⟨⟨by convert (d s).1.1.trans (size_le κ A _ s).1 <;> rfl,
    fun r => by convert ((d s).1.2 r).trans (size_le κ A _ s).2 <;> rfl⟩,
    (d s).2.1.trans (size_le κ A _ s).1⟩⟩
theorem retimed : { design κ A with times := schedule 4 28 } = design κ A := by rw [← times_eq κ A]
/-- The written program with its claims. -/
def circuit : Circuit κ A where
  Node := (design κ A).Node
  nodes := (design κ A).nodes
  round := (design κ A).round
  prods := (design κ A).prods
  lin := (design κ A).lin
  opens := (design κ A).opens
  gives := (design κ A).gives
  node x := x.1
  rounds x := ((facts κ A).1 x).imp_right (·.trans_eq (congrArg (·.depth) (times_eq κ A)))
  computes := (congrArg Computes (retimed κ A)).mpr (facts κ A).2.1
  keeps := let k := (facts κ A).2.2.1; ⟨k.nodes, k.opens, k.gives, k.digits⟩
  small s := ⟨by convert ((facts κ A).2.2.2 s).1.1, fun r => by convert ((facts κ A).2.2.2 s).1.2 r⟩
/-- The written programs, with `n` approvers. -/
@[reducible] def given (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ 25) : Given := ⟨circuit, Prep.Key.Wide.keyCircuit, n, lo, hi⟩
theorem written {n lo hi} (lever brief : Bool) : (@Join.Any.setup (given n lo hi) κ lever brief A).Written plan :=
  ⟨bare κ A, rule κ A, most, request false, retimed κ A, plan_eq κ A, drops κ A, fun _ _ => ⟨rfl, rfl, rfl⟩, (·.1), .rfl, fun _ _ h _ => by
    obtain ⟨b, rid, rfl⟩ := @Join.Any.order_eq (given n lo hi) κ lever brief A _ _ h
    rfl⟩

theorem writtenMet : Joined.WrittenMet := fun n lo hi lever brief again => by
  letI := given n lo hi
  refine ⟨Join.Any.profile lever, Prep.Key.Wide.writtenPlan, plan, Join.Any.wide lever, Prep.Key.Wide.gates_le,
    fun s => ((facts Join.nobody 0).2.2.2 s).2, fun expandA C few => ?_⟩
  obtain ⟨κ, h⟩ := Join.Any.met lever brief again expandA C few
  exact ⟨_, _, ⟨⟨_, Join.Any.key_written κ lever brief again expandA rfl, Prep.Key.Wide.plan_eq ..⟩, fun A => written κ A lever brief⟩, h⟩
theorem signsWritten : Joined.SignsWritten := fun n lo hi lever brief => by
  letI := given n lo hi
  exact ⟨Join.Any.profile lever, plan, _, Join.Any.setup Join.nobody lever brief, Join.Any.wide lever,
    fun s => ((facts Join.nobody 0).2.2.2 s).2, Join.Any.runs_met .., fun A =>
    ⟨written _ A lever brief, Join.Any.setup_met .., fun msg =>
      ⟨Join.Any.session Join.nobody lever brief A msg, rfl, Join.Any.session_fits .., Join.Any.signs lever brief A msg⟩⟩⟩
end ExactSeeds.SlotBatch.Witness.Written
