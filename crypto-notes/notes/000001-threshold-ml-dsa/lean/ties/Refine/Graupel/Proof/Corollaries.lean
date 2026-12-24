import Refine.Graupel.Statement.Corollaries
import Refine.Graupel.Proof.Unforgeable
import Common.LowBits.Main
/-! # The bounds with two terms replaced, on the crate's calls -/
noncomputable section
namespace Refine.Graupel
open Common Common.Threshold _root_.Graupel Finset MeasureTheory

theorem unforgeableWith_of (h : Carried) {x y} (k : _root_.Graupel.UnforgeableWith x y) : UnforgeableWith x y := by
  intro D moment C ε A qH M hC hε hE hA B
  obtain ⟨h1, h2, h3, h4, h5⟩ := h D moment C A
  have : IsProbabilityMeasure tables := by unfold tables; infer_instance
  refine ⟨_, ?_, h1, h3.le.trans (k moment D.E D.F D.T D.N C ε B qH M D.sizes.2.1 D.sizes.2.2 hC hε hE fun v =>
    ⟨(h4 qH (fun v => (hA v).1) v).law, (h5 M (fun v => (hA v).2) v).law⟩)⟩
  refine Integrable.of_bound h2.aestronglyMeasurable 1 (.of_forall fun O => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
theorem corollaries_of (h : Carried) : Corollaries :=
  ⟨fun _ _ => unforgeableWith_of h, unforgeableWith_of h from_lattices, unforgeableWith_of h from_lwe,
    unforgeableWith_of h from_lwe_and_lattices, fun L pre S a b => ⟨unforgeableWith_of h (from_stock L pre S a b),
      unforgeableWith_of h (Top.unforgeableWith Top.generator_le fun B => Ending.toStock B L pre S a b)⟩⟩

namespace Counts
variable {Q α β : Type} {R : Q → Type} {o : Q → Bool}
theorem law_seq {p : Prog Q R α} {f : α → Prog Q R β} {n : ℕ} (h' : ∀ a, Law.Calls o (f a) n) :
    ∀ {m}, p.Calls o m → Law.Calls o (p >>= f) (n + m) := by
  induction p with
  | ret a => exact fun _ => Law.calls_mono (h' a) (by omega)
  | draw l k ih => exact fun h b _ => ih b (h b)
  | ask x k ih => exact fun h => ⟨h.1.trans (by omega), fun r => Law.calls_mono (ih r (h.2 r)) (by have := h.1; omega)⟩
theorem silent_left (p : World.rom.Prog α) : ∀ {n}, Law.Calls (fun _ => true) p n → Law.Calls Sum.isLeft
    (p.via fun y => call (R := Two World.rom.R fun _ => Option Sig) (Sum.inl y) : LowBits.Asker .rom α) n := by
  induction p with
  | ret => exact fun _ => trivial
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem silent_right (p : World.rom.Prog α) :
    (p.via fun y => call (R := Two World.rom.R fun _ => Option Sig) (Sum.inl y) : LowBits.Asker .rom α).Calls Sum.isRight 0 := by
  induction p with
  | ret => trivial
  | draw p k ih => exact fun b => ih b
  | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩
theorem probe_hashes (pre : Bytes) (k) : (LowBits.probe .rom pre k).Calls Sum.isLeft 1 := by
  unfold LowBits.probe
  refine LowBits.calls_bind (m := 0) (n := 1) (by exact fun _ => trivial) fun m =>
    LowBits.calls_bind (m := 0) (n := 1) (by exact ⟨le_rfl, fun _ => trivial⟩) fun answer => ?_
  cases answer with
  | none => trivial
  | some s => exact LowBits.calls_bind (m := 1) (n := 0) (LowBits.calls_left (Prog.Calls.call_one _)) fun _ => trivial
theorem stock (pre : Bytes) (S : LowBits.Solver) (B : Ladder.KeyOnly .rom) {n : ℕ} (h : ∀ k, Asks (B k) n) (k) :
    Law.Calls Sum.isLeft (stockForger pre S B k) (n + 2 ^ 38) ∧ Law.Calls Sum.isRight (stockForger pre S B k) (2 ^ 38) :=
  ⟨law_seq (fun _ => silent_left _ (h _)) (LowBits.calls_each (probe_hashes pre k)),
    Nat.zero_add (2 ^ 38) ▸ (LowBits.Main.asks .rom pre S _ _ 0 (fun k => silent_right (B k)) k).law⟩
end Counts

attribute [local irreducible] Law.Calls
theorem forger_asks {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (B : Adversary F T N) (qH M : ℕ)
    (b : Bounded F T N B qH M) (moment : Moment) (k) : Asks ((forging F T N C moment).run B k) (qH + 2 ^ 23 * (M + 2)) := by
  cases moment
  · show Asks ((Solver.forger F T N C).run B k) _
    rw [Solver.run_forger]; exact (costs E F T N C B qH M b).2.2.2.2.2 k
  · show Asks ((LastMessage.Solver.forger F T N C).run B k) _
    rw [LastMessage.Solver.run_forger]; exact (costs_at_last_message E F T N C B qH M b).2.2.2.2.2 k
theorem counts_of (h : Carried) : Counts := by
  intro D moment C A qH M hA
  obtain ⟨-, -, -, h4, h5⟩ := h D moment C A
  have b : Bounded D.F D.T D.N (D.relay A) qH M := fun v =>
    ⟨(h4 qH (fun v => (hA v).1) v).law, (h5 M (fun v => (hA v).2) v).law⟩
  obtain ⟨c1, c2, -⟩ := standard_solvers.2.2.1 moment D.E D.F D.T D.N C _ qH M b
  exact ⟨c1, c2, fun pre S => Counts.stock pre S _ (forger_asks _ _ _ C _ qH M b moment)⟩
end Refine.Graupel
