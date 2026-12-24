import Adaptive.Tables.Proof.NamedTop
import Graupel.Moves.Quantum.Proof.SolveTop
import Graupel.Moves.Quantum.Proof.WalkJoin
import Graupel.Moves.Quantum.Proof.WalkUnread
import Graupel.Moves.Quantum.Statement.WeakSolvers
/-! # Across resharing, by weak tests: the named solvers, their counts, and standard problems in the bounds -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Weak.Solve
open Classical Finset Common Common.Hop Graupel.Falls Graupel.Proof Graupel.Adaptive Graupel.Reshare.Moves.Count
open Graupel.Proof.Whole (sided costs_call costs_map costs_elim costs_serve)
open Graupel.Adaptive.After (Drift)
open Adaptive.Tables (Box)
open Adaptive.Tables.Box (queried wsolver namer)
open Quantum (plain_served)
open Steady.Solve (levy cca_seeded)
set_option exponentiation.threshold 600

/-! ## The reductions of the box -/
section
variable {K G α : Type} {RG : G → Type} {M : Box K} [Nonempty K]
  (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (A : M.Player RG α) (e : M.E) (b : Bool) {w : ℝ}
/-- The host of the reductions for e. -/
abbrev hosted := Box.host (G := G) (RG := RG) (G' := G ⊕ M.CT) (R' := Two RG fun _ => Option K) pt (fun b c s => if b = M.dest e then
  .ask (.inl (.inr c)) fun r => .ret (r.getD (Classical.arbitrary K)) else .ret (Box.decaps b c s)) fun y => call (Sum.inl (Sum.inl y))
theorem solvers_meet {c q d h} (hA : A.Meets c (Law.Plain (queried fun _ => true) · 1) q d h) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    (wsolver pt A e b w).Meets (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · 1) q d 0 ∧
      ∀ N, (namer pt A e b N w).Meets (fun _ => false) (Law.Plain (Sum.elim Sum.isLeft fun _ => true) · 1) q d 0 := by
  have ok (f : Prog (M.Call G) (Box.Call.Reply M RG) A.S.V) (s) (u : Law.Plain (queried fun _ => true) f 1) :
      Law.Plain (Sum.elim Sum.isLeft fun _ => true) (Prod.fst <$> f.serve (hosted pt e) s) 1 :=
    plain_served (k := 1) (Adaptive.Tables.host_pointwise _ _ _ fun y _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) u s
  refine ⟨⟨hA.1, fun i z _ => ?_⟩, fun N => ⟨hA.1, fun i z _ => ?_⟩⟩ <;> dsimp only <;> split_ifs
  any_goals trivial
  exacts [Quantum.Weak.caps_wreport _ h0 h1 (hA.2 _) ok _, fun _ _ => Adaptive.Tables.caps_pick _ h0 h1 (hA.2 _) ok _ _]
theorem solvers_ask {c o N} {mark} (m : ∀ y, (mark y).toNat ≤ sided (Sum.elim (fun _ => c) fun _ => o) c y)
    (h : ∀ i, Whole.Costs (levy c o) (A.tree i).skel N) :
    Proof.Solver.Asks (wsolver pt A e b w) mark N ∧ ∀ j, Proof.Solver.Asks (namer pt A e b j w) mark N := by
  have ok (i s) : Law.Calls mark (((A.tree i).skel.serve (hosted pt e) s).bind fun r => .ret r.1) N := by
    refine Law.calls_map.2 ((costs_serve (fun x s => ?_) (h _) _).calls m)
    cases x <;> simp only [Box.host]
    case hash => split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    case «open» => refine costs_elim (costs_map ?_) fun _ => trivial; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    case other => exact costs_map (costs_call _ le_rfl)
    all_goals trivial
  refine ⟨fun i z _ => ?_, fun j i z _ => ?_⟩ <;> dsimp only <;> split_ifs
  any_goals trivial
  exacts [Quantum.Weak.calls_wreport _ (fun a _ => .ret a) _ _ _ _ _ _ (ok ..),
    fun _ _ => Adaptive.Tables.calls_pick _ (fun a _ => .ret a) _ _ _ (ok ..)]
end
open Steady.Solve in
attribute [local irreducible] player wsolver namer Law.Calls Whole.Costs Quantum.Attacker.Meets in
theorem lifted : Lifted := fun S E L kem F σ n B q d h M u cap back e b w h0 h1 => by
  have once (z : Oracles) : Steady.Solve.Once (call (Box.Call.other (Sum.inr z)) : Wider σ n _) := ⟨rfl, one_pos, fun _ => trivial⟩
  obtain ⟨_, _, f⟩ := funded_calls (S := S) F (fun _ _ _ _ _ => True) (fun _ => true) ()
  obtain ⟨_, _, g⟩ := funded_opens (S := S) F (fun _ _ _ _ _ => True) (fun _ => true) ()
  have skel (i) : Law.Calls (isOracle F) (B.tree i).skel h := by
    have : B.Meets (isOracle F) (Law.Plain (isOracle F) · 1) q d h := cap.1
    unfold Quantum.Attacker.Meets at this
    exact (this.2 i).skel
  have one := solvers_meet (M := box L σ n) Box.symbols (probe F σ n back B) e b
    (player_meets back F B _ once (profile_players F S _ _ _ _) cap.1) h0 h1
  have two := solvers_ask (M := box L σ n) (w := w) Box.symbols (probe F σ n back B) e b (mark := fun _ => true) (N := h + 2 ^ 17 * (M + 1))
    (by rintro ((_ | _) | _) <;> rfl) fun i => (player_calls i back F B _ once f
      fun i => (costs_of_two (skel i) (cap.2 i).1).weaken (Steady.Solve.price_le F S) le_rfl).mono (by rw [max_self]; omega)
  have three := solvers_ask (M := box L σ n) (w := w) Box.symbols (probe F σ n back B) e b (mark := onBelow Sum.isRight) (N := 256 * ∑ r, n r)
    (by rintro ((_ | _) | _) <;> rfl) fun i => (player_opens i back F B _ once g
      fun i => (costs_of_many (fun _ => 128 * 1) (cap.2 i).2.1).weaken (price_asked F) le_rfl).mono (by rw [← mul_sum]; omega)
  exact ⟨⟨one.1, two.1, three.1⟩, fun N => ⟨one.2 N, two.2 N, three.2 N⟩⟩

/-! ## The advantages -/
theorem cca_le {Q K : Type} {R : Q → Type} [Fintype K] [Nonempty K] (k : Common.Kem Q R K) (G : Env Q R) (D) : |k.cca G D| ≤ 1 :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 ((G.pr_le_one _).trans (le_add_of_nonneg_right (G.pr_nonneg _))),
    sub_le_iff_le_add.2 ((G.pr_le_one _).trans (le_add_of_nonneg_right (G.pr_nonneg _)))⟩
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (σ : Seeded kem) (n : L.Place → ℕ) (back : Bool)
  (B : QuantumAdversary F S) (e : Slot L n) (b : Bool) (w : ℝ)
theorem tester_eq : Box.wadvantage (M := box L σ n) Box.symbols (Walk.around L kem) (probe F σ n back B) e b w = advTester F σ n back B e b w :=
  cca_seeded σ n _ _
theorem reader_eq (N) : Box.nadvantage (M := box L σ n) Box.symbols (Walk.around L kem) (probe F σ n back B) e b N w =
    advReader F σ n back B e b N w := by
  refine Eq.trans ?_ (cca_seeded σ n _ _)
  have one {G : Type} {RG : G → Type} (p : Fin 1 → Prog G RG Prop) : Walk.Alone (.draw (unif (Fin 1)) p) (p 0) := fun _ _ _ =>
    (mean_bind ..).trans ((congrArg _ (funext fun j => by rw [Subsingleton.elim j 0])).trans (mean_const ..))
  exact (Adaptive.Tables.cca_eq _).trans ((congrArg₂ (· - ·) (Walk.plays_congr _ (fun _ => one _) _)
    (Walk.plays_congr _ (fun _ => one _) _)).trans (Adaptive.Tables.cca_eq _).symm)
theorem names : Names := fun S E L kem F σ n B q h s J => by
  have all {f : Slot L n → ℝ} (a : ∀ e, f e ≤ 1) : ∑ e, f e ≤ slots n :=
    (sum_le_card_nsmul _ _ _ fun e _ => a e).trans_eq (by rw [nsmul_one, card_univ]; exact Walk.card_slots σ n)
  refine ⟨fun a a' => forall_congr' fun back => ?_, fun back => ⟨⟨fun _ _ => ?_, ?_⟩, ?_, ⟨fun _ _ => ⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [Box.Walks, Box.AtCalls, Box.Reads, ← tester_eq, ← reader_eq]
  iterate 3 exact all fun _ => (le_abs_self _).trans (cca_le ..)
  all_goals exact all fun _ => cca_le ..

/-! ## Standard problems in the bounds -/
open Steady.Solve in
attribute [local irreducible] Law.Calls in
theorem boundsWith {x y} (u : x ∈ generatorTerms) (v : y ∈ keyTerms) {D : Drift S} {table Correct} (h : Bounds D table Correct) :
    BoundsWith x y D table Correct := fun E L kem σ F B ε δ γ q d h' M n w s J a a' z e ok f sp c few cap s0 pr => by
  intro A limit
  have rises (rel : Bool) (ε : ℝ) : Weak.limit F D table B rel ε (beside n w s J a a' q d h') (under n w a a' δ γ q d h' M) q d h' M ≤ limit rel ε := by
    obtain ⟨-, m, -, k⟩ := (Steady.Solve.names E L kem F rel).1 S D A
    have asks : Asks ((Solver.generator D F rel).run A ()) (2 ^ 64) := by rw [run_generator]; exact After.asks_blocks rel D _
    have f : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    have x0 : 0 ≤ beside n w s J a a' q d h' := add_nonneg (by positivity) (mul_nonneg zero_le_two (Adaptive.Tables.reach_nonneg s0 ..))
    unfold Weak.limit
    dsimp only
    rw [m, k]
    exact bound_rises (by unfold Adaptive.calls; positivity) x0 (mul_nonneg f ENNReal.toReal_nonneg)
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (Top.key_term v _) f)
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E L kem σ F B ε δ γ q d h' M n w s J a a' z e ok f sp c few cap s0 pr
  exact ⟨a1.trans (rises false ε), a2.trans (rises true ε), a3.trans (rises true ε), a4.trans (rises true ε), a5.trans (rises true (2 * ε))⟩
attribute [local irreducible] After.Dealt.table After.Ideal.table in
theorem fromStandard_of (a : Altered) (b : AfterIdeal) : FromStandard := fun _ u _ v => by
  unfold Altered at a; unfold AfterIdeal at b
  have a' := boundsWith u v a
  have b' := boundsWith u v b
  exact ⟨a', b'⟩
end Graupel.Reshare.Moves.Steady.Weak.Solve
