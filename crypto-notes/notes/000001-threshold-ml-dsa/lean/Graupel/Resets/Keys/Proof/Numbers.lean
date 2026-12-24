import Graupel.Adaptive.Keys.Proof.All
import Graupel.Resets.Keys.Proof.Plan
import Graupel.Resets.Keys.Statement.Costs
import Graupel.Resets.Proof.NumJoin
/-! # Graupel under copies, after influenced keys: the hops add up, the counts, and the composed layers -/
noncomputable section
namespace Graupel.Resets.After
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Adaptive.After (Paid toCore toInner toStatic toBlocks toLock)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {A : Adversary S E} {q M : ℕ}

/-- The weight of the calls that reach the ideal signer. -/
theorem central_costs (h1 : Fronted) (h2 : Imitated) (h3 : Paid) (b : Bounded A q M) (d s g i) :
    Proof.Whole.Costs (rate (Signer.Call.rate d s g) g) (central F T N C A i)
      (3 * d + (d * (q + 3) + (40 * d + 3 * (35 * d + g)) * (2 ^ 13 * M) + (3 * d + 128 * (35 * d + g)) + 0)) :=
  let c := h1 S E F T N C A q M b
  Signer.costs_run (h3 S E T d s g) (h2 S E F T N C _ _ _ d s _ c.1 c.2) i
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs Leaves Adaptive.After.Rare in
theorem limited (h : Hops) {D : Drift S} {table} (pos : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool) {ε : ℝ}
    (l : T ≤ N) (l' : N ≤ 128) (t : #C < T) (e0 : 0 ≤ ε) (right : Right S E ε) (b : Bounded A q M) :
    forge S F T N C (rule F C rel) A ≤ limit F T N C A D table rel ε q M := by
  obtain ⟨c1, c2⟩ := h.fronted S E F T N C A q M b
  have all (i) : Law.Calls (fun _ => true) ((front S F T N C).run A i) (1 * (q + 3) + 1 * (2 ^ 13 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs (F := F) (T := T) (N := N) (C := C) h.fronted h.imitated h.paid b 1 1 1 i).calls (c := fun _ => true)
    (by rintro ((x | _) | _); exacts [Signer.le_rate x, le_rfl, le_rfl])
  have one' : 1 ≤ T := by omega
  have m0 := h.outer S E F T N C A q M t l l' b rel
  have m1 := h.mirrors S E F T N C A rel t l l'
  have m1' := h.entered S E F T N C rel ((front S F T N C).run A) t l l'
  have m2 := h.gates S E F T N C rel _ t l l' _ _ c1 c2
  have m3 := h.seals S E F T N C rel _ t l l' _ _ c1 c2
  have m4 := h.waits S E F T N C rel ((front S F T N C).run A) t l l'
  have m5 := h.tosses S E F T N C rel _ t l l' _ all
  have m6 := h.pads S E F T N C rel ((front S F T N C).run A) t l l'
  have m7 := h.joins S E F T N C rel ((front S F T N C).run A) t l l'
  have m8 := h.smudged S E T (ε + 1 / 2 ^ 193) rel ((imitate S F T N C).run ((front S F T N C).run A)) one' (l.trans l') (by positivity)
    (h.ranged S E T ε one' (l.trans l') e0 right)
  have m9 := chain rel (central F T N C A) _ low (h.hinted S E F T N C A)
  have one : forge S F T N C (rule F C rel) A ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one ..)
  have core : 0 ≤ (if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D (central F T N C A) :=
    mul_nonneg (by split_ifs <;> positivity) ENNReal.toReal_nonneg
  refine numbers (out := advPrf F T N C A rel + advCollision F T N C A) one (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) e0
    (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) core
    (Hop.chance_nonneg (sign S rel) (central F T N C A))
    (Nat.cast_nonneg q) (Nat.cast_nonneg M) rfl rfl rfl rfl rfl rfl (fun top => (m9 ?_).trans_eq ?_) ?_
  · have : ((3 * 1 + (1 * (q + 3) + (40 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 13 * M) + (3 * 1 + 128 * (35 * 1 + 1)) + 0) : ℕ) : ℝ) ≤ 2 ^ 256 := by
      push_cast; linarith
    exact_mod_cast this
  · push_cast; congr 5; ring
  · beta_reduce at m1' m4 m6 m7
    dsimp only at m0 m3
    push_cast at m2 m3 m5
    unfold central
    linarith
theorem joined : Joined := fun h S D table pos chain E F T N C A ε q M l l' t e r b => by
  have a := limited (F := F) h pos chain false l l' t e r b
  have c : forge S F T N C (passed F C Tamper.Release.Opens) A ≤ _ := limited (F := F) h pos chain true l l' t e r b
  refine ⟨a, (h.later S E F T N C A _ _ ?_).trans c, (h.later S E F T N C A _ _ ?_).trans c, c, (h.cleared S E F T N C A ε e r).trans ?_⟩
  · rintro κ w m ⟨y, z, u, v, all⟩
    exact ⟨y, z, u, v, fun j l => let ⟨p, i, k, n, f⟩ := all j l; ⟨p, i, k, n, f.1⟩⟩
  · rintro κ w m ⟨y, z, u, v, all⟩
    refine ⟨y, z, u, v, fun j l => ?_⟩
    obtain ⟨p, i, k, n, f, ev, a1, a2, a3, t', rid, view, live, x, w', l', b1, b2, b3, -, b5⟩ := all j l
    exact ⟨p, i, k, n, f, ev, a1, a2, a3, t', rid, view, live, x, w', l', b1, b2, b3, trivial, b5⟩
  · unfold limit bound at *
    linarith

namespace Solver
variable (D : Drift S) (F T N C A) (rel : Bool)
theorem run_central : (central S F T N C).run A = After.central F T N C A := (composes ..).trans (congrArg _ (composes ..))
theorem run_tableless : (tableless D F T N C).run A = Adaptive.After.tableless D (After.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_central F T N C A))
theorem run_fresh : (freshBlocks D F T N C).run A = Adaptive.After.freshBlocks D (After.central F T N C A) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A D))
theorem run_generator : (generator D F T N C rel).run A = (toBlocks rel D).run (Adaptive.After.tableless D (After.central F T N C A)) :=
  (composes ..).trans (congrArg _ (run_tableless F T N C A D))
theorem run_lock (m) : (lock D F T N C rel m).run A = (Adaptive.Centre.reduction (Sign.setup caps engine) m).run
    ((toLock rel D).run (Adaptive.After.freshBlocks D (After.central F T N C A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A D))))
theorem run_forger : (forger D F T N C rel).run A =
    (Adaptive.After.toForger rel D).run ((toStatic D).run (Adaptive.After.freshBlocks D (After.central F T N C A))) :=
  (composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (run_fresh F T N C A D))))
theorem run_table {Q : Type} {R : Q → Type} (L : Common.Layer _ (Adaptive.After.Signing S) _ Unit R Bool) :
    ((central S F T N C).comp L).run A = L.run (After.central F T N C A) := (composes ..).trans (congrArg _ (run_central F T N C A))
set_option exponentiation.threshold 500 in
theorem names : Names := fun _ F T N C rel => by
  refine ⟨fun S D A => ?_, fun A => ?_, fun A => ?_⟩
  · simp only [run_generator, run_lock, run_forger]; exact ⟨rfl, rfl, rfl⟩
  · rw [run_table, run_table]; rfl
  · rw [run_table, run_table]; rfl
end Solver
attribute [local irreducible] Law.Calls Leaves Proof.Whole.Costs in
theorem counted (h1 : Fronted) (h2 : Imitated) (h3 : Keyed) : Costs := fun E F T N C rel =>
  ⟨Adaptive.After.asks_dealt rel, Adaptive.After.asks_ideal rel, fun S D A q M b => ⟨h3 S E F T N C A q M _ b,
    Adaptive.After.asks_blocks rel D _, Adaptive.After.asks_lock D rel _, fun x =>
      Law.calls_mono (Adaptive.After.asks_forger D rel _ (central_costs h1 h2 Adaptive.After.paid b 1 0 35) x) (by omega)⟩⟩
variable {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ}
theorem boundsWith {D : Drift S} {table Correct} (h : Bounds D table Correct) (pos : ∀ rel B, 0 ≤ table rel B) (u : x ∈ generatorTerms)
    (f : ∀ B, World.rom.nma65 true B ≤ y B) : BoundsWith x y D table Correct := fun E F T N C A ε qH M tn most c e ok b => by
  intro lim
  have up (rel : Bool) (ε : ℝ) (e : 0 ≤ ε) : limit F T N C A D table rel ε qH M ≤ lim rel ε := by
    have g : advGenerator rel D (central F T N C A) ≤ x ((Solver.generator D F T N C rel).run A ()) := by
      rw [Solver.run_generator]; exact Top.generator_term u _ (Adaptive.After.asks_blocks rel D _)
    have z : advForgery rel D (central F T N C A) ≤ y ((Solver.forger D F T N C rel).run A) := by rw [Solver.run_forger]; exact f _
    have r : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    exact (Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (by unfold calls; positivity) e
      (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) (mul_nonneg r ENNReal.toReal_nonneg)
      le_rfl le_rfl le_rfl (add_le_add (add_le_add le_rfl g) le_rfl) (mul_le_mul_of_nonneg_left z r)).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := h E F T N C A ε qH M tn most c e ok b
  exact ⟨a1.trans (up _ _ e), a2.trans (up _ _ e), a3.trans (up _ _ e), a4.trans (up _ _ e), a5.trans (up _ _ (by linarith))⟩
theorem fromStandard (h : Altered) (h' : AfterIdeal) : FromStandard := fun _ u =>
  have both {y : Ladder.KeyOnly .rom → ℝ} (f : ∀ B, World.rom.nma65 true B ≤ y B) : BothWith _ y :=
    ⟨boundsWith h Adaptive.After.dealt_nonneg u f, boundsWith h' Adaptive.After.ideal_nonneg u f⟩
  ⟨fun _ v => both (Top.key_term v), fun passes pre S low high => both fun B => Graupel.Ending.toStock B passes pre S low high⟩
theorem bounds (hops : Hops) {D : Drift S} {table Correct} (pos : ∀ rel B, 0 ≤ table rel B) (rows : Adaptive.After.Rows D table)
    (ends : Adaptive.After.Ends D) (right : ∀ E ε, Correct E ε → Right S E ε) : Bounds D table Correct :=
  have h := joined hops S D table pos (Adaptive.After.chained Adaptive.After.hop12 Adaptive.After.hop8 Adaptive.After.hop9
    Adaptive.After.hop10 S D table rows ends)
  fun E F T N C A ε q M l l' t e ok => h E F T N C A ε q M l l' t e (right E ε ok)
theorem altered (hops : Hops) : Altered :=
  bounds hops Adaptive.After.dealt_nonneg Adaptive.After.rows_dealt Adaptive.After.ends_dealt Adaptive.After.premises.1
theorem afterIdeal (hops : Hops) : AfterIdeal :=
  bounds hops Adaptive.After.ideal_nonneg Adaptive.After.rows_drawn Adaptive.After.ends_drawn Adaptive.After.premises.2
end Graupel.Resets.After
