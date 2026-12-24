import Glaze.Families.Proof.Top
import Quantum.Witness.Grover

/-! # A quantum player

One step of Grover's search on four points, then a record of the measured point and a pass toward no prover. -/

noncomputable section

namespace Glaze.Families.Witness

open Common Finset Glaze.Lasting Quantum Quantum.Wit
open scoped Classical ENNReal

variable {N : Size} (h : Fin N.m) (r : Fin N.R) (k : ℕ)

/-- Four points with uniform values in `Fin (k + 1)`, of which 0 is rare. -/
def needles : Table N Unit (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (k + 1) :=
  ⟨.pure (), fun _ => .pure (), fun _ => unif _, fun _ _ _ _ _ => .ret {0}⟩

/-- One query in superposition, a measurement, a record and a pass. -/
def searcher : Attacker Unit (Move N Empty (Fin 4)) (Move.Reply N Unit (fun _ => Unit) fun _ => Fin (k + 1)) Unit :=
  ⟨one 4, first 4, fun _ => .layer {0} (fun x => .ask (.ask x) fun y => .ret (mark y))
    (.act 3 reflect fun i => .ask (.look h i) fun _ => .ask (.pass h r ∅) .ret)⟩

theorem searcher_chance : (needles k).chance ((searcher h r k).shadow ()) = found k := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  rw [Table.chance, Table.chanceWith, ← mean_true, found, Quantum.Wit.chance_eq, ← avg_eq_mean]
  refine (congrArg (fun ν => avg (lazy ν _ _) _) (funext fun c => by cases c <;> rfl : _ = laws k)).trans
    (avg_eq _ _ _ _ _ fun g => ?_)
  rw [fixed_game, avg_eq_mean, mean_draw]
  refine (mean_pure _ _).trans ?_
  rw [mean_draw]
  refine (mean_congr _ fun Δ _ => ?_).trans (mean_const _ _)
  let val (p : Player N Unit (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (k + 1)) := mean (fixed g (do
    let s ← p.serve (host () Δ) ⟨start, [], []⟩
    s.2.joined.anyM fun e => (fun B => decide (e.2.2.2 ∈ B)) <$> Search.others ((needles k).rare e.2.1 e.1.1 e.1.2 () e.2.2.1)))
    fun b => Common.ind (b = true)
  refine (val_every (S := one 4) val
    (fun | .other _ => () | .ask x | .look _ x => g (.inr x) | .data => () | .test _ => false | .show _ => none | .pass .. => ())
    (fun c => ∃ x, c = .ask x) (by rintro _ _ ⟨x, rfl⟩; rfl) .ask _ (fun x => ⟨x, rfl⟩) _).trans ?_
  refine (mean_bind (born reflect (post 4 fun x => mark (g (.inr x)))) _ _).trans ?_
  rw [Common.mean, tsum_fintype, hits, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (weight_nonneg _ i) (by split <;> norm_num)]
  refine sum_congr rfl fun i _ => ?_
  rw [born_eq _ _ _ (mass_shift_first (by norm_num) _) (mass_reflect _) (weight_nonneg _) (Quantum.Wit.sum_weight _),
    ENNReal.ofReal_mul (weight_nonneg _ i)]
  congr 1
  show Common.mean (fixed g ((passed (Y := fun _ : Fin 4 => Fin (k + 1)) ⟨start, [(h, ⟨i, g (.inr i)⟩)], []⟩ h r ∅).joined.anyM _)) _ = _
  rw [passed, if_pos fun _ c => absurd c (notMem_empty _)]
  by_cases c : g (.inr i) = (0 : Fin (k + 1)) <;>
    simp [needles, mark, List.anyM, Search.others, Prog.serve, Functor.map, bind, pure, Prog.bind, fixed, c, e]

theorem searcher_meets : (needles (N := N) k).Rare (1 / (k + 1)) ∧ (searcher h r k).Caps (Move.oracle N) 1 1 1 0 ∧
    Law.Calls (Move.looks N) ((searcher h r k).shadow ()) 1 := by
  refine ⟨fun _ _ _ _ _ => ⟨trivial, (Search.one_value _).trans_le ?_⟩, ⟨mass_first (by norm_num), fun _ =>
    ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, reflect_keeps.trans (one_any _ _),
      fun i => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, ?_⟩
  · rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), Fintype.card_fin, ← ENNReal.ofReal_natCast]
    simp
  · refine Law.calls_bind.2 (Law.spends_map.2 ((spends_two (d := 1) (Law.calls_iff.1 (calls_none _)) ?_
      (fun _ c => .inr c) (show 0 + 0 + 1 ≤ 1 from le_rfl)).imp fun v m ⟨_, _, l⟩ i _ => ⟨by simpa using by omega, fun _ =>
        ⟨Nat.zero_le _, fun _ => trivial⟩⟩))
    refine (Prog.Calls.each (a := 0) fun _ => ?_).law
    exact ⟨le_rfl, fun _ => trivial⟩

/-- At 17 of 25, `2^10` stores and 31 columns of 11 bits, a player with one query in superposition and one record meets the
premises at each share `e = 1/(k + 1)`, and it wins with chance `4 e (1 - e)³ + 3 e² (1 - e)² + e⁴`. -/
theorem quantum_met (k : ℕ) : let N : Size := ⟨9, 2 ^ 10, 16, 31, 11⟩; let e : ℝ := 1 / (k + 1)
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (k + 1)) (A : Attacker Unit _ _ Unit), Γ.Rare e ∧ Γ.OneSet ∧
      A.Caps (Move.oracle N) 1 1 1 0 ∧ Law.Calls (Move.looks N) (A.shadow ()) 1 ∧
      Γ.chance (A.shadow ()) = .ofReal (4 * e * (1 - e) ^ 3 + 3 * e ^ 2 * (1 - e) ^ 2 + e ^ 4) := by
  intro N e
  have c := searcher_meets (N := N) (0 : Fin 9) (0 : Fin (2 ^ 10)) k
  exact ⟨_, _, c.1, fun _ _ _ => rfl, c.2.1, c.2.2, (searcher_chance _ _ k).trans (finds k).2.2.2⟩

/-- Control: the classical value fails for a quantum player. With one party, one store and no prover the factor is 1, and
one query and one record at the share `1/4` win with chance `17/32`, over `(1 + 1)/4`. -/
theorem quantum_needed : let N : Size := ⟨1, 1, 0, 31, 11⟩
    ∃ (Γ : Table N Unit (fun _ : Empty => Unit) fun _ : Fin 4 => Fin 4) (A : Attacker Unit _ _ Unit), Γ.Rare (1 / 4) ∧ Γ.OneSet ∧
      A.Caps (Move.oracle N) 1 1 1 0 ∧ Law.Calls (Move.looks N) (A.shadow ()) 1 ∧
      Γ.chance (A.shadow ()) = .ofReal (17 / 32) ∧ N.phi * ((1 + 1) * (1 / 4)) = 1 / 2 := by
  intro N
  have c := searcher_meets (N := N) (0 : Fin 1) (0 : Fin 1) 3
  refine ⟨_, _, by convert c.1 using 1; norm_num, fun _ _ _ => rfl, c.2.1, c.2.2, ?_, by norm_num [Size.phi, N]⟩
  rw [searcher_chance, grover_holds.1]

end Glaze.Families.Witness

end
