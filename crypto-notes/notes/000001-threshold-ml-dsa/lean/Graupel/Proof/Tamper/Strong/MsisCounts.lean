import Graupel.Proof.Tamper.Late
import Graupel.Proof.Tamper.Strong.FrontCounts
open Common.Hop Graupel.Proof
/-! # Graupel after a tampered key generation: the counts of the reduction to MSIS -/
noncomputable section
namespace Graupel.Tamper.Strong
open Classical Function Common Common.Threshold
open Graupel.OneMore (planted)
open Graupel.OneMore.Solver (planted_costs costs_marked)
open Graupel.Proof.Whole (Pays sided costs_add costs_call costs_map costs_via costs_serve costs_ite costs_elim costs_drawn)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) (n : ℕ) {d : ℕ}
namespace Front

/-! ## For each course -/
section
variable {F T N} {Q : Type} {R : Q → Type} (G : Course F T N R)
theorem pays_course {u : Q → ℕ} (h : ∀ x s, Whole.Costs (fun _ => d) (G.answer x s) (u x)) :
    Pays (G.toMsis C n) (fun _ => 0) d u (d * 3) (d * (7 * 1 * n)) :=
  ⟨fun a => costs_map (costs_via (w := fun _ => d) (planted_costs a) (Whole.costs_of_calls (c := fun _ => true)
    (fun _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩)
    fun _ => (mul_one d).ge)), fun x s => costs_map (costs_via (planted_costs s.1) (h x s.2)),
    fun a s => (OneMore.Solver.pays_toMsis F T N C n).last a _⟩
theorem profile_course {o : Q → Bool} (h : ∀ x s, o x → ∃ (z : Oracle) (f : z.Ans → R x), G.answer x s = (fun r => (f r, s)) <$> call z) :
    (G.toMsis C n).Profile o (fun _ => false) fun _ => 1 := fun x s hx => by
  obtain ⟨z, f, e⟩ := h x s.2 hx
  refine ⟨f <$> planted s.1 z, (congrArg (fun p => _ <$> Prog.via (planted s.1) p) e).trans ((mm ..).trans (mm (·, s) f _).symm), fun _ => ?_⟩
  cases z
  case expandA => simp only [planted]; split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- The reduction keeps all oracles as its own, so it makes no call below. -/
theorem asks_course (A : Given E → Prog Q R Many) (x) : Asks ((G.toMsis C n).run A x) 0 := by
  have free {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Whole.Costs (fun _ => 0) p 0 := by
    induction p with
    | ret _ => trivial
    | draw _ _ ih => exact fun b _ => ih b
    | ask _ _ ih => exact ⟨le_rfl, ih⟩
  have own (a z) : Whole.Costs (sided (fun _ : Bytes => 1) 0) (planted a z) 0 := by
    cases z
    case expandA => exact costs_ite (fun _ => trivial) (costs_call _ le_rfl)
    all_goals exact costs_call _ le_rfl
  have side (y U) : Whole.Costs (fun _ : Bytes => 1) (keeps (V := fun _ => Out) Oracle.dist y U) (sided (fun _ => 1) 0 y) := by
    rcases y with y | z
    · exact costs_map (costs_call _ le_rfl)
    · simp only [keeps]; split; exacts [trivial, fun _ _ => trivial]
  refine Whole.Costs.calls (w := fun _ => 1) (costs_map (costs_serve side (costs_add (n := 0) (m := 0) ?_ fun y =>
    costs_add (n := 0) (m := 0) (costs_serve (fun _ s => ?_) (free _) _) fun r => ?_) _)) fun _ => le_rfl
  · exact costs_map (costs_via (own x) (free _))
  · exact costs_map (costs_via (own s.1) (free _))
  · exact costs_map ((costs_marked n (fun _ => own _ _) ..).mono (Nat.zero_mul _).le)
end

/-! ## The game after a tampered key generation -/
theorem costs_answer (x s) :
    Whole.Costs (fun _ => d) ((model F T N).answer x s) (if x.isOracle then d else 8960 * d + 14504 * 0) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_add (m := 0) (costs_serve (w := sided (fun _ => d) 0) ?_
      (costs_via (w := fun _ => d) (fun _ => costs_call _ le_rfl) ?_) _) fun ⟨⟨_, _⟩, _⟩ => trivial) trivial
    · rintro (z | z) u
      exacts [costs_map (costs_call _ le_rfl), z.elim]
    · refine costs_elim trivial fun y => costs_map (costs_via (w := callRate d 0) ?_ (rated_step ..))
      rintro (z | x | ⟨j, x⟩)
      exacts [costs_call _ le_rfl, trivial, trivial]
  · trivial
  · exact x.elim
theorem costs_release (test x s) : Whole.Costs (fun _ => d) (Release.answer F T N C test x s)
    (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * 0) (fun _ => 0) x) := by
  rcases x with x | _
  exacts [costs_map (costs_ite (fun _ => costs_map (costs_answer F T N x _)) trivial), trivial]
theorem release_oracle (test z s) : Release.answer F T N C test (.inl (.oracle z)) s = (·, s) <$> call z := by
  simp only [Release.answer, Tamper.answer, Move.isOracle, or_true, if_true]; rfl
end Front
open Graupel.Tamper.Release (Opens)
theorem pays_toMsis : Pays ((course F T N C Opens).toMsis C n) (fun _ => 0) d
    (Sum.elim (fun x => if x.isOracle then d else 8960 * d + 14504 * 0) fun _ => 0) (d * 3) (d * (7 * 1 * n)) :=
  Front.pays_course C n _ (Front.costs_release F T N C _)
theorem profile_toMsis : ((course F T N C Opens).toMsis C n).Profile (isOracle F T N) (fun _ => false) fun _ => 1 := by
  refine Front.profile_course C n _ ?_
  rintro ((z | _ | _ | _) | _) s hx <;> try cases hx
  exact ⟨z, id, Front.release_oracle F T N C _ z s⟩
theorem asks_msis (A : Lister F T N) (x) : Asks (((course F T N C Opens).toMsis C n).run A x) 0 := Front.asks_course C n _ A x
end Graupel.Tamper.Strong
