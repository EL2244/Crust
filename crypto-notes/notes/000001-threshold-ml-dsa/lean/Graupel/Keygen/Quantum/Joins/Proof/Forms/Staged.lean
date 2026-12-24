import Graupel.Keygen.Quantum.Joins.Statement.Forms
import Graupel.Keygen.Quantum.Proof.Named
import Graupel.Keygen.Joins.Proof.Solvers.Forms
import Graupel.Keygen.Quantum.Joins.Proof.Layers.Opened
import Graupel.Proof.Strong.Release.Picks
/-! # The step to the games with stages passes calls -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold _root_.Graupel.Keygen.Joins
open Turns.Keys (terms Player)
open Quantum.Layers (leaves_after leaves_ite leaves_seq)
variable {E : Evaluator} {T N : ℕ} {C : Finset Party} {Aux Mark X Y α D : Type} {S : Scheme (terms Aux Mark) Oracle Oracle.Ans}
  {P : Keygen.Joins.Form E S X Y α} {c : Count}

theorem relay_marked (e : P.oracles = .alone) (s u) :
    Law.Pointwise (Keygen.Joins.Ideal.isOracle (P.later T N C c D)) (Turns.Keys.isOracle .ideal) 1 (P.relay T N C c s u) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := P
  cases e
  rintro ((_ | z) | z | _ | _ | _) k hx <;> try cases hx
  · exact z.elim
  · exact ⟨Form.ora ((turn s u z).via call), by cases z <;> exact ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem relay_quiet (e : P.oracles = .alone) (s u x k) (hx : ¬ Keygen.Joins.Ideal.isOracle (P.later T N C c D) x) :
    Law.Calls (Turns.Keys.isOracle .ideal) (P.relay T N C c s u x k) 0 ∧ Law.Calls (!Turns.Keys.isOracle .ideal ·) (P.relay T N C c s u x k) 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := P
  cases e
  obtain ⟨a, l⟩ := k
  rcases x with (⟨i, r, x⟩ | z) | z | _ | _ | _
  · exact ⟨Law.calls_map.2 (Hop.calls_ite (by exact ⟨le_rfl, fun _ => trivial⟩) (by trivial)),
      Law.calls_map.2 (Hop.calls_ite (by exact ⟨le_rfl, fun _ => trivial⟩) (by trivial))⟩
  · exact z.elim
  · exact absurd rfl hx
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · cases a
    exacts [⟨trivial, trivial⟩, ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩, ⟨trivial, trivial⟩]
  · cases a <;> exact ⟨trivial, trivial⟩
theorem suits (e : P.oracles = .alone) : Suits T N C P c := fun _ =>
  ⟨fun | .inl _, _, hx => (by cases hx) | .inr z, _, _ => (show Routing.alone.Z from e ▸ z).elim,
    Is.hosted (pre := pure) (fun _ _ => trivial) (fun _ => relay_marked e _ _) (fun _ x k hx => (relay_quiet e _ _ x k hx).1)
      fun _ x k hx => (relay_quiet e _ _ x k hx).2⟩
/-- The steps in a log. -/
def taken {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (w : Log S) : ℕ := w.events.countP (· matches .step ..)
theorem answer_steps {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (i r x) (g : Config S) :
    Leaves (fun y => taken y.2.log ≤ taken g.log + 1) (M.answer (.step i r x) g) := by
  unfold Model.answer; dsimp only; split_ifs
  · exact leaves_after _ fun _ => leaves_after _ fun _ => by
      show taken (Log.add _ _) ≤ _
      simp [taken, Log.add]
  · exact Nat.le_add_right ..
theorem steps_none {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (pub) (l : List τ.Id) : taken (S := S) ⟨pub, l.map .corrupt⟩ = 0 := by
  simp [taken]
theorem paced {j l} (h : Paths.Cheap P j) (last : ∀ y a g, Law.Calls (fun _ => true) (P.win y (P.out a) g) (l + 8960 * taken g.log)) :
    Paced (P.signing T N C c D) P.oracles 8960 l := by
  refine ⟨fun s => 8960 * taken s.2.1.log, congrArg (8960 * ·) (steps_none ..), fun _ _ => le_rfl, ?_, fun a s =>
    MoulinUnaided.Joined.via_calls (c := fun _ => true) (fun z => (h.route z).law) (Law.calls_map.2 (last ..))⟩
  rintro (⟨i, r, x⟩ | z) ⟨u, g, y⟩ hx
  swap; · exact absurd rfl hx
  refine (Spends.and (Law.calls_iff.1 (Paths.All.via (.ite (Paths.step_calls _ h.none (h.step i r x) g).map (by trivial)) h.route).law)
    ((reach_of ?_).via _)).imp fun _ _ e => e.2
  exact leaves_ite (fun _ => leaves_seq (answer_steps _ i r x g) fun r e => show 8960 * taken r.2.log ≤ 8960 * taken g.log + 8960 by omega)
    (Nat.le_add_right ..)
open Common.Hop in
theorem calls_points (F : Primitives E) (l a g) :
    Law.Calls (fun _ => true) (Release.Marks.pointGoal F T N l a g) (7 * a.2.2.length + 2 + 8960 * taken g.log) := by
  obtain ⟨h, msg, L⟩ := a
  have m := calls_via (c' := fun _ : Oracle => true) (k := 1) (r := primitives F fun _ => 0)
    (Release.Marks.Up.calls_points F T N g.log msg (fun c r o a => r.share = h ∧ r.msg = msg ∧
      Release.Marks.ReleasedOn F T N l g.log r o a ∧ IsLeast {j | j ∈ r.signers ∧ (model F T N).Honest g.log h j} c)
      (c := fun | .oracle _ => true | _ => false) (j := 1) fun _ _ _ _ => le_rfl) (by
      rintro (z | _ | _); exacts [calls_call _ (one_mul _).ge, calls_pure _, calls_pure _])
  rw [show Marked.Up.steps F T N g.log = taken g.log from congrArg (List.countP · _) (funext fun e => by cases e <;> rfl)] at m
  refine calls_le (n := 7 * L.countP fun _ => true) (Marked.Up.calls_mapM' (fun s => ?_) L)
    (fun _ => calls_add (m := 0) m fun _ => calls_pure _) (by simp; omega)
  exact calls_le (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law
    (fun _ => calls_add (m := 0) (Prog.Calls.recompute (k := 1) (fun _ => .call_one _) ..).law fun _ => calls_pure _) (by simp)
theorem staged : Staged := fun _ _ F T N C => ⟨suits rfl, fun _ _ => suits rfl, fun _ =>
  ⟨paced (Paths.plain_cheap F T N C) fun _ _ _ => Law.calls_mono ((Paths.plain_cheap F T N C).win 4 rfl ..).law (Nat.le_add_right ..),
    fun form n => paced (Paths.lists_cheap F T N C form n) fun y a g => by
      cases form
      · exact Law.calls_mono (calls_points F y (first n a) g) (by have := Paths.short n a; omega)
      · exact Law.calls_mono ((Paths.lists_cheap F T N C .more n).win (4 * n) rfl ..).law (by omega)⟩⟩
end Graupel.Keygen.Quantum.Joins
