import Graupel.Keygen.Quantum.Joins.Statement.FormSolvers
import Graupel.Keygen.Quantum.Joins.Proof.Forms.Bounds
/-! # The solvers of the forms, behind the reduction for key generation -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Common Common.Threshold Common.Hop _root_.Graupel.Keygen.Joins
open Graupel.Proof Graupel.Proof.Two
open Graupel.Proof.Solver (oracles messages own_messages)
open Graupel.Solver (Counted)
open Turns.Keys (terms View Reply)

section
open Turns.Keys Turns.Keys.Strong Turns.Keys.Strong.Plain
open Graupel.Tamper.Solver (below)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) (form : Turns.Keys.Strong.Form) (n : ℕ)
attribute [local irreducible] Layer.Own Law.Calls in
/-- The counts of the eight solvers around any program with M messages. -/
theorem list_rows {B : Caller F T N .ideal Graupel.Many} {M : ℕ} (sends : Sends (isOracle .ideal) B M) :
    let P := Plain.first F T N .ideal n form
    let Row {I Q α : Type} {R : Q → Type} (L : Plain.Above F T N .ideal Graupel.Many I R α) (o : Bool) (k : ℕ) : Prop :=
      Counted L (isOracle .ideal) (fun _ => o) B k (2 ^ 23 * (M + 2) + 2 * (form.calls * n))
    Row (Plain.solver F T N .ideal C n form) false 1 ∧ Row (Plain.keyed F T N .ideal C P) false 1 ∧ Row (Plain.colliding F T N .ideal C P) false 1 ∧
    Row (Plain.opening F T N .ideal C P) false 2 ∧ Row (Plain.circling F T N .ideal C P) false 2 ∧ Row (Plain.generating F T N .ideal C P) false 2 ∧
    (∀ i, Row (Plain.locking F T N .ideal C P i) false 2) ∧ Row (Plain.forging F T N .ideal C P) true 2 := by
  have up {I Q α : Type} {R : Q → Type} {L : Plain.Above F T N .ideal Graupel.Many I R α} {o k j}
      (h : Counted L (isOracle .ideal) o B k j) (l : j ≤ 2 ^ 23 * (M + 2) + 2 * (form.calls * n)) :
      Counted L (isOracle .ideal) o B k (2 ^ 23 * (M + 2) + 2 * (form.calls * n)) :=
    ⟨h.1, (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B M sends).2.2 _ _ l h.2⟩
  have f := Plain.front (F := F) (T := T) (N := N) (o := .ideal) form n
  obtain ⟨-, -, -, -, -, ⟨-, -, arms⟩, -⟩ := Sign.profiles caps engine
  obtain ⟨lane, -⟩ := Lock.profiles Hops.tools
  obtain ⟨⟨s, -⟩, ⟨u, -⟩, v⟩ := Plain.playing form E F T N .ideal C n B M sends
  have one := Plain.counted_central C f sends
  have told := Plain.told_central C f sends
  obtain ⟨three, told3⟩ := Plain.counted_fresh C f sends
  have four := below three told3 (lock_stepped .ideal never).1 rfl
  have told4 := own_messages (lock_stepped .ideal never).1.1 (lock_stepped .ideal never).2 told3
  have a : Counted (Plain.opening F T N .ideal C _) _ _ _ _ _ := below one told (opening_stepped .ideal _) rfl
  have b : Counted (Plain.circling F T N .ideal C _) _ _ _ _ _ := below one told (circular_stepped .ideal _) rfl
  obtain ⟨_, lg, g⟩ := Plain.counted_generating C f sends
  have e (m) : Counted (Plain.locking F T N .ideal C _ m) _ _ _ _ _ := four.comp told4
    (fun x s hx => ⟨_, (lane _ m).1.host s x hx, fun k => (lane _ m).1.weigh _ x k hx⟩) rfl ((lane _ m).2.1 16 arms)
  obtain ⟨_, lf, k⟩ := Plain.counted_forging C f sends
  exact ⟨up s (by rw [mul_assoc]), up u (by rw [mul_assoc]), up v (by rw [mul_assoc]), up a (by omega), up b (by omega), up g lg,
    fun m => up (e m) (by omega), up k (by omega)⟩
attribute [local irreducible] Layer.Own Law.Calls Graupel.Solver.Counted Proof.Solver.Lifts in
theorem lifted_lists {I Q α : Type} {R : Q → Type} {D : Layer I R α (Given E) (Reply .ideal (Graupel.Moves F T N) Tamper.Change) Graupel.Many}
    {o k w m} {𝒜 : _root_.Quantum.Attacker I Q R α} {q d h M M' c : ℕ} (pass : Passes D o (isOracle .ideal) k w m)
    (pr : D.Profile o (isOracle .ideal) (max · 2)) (u : Program.Quantum.Counts 𝒜 o q d h M) (sends : Sends (isOracle .ideal) (D.run 𝒜.shadow) M')
    (room : 2 * (w * (M + 2)) + (2 ^ 23 * (m * (M + 2) + 2) + 2 * (form.calls * n)) + 8 ≤ c) :
    ListRows F T N C form n D 𝒜 q d h c (2 ^ 14 * (M' + 2)) := by
  obtain ⟨-, ⟨_, calls⟩, _, sent⟩ := pass
  have own := Pass.owns _ _ _ _ _ _ _ _ D o
  have count {I Q α : Type} {R : Q → Type} {L : Plain.Above F T N .ideal Graupel.Many I R α} {b : Bool} {i : ℕ}
      (one : 1 ≤ i) (two : i ≤ 2) (e : ∀ B, Sends (isOracle .ideal) B (m * (M + 2)) →
        Counted L (isOracle .ideal) (fun _ => b) B i (2 ^ 23 * (m * (M + 2) + 2) + 2 * (form.calls * n))) :
      ∃ c', c' + 8 ≤ c ∧ Counted (D.comp L) o (fun _ => b) 𝒜.shadow 2 c' :=
    ⟨_, (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ two) _) _).trans room,
      by simpa only [max_eq_right two] using counted_behind pr one ((own _ _ M u.2).1 _ _ calls) ((own _ _ M u.2).1 _ _ sent) e⟩
  have row {I Q α : Type} {R : Q → Type} {L : Plain.Above F T N .ideal Graupel.Many I R α} {b : Bool} {j : ℕ}
      (e : ∃ c', c' + 8 ≤ c ∧ Counted (D.comp L) o (fun _ => b) 𝒜.shadow 2 c') (s : Sends (fun _ => b) (L.run (D.run 𝒜.shadow)) j) (a) :
      Proof.Solver.Lifts (D.comp L) (fun _ => b) 𝒜 a 2 q d (c + 2 * h) j := by
    obtain ⟨_, l, e⟩ := e
    refine e.row u.1 (by omega) ?_ a
    rwa [composes]
  have f := Plain.front (F := F) (T := T) (N := N) (o := .ideal) form n
  obtain ⟨⟨-, s⟩, ⟨-, t⟩, -⟩ := Plain.playing form E F T N .ideal C n _ M' sends
  have blocks := count one_le_two le_rfl fun _ s => (list_rows C form n s).2.2.2.2.2.1
  have forges := count one_le_two le_rfl fun _ s => (list_rows C form n s).2.2.2.2.2.2.2
  have profile : (D.comp (Plain.forging F T N .ideal C (Plain.first F T N .ideal n form))).Profile o (fun _ => true) (max · 2) :=
    profile_mono (Pass.profile_comp pr (Plain.profile_forging C f)) fun k => by omega
  refine ⟨row (count le_rfl one_le_two fun _ s => (list_rows C form n s).1) s,
    row (count le_rfl one_le_two fun _ s => (list_rows C form n s).2.1) fun _ => t,
    row (count le_rfl one_le_two fun _ s => (list_rows C form n s).2.2.1) fun _ => Graupel.Solver.calls_closed _,
    row (count one_le_two le_rfl fun _ s => (list_rows C form n s).2.2.2.1) ?_,
    row (count one_le_two le_rfl fun _ s => (list_rows C form n s).2.2.2.2.1) ?_, row blocks fun _ => Plain.generating_asks C _,
    fun i => row (count one_le_two le_rfl fun _ s => (list_rows C form n s).2.2.2.2.2.2.1 i) ?_,
    row forges fun _ => _root_.Common.calls_none _, fun a j m => ?_,
    Standard.solved u.1 forges profile (blocks.imp fun _ e => ⟨by omega, e.2⟩) ?_⟩
  · rw [Plain.run_opening (A := D.run 𝒜.shadow)]; exact fun _ => Turns.Keys.Strong.opening_asks .ideal _ _
  · rw [Plain.run_circling (A := D.run 𝒜.shadow)]; exact fun _ => Turns.Keys.Strong.circular_asks .ideal _ _
  · rw [Plain.run_locking (A := D.run 𝒜.shadow)]; exact fun _ => lock_asks _ i _
  · simpa only [one_mul] using Proof.Solver.parted _ _ _ _ _ _ _ _ _ _ _ _ 𝒜 1 q d h 2 1 j m a profile u.1 (by decide)
  · erw [composes]; exact Plain.generating_asks C _
end

variable {E : Evaluator} {T N : ℕ} {C : Finset Party} {Aux Mark X Y α : Type} {S : Scheme (terms Aux Mark) Oracle Oracle.Ans}
  {P : Keygen.Joins.Form E S X Y α} {c : Count}
attribute [local irreducible] Layers.guessed staging guessed left Layer.Profile Layer.run Sends in
theorem behind_of [Nonempty α] (lowers : Lowers) (e : P.oracles = .alone) (step : P.Staged T N C c) {p}
    (rows : ∀ (I Q : Type) (R : Q → Type) (D : Layer I R α (View S) (Reply .ideal (Move.Reply (S := S)) X) α) o 𝒜 q d h M,
      Passes D o (Turns.Keys.isOracle .ideal) 5 (2 ^ 23) (2 ^ 10 + 1) → D.Profile o (Turns.Keys.isOracle .ideal) (max · 2) →
      Program.Quantum.Counts 𝒜 o q d h M → Sends (Turns.Keys.isOracle .ideal) (D.run 𝒜.shadow) (M + 1) → p I Q R D 𝒜 q d h M) :
    Behind T N C P c p := fun R J loads Q L n K₀ κ σ _ _ _ party G g 𝒜 q d h M u => by
  obtain ⟨is, pr, keeps⟩ := lowers T N C R J loads _ α _ (P.signing T N C c J.late.Hist) P.oracles Q L n K₀ κ σ party G
    ⟨fun k => Sum.elim (fun _ => 0) (J.late.own k), fun _ _ => rfl⟩ g
  have s := (suits (T := T) (N := N) (C := C) (c := c) e J.late.Hist).2
  have both := is.comp s
  have same := both.1 𝒜.shadow
  exact ⟨same, rows _ _ _ _ _ 𝒜 q d h M (both.2.mono le_rfl (by norm_num) (by norm_num))
    (profile_mono (Pass.profile_comp pr s.2.profile) fun k => by omega) u (same ▸ (acts_staged e step (keeps _ q d h M (.of_caps u.1) u.2)).2)⟩
attribute [local irreducible] Ideal.Rows ListRows in
theorem formSolvers (lowers : Lowers) : FormSolvers := fun c E F T N C blind fit =>
  have step := Signing.staged c E F T N C blind fit
  ⟨behind_of lowers rfl step.1 fun _ _ _ _ _ _ _ _ _ _ pass pr u s =>
      Ideal.lifted_rows T N C F pass pr one_le_two le_rfl u s (by omega),
    fun form n => behind_of lowers rfl (step.2.2 form n).1 fun _ _ _ _ _ _ _ _ _ _ pass pr u s =>
      lifted_lists C form n pass pr u s (by rw [mul_assoc]; omega)⟩
end Graupel.Keygen.Quantum.Joins
