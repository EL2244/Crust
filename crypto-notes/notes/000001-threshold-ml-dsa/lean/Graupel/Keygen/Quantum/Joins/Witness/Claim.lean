import Graupel.Keygen.Quantum.Joins.Statement.Claim
import Graupel.Keygen.Program.Witness.Quantum
import Common.Tools.Calls
/-! # A witness and two controls for the claim on any later game -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Witness
open Classical Common Common.Channels Whole Links MoulinUnaided _root_.Quantum _root_.Graupel.Keygen.Joins
open Program.Quantum (Counts)
open Program.Quantum.Witness (one superposed mass_superposed)

/-- One further oracle with uniform bits. -/
abbrev coin : Routing (Oracle ⊕ Bool) (Two Oracle.Ans fun _ => Bool) := .beside fun _ => unif Bool
/-- A later game whose moves are calls of this oracle. It wins once a party has stored. -/
def calling (D : Type) : Later (Oracle ⊕ Bool) (Two Oracle.Ans fun _ => Bool) D Unit :=
  ⟨Bool, Bool, fun _ => Bool, fun _ => true, false, fun x s => (·, s) <$> call (Sum.inr x), fun _ _ => true, fun _ s => pure (s = true)⟩
/-- The same, where each move is written down. -/
def writing (D : Type) : Later (Oracle ⊕ Bool) (Two Oracle.Ans fun _ => Bool) D Unit :=
  ⟨List Bool, Bool, fun _ => Bool, fun _ => true, [], fun x s => (·, x :: s) <$> call (Sum.inr x), fun _ s => s, fun _ _ => pure True⟩
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {loads : Table → Prop} {Q : ℕ} {K₀ : Type}
  {κ : Capsule K₀} {σ : Slots}
/-- A first slot calls the engine's G on one input and G for rounds 30 and 31 on the other, and a second one calls the further oracle on both
points. One message follows. -/
def peek : Attacker loads (calling J.late.Hist) coin Q κ σ := ⟨one, superposed, fun _ =>
  .layer {0} (fun | true => .ask (.inl (.inl (.G (.crs 0)))) fun _ => .ret 0
                  | false => .ask (.inl (.inl (.base (.inl (.pub (.inr (0, 0, 0))))))) fun _ => .ret 1)
    (.layer {0} (fun z => .ask (.inl (.inl (.base (.inl (.later z))))) fun r => .ret (if r = some true then 1 else 0))
      (.ask (.inl (.inl (.begin 0 fun _ => .inr 0))) fun _ => .ret ()))⟩
/-- A message to a party in a layer. -/
def sends : Attacker loads (calling J.late.Hist) coin Q κ σ := ⟨one, superposed, fun _ =>
  .layer {0} (fun _ => .ask (.inl (.inl (.begin 0 fun _ => .inr 0))) fun _ => .ret 0) (.ret ())⟩
/-- **The premises can be met**, by a later game with a further oracle and an adversary that calls both G and this oracle in superposition, and
not with one quantum call. The adversary is not shown to win. -/
def Met : Prop := (∀ D, Answers (calling D) coin ∧ Paced (calling D) coin 0 0) ∧
  ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads Q (K₀ : Type) (κ : Capsule K₀) σ,
    Counts (peek (J := J) (loads := loads) (Q := Q) (κ := κ) (σ := σ)) mark 2 2 0 1 ∧
      ∀ d h, ¬ (peek (J := J) (loads := loads) (Q := Q) (κ := κ) (σ := σ)).Caps mark 1 1 d h
/-- **Controls.** A message in superposition keeps no caps, and a later game that writes its marked moves down does not meet the premise. -/
def Refused : Prop := (∀ D, ¬ Answers (writing D) coin) ∧
  ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads Q (K₀ : Type) (κ : Capsule K₀) σ q d h,
    ¬ (sends (J := J) (loads := loads) (Q := Q) (κ := κ) (σ := σ)).Caps mark 1 q d h
theorem met : Met :=
  ⟨fun _ => ⟨fun x _ _ => ⟨.ask (.inr x) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩, fun _ => 0, rfl, fun _ _ => le_rfl,
      fun _ _ hx => absurd rfl hx, fun _ _ => trivial⟩,
    fun _ _ _ _ _ _ _ _ _ _ => ⟨⟨⟨mass_superposed, fun _ => ⟨fun | true | false => ⟨rfl, one_pos, fun _ => trivial⟩, one_le_two, one_le_two,
        ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩⟩,
      fun _ => Prog.Calls.law (Prog.Calls.bind_le (a := 0) (b := 1) (Prog.Calls.map (Prog.Calls.mono (Prog.Calls.each (a := 0) fun i => by
        dsimp only; split <;> exact ⟨le_rfl, fun _ => trivial⟩) (Nat.mul_zero _).le))
        (fun _ => Prog.Calls.bind_le (a := 0) (b := 1) (Prog.Calls.map (Prog.Calls.mono (Prog.Calls.each (a := 0) fun i =>
          ⟨le_rfl, fun _ => trivial⟩) (Nat.mul_zero _).le)) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl) le_rfl)⟩,
      fun _ _ u => Nat.not_succ_le_zero 0 (u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).2.2.2.2.1⟩⟩
theorem refused : Refused := by
  refine ⟨fun D u => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ u => Bool.false_ne_true ((u.2 ((), ⟨0, 0, 0, 0, 0, 0, 0⟩)).1 true).1⟩
  obtain ⟨f, -, e⟩ := u true [] rfl
  rcases f with b | _ | ⟨x, j⟩ <;> first | cases e | skip
  obtain ⟨rfl, e'⟩ := Prog.ask.inj e
  have := congrFun (eq_of_heq e') true
  generalize j true = p at this
  cases p <;> cases this
end Graupel.Keygen.Quantum.Joins.Witness
