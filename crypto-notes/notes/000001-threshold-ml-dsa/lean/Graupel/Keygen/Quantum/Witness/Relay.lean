import Graupel.Keygen.Quantum.Witness.Claim
import Graupel.Witness.IdealKeygen.Premise
/-! # A classical relay that meets all premises of the claim on all rounds and wins -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Quantum.Claim.Witness
open Classical Function Common Common.Threshold Common.Channels Whole Links Links.Control MoulinUnaided MoulinUnaided.EngineWire

/-- All moves of the relay: the exchange of keys, the starts, lists, replies and passes, and 1,290 moves in the last rounds. -/
def relayMoves (N : ℕ) : ℕ := 2 * N ^ 2 + 24 * N + 1290
/-- **The relay makes no marked call and at most relayMoves N other moves**, whatever R is. -/
def Counted : Prop := ∀ T N R (J : Links.Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q msg (K₀ : Type) (κ : Capsule K₀)
  (σ : Slots) (a : Fin N → Fin N → Fin σ.n), let A := handing (κ := κ) J F Q a (eachPasses J F Q msg)
  Acts mark 0 0 0 A ∧ Sends mark A (relayMoves N)
/-- **All premises of Holds can be met by a program that wins.** Two honest parties, no test on loading, a toy KEM and some evaluator
that meets the premises. The program is classical, and its forgery takes unbounded time. -/
def Meets : Prop := ∃ (E : Evaluator) (κ : Capsule Graupel.Key) (σ : Slots) (party : Fin σ.U → Fin 2), ∀ F : Primitives E,
  ∃ (R : ℕ) (J : Links.Joint (Program.setup 2 2 ∅ R)) (Φ : Rooted J.late), ∀ [AddCommGroup Graupel.Key] G,
  ∃ (A : Game.Adversary J (fun _ => True) F 1 κ σ) (M : ℕ), Program.Sized 2 2 ∅ ∧ Injective party ∧ Acts mark 0 0 0 A ∧ Sends mark A M ∧ M ≤ R ∧
    IdealKeygen.Blind E ∧ IdealKeygen.Correct E (2 ^ (-131 : ℝ)) ∧ 0 < Game.forgery ⟨0, 0⟩ 2 party G Φ A

variable {T N R : ℕ} {J : Links.Joint (Program.setup T N ∅ R)} {E : Evaluator} {F : Primitives E} {Q : ℕ}
theorem all_each {o : MoulinUnaided.EngineWire.Move (J.face (fun _ => True) F Q) J.engine ⊕ Small J.engine → Bool} (msg y) :
    (eachPasses J F Q msg y).Calls o (24 * N + 1290) := by
  have len : (Played.crowd (task (T := T) (N := N) (R := R))).length ≤ N := Played.crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls o 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  have next (z i) : (Played.round J.wider task 0 (J.face (fun _ => True) F Q) (Program.layout task) z i).Calls o (N * 1) := by
    rw [Played.round, bought_nil]
    refine Prog.Calls.bind_le (a := N * 1) (b := 0) ?_ (fun _ => ?_) (by omega)
    exacts [Played.calls_turn (k := 1) (fun _ _ => one _) len, trivial]
  unfold eachPasses
  refine (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind_le (fun _ => (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind fun _ =>
    (calls_fold _ _ (fun z i _ => next z i) le_rfl _).bind fun _ => (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind fun _ =>
      Prog.Calls.via (k := 1) (o := Sum.elim (fun x => o (.inl (.base (.inl (.within (named J) x))))) fun _ => false) ?_
        (calls_forging (a := 1) (b := 1) (fun _ => rfl) (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) (fun _ => Bool.toNat_le _) msg))
    ?_
  · rintro (x | _)
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
  · rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; omega
theorem counted : Counted := fun T N R J E F Q msg K₀ κ σ a => by
  refine ⟨.of_calls fun y => Prog.Calls.law ?_, fun y => Prog.Calls.law (Prog.Calls.of_le (o₂ := fun _ => true) (fun _ _ => rfl) ?_)⟩
  · refine Prog.Calls.bind_le (a := N * (N * 0)) (b := 0) (.each fun i => .each fun j => .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      (fun _ => (Prog.Calls.via (o := Early.mark fun x => Late.shared (.inl x)) (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_each (a := 0) (e := 0) (a' := 0) (b' := 0) (fun x => ?_) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) msg y)).mono
        (by simp)) (by simp)
    cases x <;> first | exact le_rfl | exact Bool.toNat_le _
  · exact Prog.Calls.bind_le (a := N * (N * 2)) (.each fun i => .each fun j => .ite trivial ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩)
      (fun _ => Prog.Calls.via (o := fun _ => true) (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (all_each msg y))
      (le_of_eq (by unfold relayMoves; ring))
set_option exponentiation.threshold 600 in
theorem meets : Meets := by
  obtain ⟨E, -, -, -, blind, correct⟩ := IdealKeygen.Control.metBlind
  obtain ⟨-, κ, σ, party, a, laid, inj, fails, -⟩ := Control.meets
  have card : Nat.card Moulin.Engine.Piece = Nat.card Digest := by
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    unfold Moulin.Engine.pieces; rfl
  let J : Links.Joint (Program.setup 2 2 ∅ (relayMoves 2)) :=
    ⟨Moulin.Engine.Piece, .refl _, (Finite.card_eq.1 card).some, 0, fun _ _ => (default, 0), 0, 0, 0⟩
  have s : Program.Sized 2 2 ∅ := ⟨le_rfl, le_rfl, by norm_num, by simp⟩
  refine ⟨E, κ, σ, party, fun F => ?_⟩
  obtain ⟨own, Φ, h⟩ := reached 2 2 _ J E F 1 2 [] s one_pos le_rfl (by decide)
  exact ⟨_, _, Φ, fun G => ⟨_, _, s, inj, (counted ..).1, (counted ..).2, le_rfl, blind, correct, h _ κ σ party G a laid inj fails⟩⟩
end Graupel.Keygen.Quantum.Claim.Witness
