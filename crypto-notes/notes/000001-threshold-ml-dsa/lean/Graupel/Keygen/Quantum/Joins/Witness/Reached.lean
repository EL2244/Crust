import Graupel.Keygen.Quantum.Joins.Proof.Ties.Top
import Graupel.Keygen.Quantum.Joins.Statement.Resharing
import Graupel.Keygen.Joins.Witness.Forms
import Graupel.Keygen.Quantum.Proof.Early.Top
/-! # The game reaches a store and can be won -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Witness
open Classical Finset Common Common.Channels Links _root_.Graupel.Keygen.Joins Keygen.Joins.Control
/-- **A store is reached and the later game is won**, along one path of the classical relay of Joins.Witness.OwnSpec, with its limits. No win is
shown with a call in superposition, and no stored key signs or moves. -/
def Reached : Prop := ∀ T N R (J : Links.Joint (Program.setup T N ∅ R)) Q n, Program.Sized T N ∅ → 0 < Q → N ≤ n → 23 * N ≤ R →
  ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late, ∀ (O α : Type) (RO : O → Type) (F : Later O RO J.late.Hist α) ρ p k m,
  Sure (F.over ρ) p → Few p k m → ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Graupel.Key] [Fintype K₀] [Inhabited K₀]
    (party : Fin σ.U → Fin N) G (a : Fin N → Fin N → Fin σ.n), Links.Control.Laid party a → Function.Injective party → σ.n * κ.failure < 1 →
    0 < forgery ⟨0, 0⟩ n party G Φ (Links.Joins.Control.handing (κ := κ) J (F.over ρ) Q p a)
/-- **This winner meets the counts of Within**, with k marked calls and a number of other moves that does not depend on R. So M ≤ R holds once R
is that large. -/
def Counted : Prop := ∀ T N R (J : Links.Joint (Program.setup T N ∅ R)) Q (O α : Type) (RO : O → Type) (F : Later O RO J.late.Hist α) ρ p k m,
  Few p k m → ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) (a : Fin N → Fin N → Fin σ.n),
  let A := Links.Joins.Control.handing (κ := κ) J (F.over ρ) Q p a
  Acts mark 0 0 k A ∧ Sends mark A (2 * N ^ 2 + 24 * N + 1286 + k + m)
/-- The forger of Joins.Witness.FormsSpec also wins the later game of Resharing, so Reached serves each form of this folder. -/
def MovingWon : Prop := ∀ (c : Count) (E : Evaluator) (L : Reshare.Line) (kem : Reshare.Kem) (F : Reshare.Prims E L kem.CT) C Λ msg,
  #(Reshare.bad C 0) < L.t 0 →
  Wins ((Moving.game F C Λ c Reshare.Joins.plainGoal id).over Moving.weights) msg (fun pk σ => ⟨⟨pk, Reshare.committee 0⟩, msg, σ⟩) ∧ ∀ n, 0 < n →
    Wins ((Moving.game F C Λ c Reshare.Strong.pointGoal (first n)).over Moving.weights) msg fun pk σ => (⟨pk, Reshare.committee 0⟩, msg, [σ])
theorem reached : Reached := fun T N R J Q n s q l r =>
  let ⟨own, Φ, h⟩ := Links.Joins.Control.reached T N R J Q n s q l r
  ⟨own, Φ, fun _ α _ F ρ p k m u v K₀ κ σ _ _ _ party G a x y z =>
    (h α (F.over ρ) p k m u v K₀ κ σ party G a x y z).1.trans_eq (ties _ _ _ _ _ _ _ _ _ F ρ _ _ _ _ _ _ _ _ _ _).symm⟩
open MoulinUnaided MoulinUnaided.EngineWire Links.Control Links.Joins.Control Links.Joins in
theorem all_opening {T N R} {J : Links.Joint (Program.setup T N ∅ R)} {α : Type} {F : After J.late.Hist α} {Q : ℕ}
    {o : MoulinUnaided.EngineWire.Move (face J (fun _ => True) F Q) J.engine ⊕ Small J.engine → Bool} (y) :
    (Links.Joins.Control.opening y).Calls o (24 * N + 1286) := by
  have len : (Played.crowd (task (T := T) (N := N) (R := R))).length ≤ N := Played.crowd_nodup.length_le_card.trans_eq (Fintype.card_fin _)
  have one (x) : (Played.move x).Calls o 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
  have next (z i) : (Played.round J.wider task 0 (face J (fun _ => True) F Q) (Program.layout task) z i).Calls o (N * 1) := by
    rw [Played.round, bought_nil]
    refine Prog.Calls.bind_le (a := N * 1) (b := 0) ?_ (fun _ => ?_) (by omega)
    exacts [Played.calls_turn (k := 1) (fun _ _ => one _) len, trivial]
  refine (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind_le (fun _ => (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind fun _ =>
    (calls_fold _ _ (fun z i _ => next z i) le_rfl _).bind fun _ => (Played.calls_turn (k := 1) (fun _ _ => by exact one _) len).bind fun _ =>
      Prog.Calls.via (k := 1) (o := fun | .inl (.inl x) => o (.inl (.base (.inl (.later x)))) | .inl x => o (.inl (.base (.inl (.within (named J) x)))) | .inr _ => false) ?_
        (calls_relay (a := 1) (b := 1) (fun _ => rfl) (fun _ => Bool.toNat_le _) fun _ => Bool.toNat_le _)) ?_
  · rintro ((x | x) | _)
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩, trivial]
  · rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]; omega
open MoulinUnaided MoulinUnaided.EngineWire Links.Joins.Control Links.Joins in
theorem counted : Counted := fun T N R J Q O α RO F ρ p k m few K₀ κ σ a => by
  have both (t) : Law.Calls (fun _ => true) (p t) (k + m) := Quantum.Early.calls_or (fun x _ => by cases Sum.elim (F.over ρ).isOracle (fun _ => true) x <;> simp)
    (few t).1 (few t).2
  refine ⟨.of_calls fun y => ?_, fun y => ?_⟩ <;> simp only [handing, passes_split, via_bind, via_via]
  · refine Hop.calls_le (n := N * (N * 0)) (Prog.Calls.law (.each fun i => .each fun j => .ite trivial ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩))
      (fun _ => Hop.calls_le (Prog.Calls.law (Prog.Calls.via (o := Early.mark fun x => shared (.inl x)) (k := 1)
        (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (calls_opening (a := 0) (e := 0) (a' := 0) (b' := 0) (fun x => ?_) (fun _ => le_rfl) (fun _ => le_rfl) y)))
        (fun v => Hop.calls_via (k := 1) (few v.table).1 fun x => ?_) le_rfl) (by simp)
    · cases x <;> first | exact le_rfl | exact Bool.toNat_le _
    · cases x
      exacts [⟨(one_mul _).ge, fun _ => trivial⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]
  · refine Program.Quantum.calls_of_le (m' := fun _ => true) (fun _ _ => rfl) ?_
    exact Hop.calls_le (n := N * (N * 2)) (Prog.Calls.law (.each fun i => .each fun j => .ite trivial ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩))
      (fun _ => Hop.calls_le (Prog.Calls.law (Prog.Calls.via (o := fun _ => true) (k := 1) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (all_opening y)))
        (fun v => Hop.calls_via (k := 1) (both v.table) fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) le_rfl) (le_of_eq (by ring))
theorem movingWon : MovingWon := resharingWon
end Graupel.Keygen.Quantum.Joins.Witness
