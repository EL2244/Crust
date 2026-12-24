import MoulinUnaided.Witness.Quantum
import MoulinUnaided.Proof.QuantumWire.Top
/-! # The premises on quantum adversaries on real messages can be met, and the counts can fail -/
noncomputable section
namespace MoulinUnaided.QuantumWire.Witness
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Witness _root_.Quantum
open MoulinUnaided.Quantum.Witness (oneSlot both mass_both)
open Common.Channels.Quantum (quantumMove)

/-- One layer over two inputs, which calls `H` at one and the hash `G` of commitments at the other. Then party 0 coordinates a request. -/
def probing (f : Functions) (c : rounds.Cx) : Forger f caps := ⟨oneSlot, both, fun _ =>
  .layer {0} (fun x => if x then .ask (.oracle (.hash [])) fun o => .ret ((o 0).val : ZMod 2)
    else .ask (.ideal none (.inr (.G c 0 default))) fun y => .ret (y.elim 0 fun y => ((y.1 0).val : ZMod 2)))
    (.ask (.step 0 0 (.inl (.coordinate (request key0 [])))) fun _ => .ret ⟨hold0, [], sig0 0⟩)⟩
/-- **A quantum adversary on real messages meets all premises**, with one quantum call in one layer and one step. Control: it does
not meet the count of no quantum call, nor that of no step. -/
def Probes : Prop := ∀ f c, Inside f caps (probing f c) 2 1 1 1 0 1 ∧ Quantum.Sized caps 1 1 0 1 ∧
  (∀ n h M, ¬ Counts f caps (probing f c) n 0 1 h M) ∧ ∀ q d h M, ¬ Counts f caps (probing f c) 0 q d h M
def rest (f : Functions) : Prog (Move (Real (protocol caps) (suite f))) Move.Reply (Forgery τ) :=
  .ask (.step 0 0 (.inl (.coordinate (request key0 [])))) fun _ => .ret ⟨hold0, [], sig0 0⟩
theorem calls_probing {f c} {o : Move (Real (protocol caps) (suite f)) → Bool} (ho : ∀ x, quantumMove (τ := τ) x → o x = false) (w) :
    ((probing f c).shadow w).Calls o 1 := by
  show Prog.Calls _ (every (S := oneSlot) _ >>= fun _ => rest f) 1
  refine Prog.Calls.bind_le (a := 0) (b := 1) ((Prog.Calls.each (a := 0) fun _ => ?_).bind_le (b := 0)
    (fun _ => Prog.Calls.pure _ 0) (by simp)) (fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩) le_rfl
  beta_reduce
  split_ifs <;> exact ⟨by rw [ho _ rfl]; rfl, fun _ => trivial⟩
theorem probes : Probes := fun f c => by
  refine ⟨⟨rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩, ⟨⟨mass_both, fun _ => ⟨fun x => ?_, le_rfl, le_rfl, le_rfl, fun _ => trivial⟩⟩,
    fun w => (calls_probing (fun x h => by simp [h]) w).law, calls_probing fun x h => ?_⟩, by norm_num⟩,
    ⟨rfl, by decide, by decide, by decide, le_rfl, by norm_num, by norm_num⟩, fun _ _ _ u => ?_, fun _ _ _ _ u => ?_⟩
  · cases x <;> exact ⟨rfl, one_pos, fun _ => trivial⟩
  · cases x <;> first | rfl | cases h
  · exact absurd (u.1.2 ((), fun _ => none)).2.1 (not_le.2 (Finset.card_pos.2 (Finset.singleton_nonempty _)))
  · have key {α β : Type} {k : α → Prog (Move (Real (protocol caps) (suite f))) Move.Reply β} {o} (no : ∀ a, ¬ (k a).Calls o 0)
        (p : Prog (Move (Real (protocol caps) (suite f))) Move.Reply α) (some : Live.Marked (quantumMove (τ := τ)) p) : ¬ (p >>= k).Calls o 0 := by
      induction p with
      | ret a => exact no a
      | draw => exact some.elim
      | ask x g ih =>
        have : Nonempty x.Reply := by
          rcases x with y | _ | _ | _
          exacts [⟨table y⟩, ⟨none⟩, ⟨none⟩, ⟨none⟩]
        exact fun v => ih this.some (some.2 _) (Nat.zero_sub _ ▸ v.2 this.some)
    refine key (k := fun _ => rest f) ?_ (every (S := oneSlot) _) (Live.marked_every fun x => ?_) (u.2.2 ((), fun _ => none))
    · exact fun _ v => absurd v.1 (Nat.not_succ_le_zero 0)
    cases x <;> exact ⟨rfl, fun _ => trivial⟩
end MoulinUnaided.QuantumWire.Witness
