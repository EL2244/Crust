import Block.Witness.ManyKeys
import Block.Witness.Quantum
import Block.Statement.ManyQuantum
/-! # A quantum forger under the second key -/
noncomputable section
namespace Block.Quantum.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Witness _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (law_mono)
open MoulinTracked.Signer (Kit)
set_option linter.unusedSectionVars false
variable [kit : Kit]

/-- It names a first try of key generation and leaves it alone, calls `H` once in superposition, and plays `forger` on a second try. -/
def probingLater (msg : Bytes) : ManyForger 2 caps := ⟨oneSlot, both, fun i => .ask (.ideal none (.inl (.name 9 gen named0))) fun _ =>
  .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (after ((forger msg i).via toMany) .ret)⟩
omit kit in
/-- **A quantum adversary meets the counts and wins under the key of a second try** with a positive chance, at any kit. It has one quantum
call, four classical calls and 15 other moves. -/
def ProbesLater : Prop := ∀ [Kit] msg, (probingLater msg).Caps Move.isOracle 1 1 1 4 ∧ Sends Move.isOracle (probingLater msg).shadow 15 ∧
  0 < forgeryMany 2 caps {1} (probingLater msg).shadow

theorem shadow_later (msg) : (probingLater msg).shadow = fun x =>
    call (Move.ideal (S := many 2 caps) none (.inl (.name 9 gen named0))) >>= fun _ => ((probing msg).shadow x).via toMany := by
  funext i
  refine congrArg (Prog.ask _) (funext fun _ => ?_)
  show every _ >>= _ = Prog.via _ (every _ >>= _)
  simp only [every, via_bind, via_map, via_each, shadow_after, bind_ret]
  rfl
theorem law_toMany {α : Type} {o : Move (scheme caps) → Bool} {o' : Move (many 2 caps) → Bool}
    (h : ∀ x, (toMany x).Calls o' (o x).toNat) {p : Relay α} {n} (c : Law.Calls o p n) : Law.Calls o' (p.via toMany) n := by
  induction p generalizing n with
  | ret => trivial
  | draw d k ih => exact fun b m => ih b (c b m)
  | ask x k ih =>
    have := h x
    cases x <;> exact ⟨this.1.trans c.1, fun r => law_mono (ih r (c.2 r)) (Nat.sub_le_sub_left this.1 _)⟩
omit kit in
theorem probesLater : ProbesLater := fun msg => by
  have off (x) : Law.Calls Off ((probing msg).shadow x) 0 := by
    obtain ⟨p, m, e⟩ := shadow_probing msg x
    rw [e]; clear e
    induction p with
    | ret => exact (avoids msg x).law
    | draw => exact m.elim
    | ask y k ih => obtain ⟨h, m⟩ := m; cases y <;> cases h; exact ⟨(off_oracle _).1, fun r => law_mono (ih r (m r)) (Nat.zero_le _)⟩
  refine ⟨⟨mass_both, fun i => ⟨Nat.zero_le _, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, caps_after.2 (Law.spends_of_calls
    (law_toMany (o := Move.isOracle) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (calls_forger (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) msg i).law) le_rfl fun _ _ _ => trivial)⟩⟩⟩, fun i => ?_, ?_⟩
  · rw [shadow_later]
    exact ⟨show 1 ≤ 15 by decide, fun _ => law_toMany (o := fun x => !x.isOracle) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) ((counts_probing msg).2 i)⟩
  · rw [shadow_later]
    exact (probes.1 msg).2.2.trans_eq (Many.Sim.pr ((plays_later off).bind fun ⟨a, w⟩ ⟨b, r⟩ ⟨e, t⟩ => by cases e; exact t.goal _) _).symm
end Block.Quantum.Witness
