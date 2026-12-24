import Block.Sets.Witness.Proof
import Block.Sets.Statement.Quantum
import Block.Witness.Quantum
/-! # An adversary with one quantum call meets the counts, and can win -/
noncomputable section
namespace Block.Sets.Quantum.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function _root_.Quantum
open IdealSigner (Oracle)
open MoulinUnaided (law_mono)
open MoulinTracked.Signer (lines18)
open Block.Sets.Witness
open Block.Witness hiding caps table forger keygen go look round vow oracle name Relay Can can_oracle Still protects line bears party fixed_verify mem_then mem_true adv_pos At
open Block.Quantum.Witness (oneSlot both mass_both)
attribute [local instance] lines18
variable [U : Rules]

/-- One call of H in superposition over two points, and then the forger of the classical witness. -/
def probing (msg : Bytes) : Forger caps := ⟨oneSlot, both, fun i =>
  .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2)) (after (forger msg i) .ret)⟩
/-- It meets the counts and wins with a positive chance, and the circuit around it keeps the slot of the call, so it does not meet the count 0. -/
def Probes : Prop := ∀ [Rules] msg, Counts caps (probing msg) 1 1 4 14 ∧ 0 < forgery caps {1} (probing msg).shadow ∧
  ∀ n, ¬ (circuit caps {1} (probing msg) 4 14).Caps BlockSigner.Call.isOracle 1 0 1 n
section
variable {c : Move (scheme caps) → Bool} {a b : ℕ} (ha : ∀ z, (c (.oracle z)).toNat ≤ a) (hb : ∀ y, y.isOracle = false → (c y).toNat ≤ b)
open Prog.Calls
include hb in
theorem calls_keygen : keygen.Calls c (14 * b) := by
  have m (y : Move (scheme caps)) (h : y.isOracle = false) : (Common.call y : Relay _).Calls c b := (Prog.Calls.call _).mono (hb y h)
  have g (n x) : (go n x).Calls c b := (m _ rfl).map
  have l (y) : (look y).Calls c b := m _ rfl
  have r (n x p) : (round n x p).Calls c (2 * b) := bind_le (g n x) (fun _ => bind_le (l _) (fun _ => pure _ 0) le_rfl) (by omega)
  have v (n x p) : (vow n x p).Calls c (3 * b) :=
    bind_le (g n _) (fun _ => bind_le (l _) (fun _ => bind_le (g n _) (fun _ => pure _ 0) le_rfl) le_rfl) (by omega)
  exact bind_le (m _ rfl).map (fun _ => bind_le (r ..) (fun _ => bind_le (r ..) (fun _ => bind_le (v ..) (fun _ => bind_le (r ..)
    (fun _ => bind_le (v ..) (fun _ => bind_le (g ..) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl) (by omega)
include ha hb in
theorem calls_forger (msg i) : (forger msg i).Calls c (4 * a + 14 * b) := by
  have o (z) : (oracle z).Calls c a := (Prog.Calls.call _).mono (ha z)
  refine bind_le (calls_keygen hb) (fun _ => bind_le (o _) (fun _ => bind_le (a := a + a) ?_
    (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) le_rfl) le_rfl) (by omega)
  exact bind_le (o _) (fun _ => bind_le (o _) (fun _ => pure _ 0) le_rfl) (by omega)
end
theorem shadow_probing (msg i) : ∃ p : Relay (Bool → ZMod 2), Live.Marked Move.isOracle p ∧
    (probing msg).shadow i = p >>= fun _ => forger msg i :=
  ⟨every (S := oneSlot) fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun o => .ret ((o 0).val : ZMod 2),
    Live.marked_every fun _ => ⟨rfl, fun _ => trivial⟩,
    congrArg (Prog.bind _) (funext fun _ => (shadow_after ..).trans (bind_ret _))⟩
theorem counts_probing (msg) : Counts caps (probing msg) 1 1 4 14 := by
  refine ⟨⟨mass_both, fun i => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, caps_after.2 (Law.spends_of_calls
    (calls_forger (a := 1) (b := 0) (fun _ => le_rfl) (fun y h => by simp [h]) msg i).law le_rfl fun _ _ _ => trivial)⟩⟩, fun i => ?_⟩
  obtain ⟨p, m, e⟩ := shadow_probing msg i
  rw [e]; clear e
  induction p with
  | ret => exact (calls_forger (a := 0) (b := 1) (fun _ => le_rfl) (fun y _ => Bool.toNat_le _) msg i).law
  | draw => exact m.elim
  | ask x k ih => exact ⟨by simp [m.1], fun r => law_mono (ih r (m.2 r)) (by simp [m.1])⟩
theorem keeps (msg n) : ¬ (circuit caps {1} (probing msg) 4 14).Caps BlockSigner.Call.isOracle 1 0 1 n :=
  fun u => absurd (u.2 ()).2.1 (not_le.2 (card_pos.2 (singleton_nonempty _)))
theorem can_marked {α : Type} {p : Relay α} (n : Live.Marked Move.isOracle p) (c : Config (scheme caps)) :
    Can table p c fun _ c' => c' = c := by
  induction p with
  | ret => exact .pure rfl
  | draw => exact n.elim
  | ask x k ih =>
    obtain ⟨h, n⟩ := n
    cases x <;> cases h
    exact .bind ((can_oracle _).mono fun _ _ ⟨_, e⟩ => by subst e; exact ih _ (n _))
theorem wins (msg) : 0 < forgery caps {1} (probing msg).shadow := lt_of_lt_of_le (adv_pos (win := (model caps).unanswered 4) fun i c A => by
  have C : Still runs0 := ⟨List.mem_singleton_self _, by simp⟩
  obtain ⟨p, m, e⟩ := shadow_probing msg i
  rw [e]
  refine .bind ((can_marked m c).mono ?_); rintro - _ rfl
  refine .bind ((sure_keygen A).can.mono ?_)
  rintro _ c ⟨rfl, B, -, A⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ _ ⟨rfl, rfl⟩
  refine .bind ((sure_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).can.mono ?_); rintro _ _ ⟨-, rfl⟩
  refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
  refine .pure ?_
  have new : (model caps).New c.log c.log.Answered true 4 ⟨hold0, msg, sig0 0⟩ := fun h l ⟨r, _, e, _⟩ => by
    obtain rfl := line C A.told l
    refine absurd e (not_le.2 (bears fun x p => p.elim (fun ⟨y, p⟩ => ?_) fun p => ?_).1)
    · obtain ⟨n, -, p⟩ := party.1 p; simpa using ((A.told.noted ..).1 p).2
    · exact by_contra fun b => p ⟨party.2 trivial, fun q => b (A.told.corrupt ▸ (party.1 q).1)⟩
  exact mem_then True (mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, protects C A.told (List.mem_singleton_self _) _⟩))
    (mem_true ⟨trivial, new⟩)) (((Common.Threshold.Refused.Proof.bearingPlain _ _ _ _ (model caps)).2.2.2 _ {1} 4).1 _).2.1
omit U in
theorem probes : Probes := fun msg => ⟨counts_probing msg, wins msg, keeps msg⟩
end Block.Sets.Quantum.Witness
