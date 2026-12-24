import JointTest.Witness.Idle
import Pingo.Calls.Statement
/-! # Pingo: what a signer takes, and what excuses a message

The honest runs play one pool and one approval. The claims here hold in each state: a signer takes further approvals and pools of each allowed size, and a
complete content needs a Reveal of each honest member on this content, under its own approval of the message. The last claims fix the caps, the factor for the rate, one reduction and the first states. -/
noncomputable section
namespace Pingo.Witness.Taken
open Finset Function Common Common.Threshold Pingo.Coin

/-- **A signer takes each approval and each pool of 1 to `2¹⁶` attempts**, whatever it approved or began before. -/
def Takes : Prop := ∀ (Γ : Family) p i n (s : Desk Γ),
  (∀ r, r.share = holding p → r.aux = none → r.msg.1.length ≤ 255 →
    s.step p i n (.inl (.sign r)) = .inl { s with approved := update s.approved n (some (r.signers, r.msg)) }) ∧
  ∀ (L : Layout Γ) j, L.S j = i → 1 ≤ L.blocks.val * L.size → L.blocks.val * L.size ≤ 2 ^ 16 → (s.step p i n (.inl (.other (some L)))).isRight
/-- **What excuses a message.** A content is complete only if each honest member bound this content, a move binds only the party that takes it, and
a binding names an approval of the content's message. -/
def Excuses : Prop := ∀ Γ : Family, (∀ C B (x : Content Γ) j, x.Complete C B → x.L.S j ∉ C → (x.L.S j, x) ∈ B) ∧
  (∀ (κ : Arith Γ) desk y a, ∀ z ∈ Contents.bindings (whole κ) (·.plain) desk y a, ∃ n m, y = .step z.1 n (.inr m) ∧ (desk z.1).Binds n m.plain z.2) ∧
  ∀ (d : Desk Γ) n y x, d.Binds n y x → ∃ k cm sum D, y = .reveal k x.b cm sum ∧ d.approved k = some (D, x.msg)
/-- **The caps admit their numbers**, for `h` signers and `p` provers that count as honest. -/
def Admits : Prop := ∀ h p, Budget.Capped ⟨2 ^ 128, 2 ^ 80, h * 2 ^ 62, 2 ^ 77, 2 ^ 72, p * 2 ^ 64, h * 2 ^ 64⟩ h p
/-- **The factor for the rate is at most 1.131**, as `Calls.InBits` asks. -/
def Factors : Prop := ∀ ρ, Rate.factor ρ ≤ 1.131
/-- **A test that never accepts has no advantage** against MLWE with continuous errors, through the reduction for a key on a ramp. -/
def Idle : Prop := ∀ (ρ : Row) (K : Ramp) (U : Finset (Fin ρ.N)) a D, (∀ o x t, Leaves Not (D o x t)) → Ramp.advantage (K := K) U a D = 0
/-- **In the game at complete contents the adversary begins with the states of the corrupt parties.** One that makes no move wins exactly if its output on
these states is valid and no content is complete without a binding. -/
def Begins : Prop := ∀ (Γ : Family) (κ : Arith Γ) (C : Finset (Party Γ)) (out : _ → Forgery (types Γ)),
  Refused.game (whole κ) (·.plain) (·.state.desk) C (fun v => pure (out v)) = (whole κ).setup >>= fun d =>
    let f := out (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)
    (· ∧ ¬ ∃ x : Content Γ, x.msg = f.msg ∧ x.Complete C ∅) <$>
      (Model.static fun _ => Γ.row.f).valid (Log.voided (S := whole κ) ⟨d.1, C.toList.map .corrupt⟩) 4 f

theorem takes : Takes := fun Γ p i n s =>
  ⟨fun r h₁ h₂ h₃ => by rw [Desk.step, if_pos ⟨h₁, h₂, by omega⟩], fun L j h₁ h₂ h₃ => by rw [Desk.step, dif_pos ⟨⟨j, h₁⟩, h₂, h₃⟩]; rfl⟩
theorem excuses : Excuses := fun Γ => by
  refine ⟨fun _ _ _ j h => h j, fun κ desk y a z hz => ?_, fun _ _ _ _ ⟨k, cm, sum, _, _, _, _, e, h, _⟩ => ⟨k, cm, sum, _, e, h⟩⟩
  unfold Contents.bindings at hz
  split at hz
  · obtain ⟨rfl, h⟩ := hz
    exact ⟨_, _, rfl, h⟩
  · exact hz.elim
theorem admits : Admits := fun _ _ => by simp only [Budget.Capped, le_refl, and_self]
theorem factors : Factors := fun ρ => by
  have : (Rate.factors.lookup (ρ.N, ρ.active)).getD 0 ≤ 1131 := by
    cases e : Rate.factors.lookup (ρ.N, ρ.active) with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨l, l', e, -⟩ := List.lookup_eq_some_iff.1 e
      exact (by decide : ∀ x ∈ Rate.factors, x.2 ≤ 1131) (_, v) (e ▸ List.mem_append_right _ List.mem_cons_self)
  rw [Rate.factor, div_le_iff₀ (by norm_num)]
  exact (Nat.cast_le.2 this).trans (by norm_num)
theorem idle : Idle := fun ρ K U a D h => by
  have no (M b) : Leaves Not ((Ramp.dealer D).reduce U a M b) := by
    unfold Ramp.Reader.reduce
    split_ifs
    · exact fun _ _ _ => h ..
    · exact not_false
  rw [Ramp.advantage, Glaze.Game.continuousMlwe, JointTest.Witness.never, JointTest.Witness.never, sub_zero, abs_zero] <;> exact fun _ _ _ => no ..
theorem begins : Begins := fun Γ κ C out => by
  unfold Refused.game
  exact congrArg (_ >>= ·) (funext fun d => rfl)
end Pingo.Witness.Taken
