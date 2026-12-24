import Ml87.Glaze.Centred.Proof.Engined.Lifted
import Ml87.Glaze.Centred.Witness.Approved
-- A copy of `Glaze.Centred.Witness.ApprovedWire` at the constants of ML-DSA-87.
/-! # Key generation on real messages: what the win and the counts ask of approvals

The control of `Witness/Approved` in the game of `Engined.OnMessages`, `Closed` and `InNumbers`, so steps of honest parties run and are logged there too. -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys Runs
open Finset hiding image
variable {Γ : Setting} {π : Coined} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop}

/-- The network has party `i` approve `M'` under the key of the record of zeros, and signs `M`. -/
def approving [Inhabited π.sig.Sig] (i : Party Γ.ρ) (M' M : Bytes) : Prog (Move (scheme₀ π D test)) Move.Reply (Claimed π.toPrimitives Γ) :=
  let hash (b : Bytes) : Prog (Move (scheme₀ π D test)) Move.Reply Out := call (Q := Move (scheme₀ π D test)) (.oracle (.inl (.inl (.inl (.inl b)))))
  call (Q := Move (scheme₀ π D test)) (.oracle (.inl (.inr (.matrix 0)))) >>= fun A : Mat =>
    call (Q := Move (scheme₀ π D test)) (.step i 0 (approval ⟨0, 0, 0, 0, 0, 0⟩ A 0 M')) >>= fun _ => digest hash (Public.pk ((0, A), 0)) M >>= fun mu =>
      hash (mu ++ w1Encode 0) >>= fun y => pure (⟨0, 0, 0, 0, 0, 0⟩, default, M, ⟨take 64 y, 0, fun _ => false⟩)
/-- The reply that stands for a refusal. -/
def refusal : (y : Move (scheme₀ π D test)) → y.Reply
  | .oracle z => (laws₀ z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
/-- **Control: an approval excuses its own message and no other**, on real messages. The network meets the counts at four oracle calls and `qM = 2`, which is one move, and not at no move. -/
def ApprovalCounts : Prop := ∀ (Γ : Setting) (π : Coined) [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R R₀ cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ cap)) r i M' M, (∀ k m s, π.checks k m s) → let K := rest π D test ∅ n Qr R R₀ cap
  let A : MoulinUnaided.EngineWire.Attacker K.face Φ _ := fun _ => (approving i M' M).via fun y =>
    (·.getD (refusal y)) <$> call (MoulinUnaided.EngineWire.Move.base (F := K.face) (Γ := Φ) (.inl y))
  (M' ≠ M → forgery r A = 1) ∧ (M' = M → forgery r A = 0) ∧ (n.q = 4 → n.qM = 2 → Counted A) ∧ (n.qM = 0 → ¬ Counted A)

theorem approvalCounts : ApprovalCounts := fun Γ π _ D test n Qr R R₀ cap Φ r i M' M all => by
  intro K A
  have ora {g z w} : Gives (Common.under (fix g) K.answer) (call (Q := Move (scheme₀ π D test)) (.oracle z)) w (g z) := sat_under.2 (sat_map.2 ((gives_fix g z).sat ⟨rfl, rfl⟩))
  have ends (T) : Sat (ro laws₀) ((· = true) <$> Hop.play K.init K.answer K.last fun _ => approving i M' M) T fun b _ => b ↔ M' ≠ M := by
    refine (sat_ever (P := fun _ => True) (S := fun _ b => b ↔ M' ≠ M) (fun _ _ => trivial) fun g _ => ?_).mono fun _ _ e => (e.2.some laws₀).elim fun _ c => c.2
    refine sat_map.2 (sat_bind.2 (sat_map.2 (sat_true.mono fun x _ _ => sat_bind.2 (sat_serve.2 (sat_bind.2 (ora.sat (sat_bind.2 (sat_under.2 ?_))))))))
    show Sat (fix g) ((model₀ π D test R₀ n.Qa n.Qs Qr).answer (.step i 0 _) _) _ _
    rw [Model.answer, if_pos ⟨by simp [Log.Corrupt], trivial, fun _ _ ⟨_, _, c⟩ => by simp at c⟩]
    refine sat_bind.2 (sat_true.mono fun _ _ _ => sat_bind.2 (sat_true.mono fun y _ _ => sat_pure.2 ?_))
    simp only [digest, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine sat_bind.2 (ora.sat (sat_bind.2 (ora.sat (sat_bind.2 (ora.sat (sat_pure.2 (sat_map.2 (sat_via.2 ?_))))))))
    have e : (fun (z : Hash₅ Γ π.toPrimitives) (t : Unit) => lawWith (fix g) (call (R := Hashes₀ π Γ) (.inl z)) t) = fix fun z => g (.inl z) :=
      funext₂ fun _ _ => lawWith_call ..
    refine e ▸ sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_each fun _ => sat_pure.2 ⟨rfl, rfl⟩).sat (sat_bind.2
      ((sat_accepts (g := fun z => g (.inl z)) ?_).mono fun _ _ ok => sat_pure.2 ((@decide_eq_true_iff _ (propDecidable _)).trans
        ⟨fun w => w.2.2.2 i 0 _ ⟨_, _, List.mem_cons_self⟩ rfl, fun ne => ⟨ok, fun _ => all .., ?_, fun j run q ⟨_, _, c⟩ _ => ?_⟩⟩))))))))
    · rw [Public.pk, PK.of]; funext k; simp [high_form, modpm]
    · simp [numbered, log₅, Log.add, approval]
    · simp only [log₅, Log.add, approval, Finset.toList_empty, List.map_nil, List.map_cons, List.mem_singleton] at c
      cases c; exact ne
  have lift := OnWire.Lifted.embedsW K (rules r) Φ (fun _ => approving i M' M) refusal
  refine ⟨fun ne => lift.trans ?_, fun e => lift.trans ?_, fun a b x => ?_, fun b c => ?_⟩
  · rw [Env.Pr, Env.law_true]
    exact (congrArg ENNReal.toReal ((mean_congr _ fun T _ => (mean_congr _ fun r hr => ind_pos ((ends T r hr).2 ne)).trans (mean_const ..)).trans (mean_const ..))).trans ENNReal.toReal_one
  · rw [Env.Pr, Env.law_true]
    exact (congrArg ENNReal.toReal ((mean_congr _ fun T _ => (mean_congr _ fun r hr => ind_neg fun w => (ends T r hr).1 w e).trans (mean_const ..)).trans (mean_const ..))).trans
      ENNReal.toReal_zero
  · rw [a, b]
    exact ⟨⟨Nat.succ_pos 3, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.succ_pos 2, fun _ => ⟨Nat.succ_pos 1, fun _ => ⟨Nat.succ_pos 0, fun _ => trivial⟩⟩⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩⟩
  · have := (c ((((), fun _ => none)), MoulinUnaided.Engine.Shared.noStr)).2
    rw [b] at this
    exact absurd (this.2 none).1 (Nat.not_succ_le_zero 0)

end Glaze.Game.Generated.Engined
