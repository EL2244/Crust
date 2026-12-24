import Glaze.Game.Proof.Generated.WireClosed
import Glaze.Game.Proof.Generated.WireRunsWorld
/-! # Key generation on signatures and a KEM: what the win and the counts ask of approvals

The other controls on key generation forge with no request to sign, so they would hold as well if the win asked that no party is ever asked to sign. Here a party approves a message under the key. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop}

/-- The approval of `M'` under the key of `pretender`. -/
def approval (tag : Tag Γ.ρ) (M' : Bytes) : Command (types₅ Γ) ⊕ In₆ π := let z : Ident Γ.ρ := ⟨fun _ => {}, 0, 0, 0⟩
  .inl (.sign ⟨⟨z.k.pk, Γ.ρ.T, univ, 0⟩, univ, M', z, tag⟩)
/-- The network has party `i` approve `M'` under this key, and then signs `M`. -/
def afterApproval [Inhabited π.sig.Sig] (i : Party Γ.ρ) (tag : Tag Γ.ρ) (M' M : Bytes) : Adversary (scheme₆ π test) (Claimed π) := fun x =>
  call (Q := Move (scheme₆ π test)) (.step i 0 (approval tag M')) >>= fun _ => pretender M x
/-- **Control: an approval excuses its own message and no other.** If each signature passes, this network wins for certain on another message and never on the approved one. It meets the
counts at four oracle calls and one step, and not at no step. -/
def ApprovalCounts : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test (n : Numbers) Qr R R₀ i tag M' M, (∀ k m s, π.checks k m s) → 1 ≤ R →
  let A := afterApproval (π := π) (test := test) i tag M' M
  (M' ≠ M → generated₆ test ∅ n Qr R R₀ A = 1) ∧ (M' = M → generated₆ test ∅ n Qr R R₀ A = 0) ∧ (n.q = 4 → n.qM = 1 → Counted₆ n A) ∧ (n.qM = 0 → ¬ Counted₆ n A)

theorem sat_approval {R₀ Qa Qs Qr i tag M' state shared} {T : Tab (Hashes₆ Γ)} {P}
    (h : ∀ a (y : Config (scheme₆ π test) × Tab (Hashes₆ Γ)) o n, y.1.log.events = [.step i 0 (approval tag M') o n] → P a y) :
    Runs.Sat (Common.under (ro laws₆) (modelOn test _ _ _ R₀ Qa Qs Qr).answer) (call (.step i 0 (approval tag M')))
      (⟨⟨(), (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩, state, shared⟩, T) P := by
  refine Runs.sat_under.2 ?_
  rw [Model.answer, if_pos ⟨by simp [Log.Corrupt], trivial, fun _ _ ⟨_, _, c⟩ => by simp at c⟩]
  exact Runs.sat_bind.2 (Runs.sat_true.mono fun _ _ _ => Runs.sat_bind.2 (Runs.sat_true.mono fun r _ _ => Runs.sat_pure.2 (h _ _ r.1.1.1 r.1.1.2 (by simp [Log.add]))))
theorem approvalCounts : ApprovalCounts := fun Γ π _ test n Qr R R₀ i tag M' M all one => by
  have look (b) (T : Tab (Hashes₆ Γ)) : Runs.Sat (ro laws₆) (call (.inl (.inl (.inl b)))) T fun o T' => True ∧
      Runs.Keeps (fun z => T (.inl (.inl z))) (fun z => T' (.inl (.inl z))) ∧ T' (.inl (.inl (.inl b))) = some o :=
    Runs.sat_call.2 fun r hr => ⟨trivial, fun _ _ e => (Runs.ro_keeps hr).1 _ _ e, (Runs.ro_keeps hr).2.1⟩
  have ends (T) : Runs.Sat (ro laws₆) ((modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game ∅ (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R)
      (afterApproval (π := π) i tag M' M)) T fun b _ => b ↔ M' ≠ M := by
    refine Runs.sat_bind.2 (Runs.sat_true.bind fun ⟨pub, state, shared⟩ T _ => Runs.sat_serve.2 (Runs.sat_bind.2 (sat_approval fun _ y o k log => ?_)))
    refine Runs.sat_forge (Γ := Γ) (tab := fun z : Config (scheme₆ π test) × Tab (Hashes₆ Γ) => fun y => z.2 (.inl (.inl y)))
      (I := fun z => z.1.log.events = [.step i 0 (approval tag M') o k]) (fun b s i => Runs.sat_under.2 (Runs.sat_map.2 ((look b s.2).mono fun _ _ c => ⟨i, c.2⟩)))
      log fun c z e zero => Runs.sat_pure.2 ?_
    refine (Runs.gives_each fun _ => Runs.sat_pure.2 ⟨rfl, rfl⟩).bind fun _ _ ⟨ok, same⟩ => ?_
    subst ok same
    refine (Runs.sat_accepts (Γ := Γ) (tab := fun T : Tab (Hashes₆ Γ) => fun y => T (.inl (.inl y))) (I := fun _ => True)
      (fun b T _ => look b T) trivial ?_ zero).bind fun _ _ ok => Runs.sat_pure.2
        ⟨fun w => w.2.2.2 i 0 _ ⟨o, k, (congrArg (_ ∈ ·) e).mpr List.mem_cons_self⟩ rfl, fun ne => ⟨ok, fun _ => all .., ?_, fun j run q ⟨_, _, m⟩ _ => ?_⟩⟩
    · rw [Public.pk, PK.of]
      funext i; simp [high_form, modpm]
    · refine ((card_filter_le ..).trans ((List.toFinset_card_le _).trans ((List.length_map _).le.trans ((List.length_filterMap_le ..).trans ?_)))).trans one
      simp [unsigned, e]
    · rw [e, List.mem_singleton] at m
      cases m; exact ne
  refine ⟨fun ne => ?_, fun e => ?_, fun a b x => ?_, fun b c => ?_⟩
  · rw [generated₆, Env.Pr, Env.law_true]
    refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_one
    exact (mean_congr _ fun T _ => (mean_congr _ fun r hr => ind_pos ((ends T r hr).2 ne)).trans (mean_const ..)).trans (mean_const ..)
  · rw [generated₆, Env.Pr, Env.law_true]
    refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_zero
    exact (mean_congr _ fun T _ => (mean_congr _ fun r hr => ind_neg fun w => (ends T r hr).1 w e).trans (mean_const ..)).trans (mean_const ..)
  · rw [a, b]
    exact ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.succ_pos 3, fun _ => ⟨Nat.succ_pos 2, fun _ => ⟨Nat.succ_pos 1, fun _ => ⟨Nat.succ_pos 0, fun _ => trivial⟩⟩⟩⟩⟩,
      ⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩⟩
  · have := (c ((), fun _ => none)).2
    rw [b] at this
    exact absurd this.1 (Nat.not_succ_le_zero 0)

end Glaze.Game.Generated
