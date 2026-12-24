import Ml87.Glaze.Centred.Proof.Runs.Controls
-- A copy of `Glaze.Centred.Witness.Approved` at the constants of ML-DSA-87.
/-! # Key generation: what the win and the counts ask of approvals

The other controls on key generation forge with no request to sign, so they would hold as well if the win asked that no party is ever asked to sign. Here a party approves a message under the key. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys Runs
open Finset hiding image
open Gyre.Links (Primitives)
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop}

/-- The approval of `M'` under the key of the record `x`. -/
def approval (x : Record) (A : Mat) (kid : Dig) (M' : Bytes) : Command (types₅ Γ) ⊕ In₅ π Γ :=
  .inl (.sign ⟨⟨Public.pk ((x.rho, A), x.t), Γ.ρ.T, univ, 0⟩, univ, M', kid⟩)
/-- The network forms a record with `t = 0`, has party `i` approve `M'` under its key, and signs `M`. -/
def afterApproval [Inhabited π.sig.Sig] (i : Party Γ.ρ) (M' M : Bytes) : Adversary (scheme₅ π D test True True) (Claimed π Γ) := fun _ =>
  recorded 0 0 0 0 >>= fun y => call (Q := Move (scheme₅ π D test True True)) (.step i 0 (approval { y.1 with t := 0 } y.2.2 y.2.1 M')) >>= fun _ =>
    zeroSigned { y.1 with t := 0 } y.2.2 M >>= fun σ => pure ({ y.1 with t := 0 }, default, M, σ)
/-- **Control: an approval excuses its own message and no other.** If each identity signature passes, this network wins for certain on another message and never on the approved one. It meets
the counts at nine oracle calls and one step, and not at no step. -/
def ApprovalCounts : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.sig.Sig] (D : Draws Γ.Δ Γ.R) test (n : Numbers) Qr R R₀ i M' M, (∀ k m s, π.checks k m s) →
  let A := afterApproval (π := π) (D := D) (test := test) i M' M
  (M' ≠ M → generated ∅ n Qr R R₀ A = 1) ∧ (M' = M → generated ∅ n Qr R R₀ A = 0) ∧ (n.q = 9 → n.qM = 1 → Counted₅ n A) ∧ (n.qM = 0 → ¬ Counted₅ n A)

theorem sat_step {u : Type} {H : Host Γ π u} {M : Model (scheme₅ π D test True True)} {z : Conf π D test True True × u} {i x P} (c : ¬ z.1.log.Corrupt i) (l : Lets M x i z.1.log)
    (h : ∀ a (y : Conf π D test True True × u) o n, y.1.log = z.1.log.add (.step i 0 x o n) → P a y) : Sat (net H M) (call (.step i 0 x)) z P := by
  refine sat_under.2 ?_
  rw [Model.answer, if_pos ⟨c, l⟩]
  exact sat_bind.2 (sat_sample fun _ => sat_bind.2 (sat_true.mono fun _ _ _ => sat_pure.2 (h _ _ _ _ rfl)))
theorem honest_start {K : Crew Γ π} {i} : ¬ (K.start ∅ : Conf π D test True True).log.Corrupt i := by simp [Crew.start, Log.Corrupt]
theorem lets_start {K : Crew Γ π} {R₀ Qa Qs Qr i x A kid M'} :
    Lets (model₅ π D test True True R₀ Qa Qs Qr) (approval x A kid M') i (K.start ∅ : Conf π D test True True).log :=
  ⟨trivial, fun _ _ ⟨_, _, c⟩ => quiet_start _ _ _ _ _ c⟩
theorem approvalCounts : ApprovalCounts := fun Γ π _ D test n Qr R R₀ i M' M all => by
  refine ⟨fun ne => ?_, fun e => ?_, fun a b x => ?_, fun b c => ?_⟩
  · rw [generated, Env.Pr, ← mean_ind_true, Model.game, mean_play]
    refine (congrArg _ (le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
      (le_mean _ fun id _ => le_mean _ fun kem _ => le_mean _ fun c hc => (ind_pos ?_).ge))).trans ENNReal.toReal_one
    obtain ⟨_, -, e⟩ := (sat_ever (P := fun _ => True) (S := fun _ ok => ok) (fun _ _ => trivial) (fun g _ => sat_bind.2 (sat_serve.2 (sat_bind.2 (gives_recorded.sat (by
      refine sat_bind.2 (sat_step honest_start lets_start fun _ y o n log => sat_bind.2 (gives_zeroSigned.sat (sat_pure.2 ?_)))
      refine sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_each fun _ => sat_pure.2 ⟨rfl, rfl⟩).sat (sat_bind.2
        ((sat_accepts ?_).mono fun _ _ ok => sat_pure.2 ⟨ok, fun _ => all .., ?_, fun j run r ⟨_, _, c⟩ _ => ?_⟩)))))))
      · rw [Public.pk, PK.of]; funext k; simp [high_form, modpm]
      · simp [numbered, log, Log.add, Crew.start, approval]
      · simp only [log, Log.add, Crew.start, approval, Finset.toList_empty, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at c
        cases c; exact ne))))) c hc).2.some laws₅
    exact e
  · rw [generated, Env.Pr, ← mean_ind_true, Model.game, mean_play]
    refine (congrArg _ (le_antisymm (mean_le _ fun id _ => mean_le _ fun kem _ => mean_le _ fun c hc => (ind_neg ?_).le) zero_le)).trans ENNReal.toReal_zero
    obtain ⟨_, -, e⟩ := (sat_ever (P := fun _ => True) (S := fun _ ok => ¬ ok) (fun _ _ => trivial) (fun g _ => sat_bind.2 (sat_serve.2 (sat_bind.2 (gives_recorded.sat (by
      refine sat_bind.2 (sat_step honest_start lets_start fun _ y o n log => sat_bind.2 (gives_zeroSigned.sat (sat_pure.2 ?_)))
      refine sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 (sat_true.mono fun _ _ _ => sat_bind.2
        (sat_true.mono fun _ _ _ => sat_pure.2 fun w => w.2.2.2 i 0 _ ⟨o, n, (congrArg (fun l => _ ∈ Log.events l) log).mpr List.mem_cons_self⟩ rfl e))))))))))) c hc).2.some laws₅
    exact e
  · rw [a, b]
    exact ⟨⟨Nat.succ_pos 8, fun _ => ⟨Nat.succ_pos 7, fun _ => ⟨Nat.succ_pos 6, fun _ => ⟨Nat.succ_pos 5, fun _ => ⟨Nat.succ_pos 4, fun _ => ⟨Nat.zero_le _, fun _ =>
        ⟨Nat.succ_pos 3, fun _ => ⟨Nat.succ_pos 2, fun _ => ⟨Nat.succ_pos 1, fun _ => ⟨Nat.succ_pos 0, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ =>
        ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have := (c ((), fun _ => none)).2
    rw [b] at this
    exact absurd (((((this.2 0).2 0).2 0).2 0).2 0).1 (Nat.not_succ_le_zero 0)

end Glaze.Game.Generated
