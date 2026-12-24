-- Counterpart under static corruption: `MoulinHelped.Proof.Soundness.ChainLock`.
import MoulinHelped.Adaptive.Static.Proof.FlowStage
import MoulinHelped.Adaptive.Static.Proof.Soundness.ChainStage
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {w : World G}

def Stop.Checked (P : Plan) (t : Task G) (out : Outputs Affine) (r₃ : Broadcast G) (l : List OpenedRelation) (γ : List (Broadcast G)) : Prop :=
  P.checkStage t out r₃ l (γ.map fun r => (r, r.list)) = some (.inl (.lock t.parties (P.ended t out r₃)))

theorem Stop.lock_of_pass (hw : w.Sane ρ) {c : ℕ} {a : PrepRun G} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    {r : Broadcast G} {l : Party G → Vals} {κ : PrepResult G} (h1 : w.runs[c]? = some a) (hk : a.wait = some k)
    (hκ : k r l = .done κ) (hk0 : a.transcript.task.slots = 0) (hnew : a.transcript.task.receivers = ∅) : ∃ out seen γ, (ρ a.transcript.task).trace a.transcript = some (out, seen, γ) ∧
      Stop.Checked (ρ a.transcript.task) a.transcript.task out (a.transcript.reply 3) seen γ := by
  obtain ⟨s, hs⟩ := (hw.runs c a h1).wait k hk
  simp only [steps] at hs
  obtain ⟨σ, hσ, -⟩ := (member_fly hk0).1 ⟨k, hs⟩
  have hd : ((ρ a.transcript.task).party a.transcript.task a.party).after (a.transcript.gots ++ [(r, l)]) = .done κ := by
    rw [PartySteps.after_append, hs]
    show (k r l).after [] = _
    rw [PartySteps.after_nil, hκ]
  have h2 := (member_done hk0).1 hd
  obtain ⟨g₁, g₂, g₃, γ', out, seen, γc, hγ, hr, hc⟩ := Stop.stage_lock_of_snoc hnew hσ h2
  have hrev : a.transcript.past.reverse = g₁.1 :: g₂.1 :: g₃.1 :: γ'.map (·.1) := by
    have := congrArg (List.map (·.1)) hγ
    simpa [Transcript.gots, List.map_map, Function.comp_def] using this
  have hlen : 3 ≤ a.transcript.past.length := by
    have := congrArg List.length hrev
    simp at this
    omega
  have hr3 : a.transcript.reply 3 = g₃.1 := by simp [Transcript.reply, hrev]
  have hsuf : ∀ x ∈ γ', x = (x.1, x.1.list) := by
    intro x hx
    have : x ∈ a.transcript.gots := by rw [hγ]; simp [hx]
    simp only [Transcript.gots, List.mem_map] at this
    obtain ⟨y, -, rfl⟩ := this
    rfl
  obtain ⟨m, hm⟩ := Stop.reach_suffix γ' _ _ _ _ hr
  have hid : (γc.map (·.1)).map (fun r => (r, r.list)) = γc := by
    simp only [List.map_map]
    conv_rhs => rw [← List.map_id γc]
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ γ' := by
      simp only at hm
      rw [hm] at hx
      exact List.mem_of_mem_drop hx
    exact (hsuf x hx').symm
  refine ⟨out, seen, γc.map (·.1), ?_, ?_⟩
  · simp only [Plan.trace, if_pos hlen, hr3, hrev, List.drop_succ_cons, List.drop_zero]
    show walk _ _ (squares (ρ a.transcript.task) g₃.1) (γ'.map (·.1)) = _
    rw [walk_reach', hr]
    rfl
  · simp only [Stop.Checked, hid, hr3]
    exact hc
theorem Stop.checked_length {P : Plan} {t : Task G} {out : Outputs Affine} {r₃ : Broadcast G} {l : List OpenedRelation}
    {γ : List (Broadcast G)} (h : Stop.Checked P t out r₃ l γ) : γ.length = 6 := by
  obtain ⟨⟨g₀, g₁, g₂, g₃, g₄, g₅, e, -⟩, -, -⟩ := checkStage_lock h
  have := congrArg List.length e
  simpa using this
end MoulinHelped.Adaptive
