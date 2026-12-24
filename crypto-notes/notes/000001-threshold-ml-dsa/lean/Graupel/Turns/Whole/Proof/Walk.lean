import Graupel.Turns.Whole.Proof.Hosting
/-! # Graupel with tokens: the ways in which a step can end -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} (Z : Sizes) (s : State E) (r : ℕ) (x : Input)

/-- The output and the new state of a step on the input x, with the tests that it passed. -/
inductive After : Output × State E → Prop
  | same : After (.refused, s)
  | stop : After (.dropped, s.put r .idle)
  | abort (rid) : After (.dropped, (s.put r .idle).store rid .dropped)
  | start (t string tid o c) : s.run r = .idle → x = .start t → s.secrets.id ∈ t.signers →
      After (.coinCommitment c, s.put r (.coinCommitted t string tid o c))
  | listed (t string tid o c L) : s.run r = .coinCommitted t string tid o c → x = .coinCommitments L →
      After (.coinOpener o, s.put r (.coinOpened t string tid o L))
  | bound (t string tid own L o rid y kept) : s.run r = .coinOpened t string tid own L → x = .coinOpeners o →
      s.batch rid = none → After (.commitments rid y, (s.put r (.bound rid)).store rid (.committed t kept))
  | ready (rid t kept b view) : s.run r = .bound rid → x = .bodies b → s.batch rid = some (.committed t kept) →
      After (.done, (s.put r .idle).store rid (.ready t view b fun a => (kept a).map (·.1)))
  | approved (S rid D msg v) : x = .approval S rid D msg → Z.Approves s.secrets.id S D → After (.approvals v, s)
  | opened (S rid I msg t view b kept view' μ masked gates) : s.run r = .idle → x = .opening S rid I msg →
      s.batch rid = some (.ready t view b kept) → Z.Opens S t.signers I kept →
      After (.openers view' t.signers masked gates, (s.put r (.opened t rid view' μ b fun a => if a ∈ I then kept a else none)).store
        rid (.ready t view b fun a => if a ∈ I then none else kept a))
  | told (t rid view μ b kept o y view' live) : s.run r = .opened t rid view μ b kept → x = .openers o → s.Alive rid →
      (∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a s.secrets.id = some v.opener) →
      After (.valueShares y, s.put r (.told t rid view' live))
  | locked (t rid view live v' y view' live') : s.run r = .told t rid view live → x = .values v' → s.Alive rid →
      On (fun a => (live a).isSome) v' → After (.locks y, s.put r (.locked t rid view' live'))
  | failed (t rid view live a y) : s.run r = .locked t rid view live → x = .reply a y →
      After (.failed, s.put r (.locked t rid view (update live a none)))
  | responded (t rid view live a y g z) : s.run r = .locked t rid view live → x = .reply a y →
      After (.response g z, s.put r (.locked t rid view (update live a none)))
theorem leaves_step : Leaves (After Z s r x) (step Z s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Code E (Output × State E)} {P} (h : c → Leaves P a)
      (h' : ¬ c → Leaves P b) : Leaves P (ite c a b) := by split_ifs with u; exacts [h u, h' u]
  have skip {α : Type} {q : Code E α} {f : α → Code E (Output × State E)} {P} (h : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) :=
    leaves_bind (leaves_true q) fun a _ => h a
  unfold step
  dsimp only
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  · next t e => exact cond (fun c => skip fun _ => skip fun _ => skip fun _ => skip fun _ => .start _ _ _ _ _ e rfl c.1) fun _ => .same
  · next e => exact cond (fun _ => .listed _ _ _ _ _ _ e rfl) fun _ => .stop
  · next e =>
    refine cond (fun _ => .stop) fun _ => skip ?_
    rintro (_ | _)
    · exact .stop
    · exact skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun rid =>
        cond (fun u => skip fun _ => .bound _ _ _ _ _ _ _ _ _ e rfl u.2) fun _ => .stop
  · next e =>
    split
    · next e' => exact cond (fun _ => leaves_map _ fun _ => .ready _ _ _ _ _ e rfl e') fun _ => .abort _
    · exact .same
  · exact cond (fun c => skip fun _ => leaves_map _ fun _ => .approved _ _ _ _ _ rfl c) fun _ => .same
  · next e =>
    split
    · next e' => exact cond (fun c => skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ =>
        .opened _ _ _ _ _ _ _ _ _ _ _ _ e rfl e' c) fun _ => .same
    · exact .same
  · next e =>
    exact cond (fun _ => .same) fun live => cond (fun _ => .abort _) fun ok => skip fun _ => cond (fun _ => .abort _) fun _ =>
      skip fun _ => leaves_map _ fun _ => .told _ _ _ _ _ _ _ _ _ _ e rfl (not_not.1 live) (not_not.1 ok)
  · next e =>
    exact cond (fun _ => .same) fun live => cond (fun _ => .abort _) fun ok => skip fun _ => skip fun _ =>
      .locked _ _ _ _ _ _ _ _ e rfl (not_not.1 live) (not_not.1 ok)
  · next e =>
    refine cond (fun _ => .same) fun _ => ?_
    split
    · exact .same
    · exact cond (fun _ => cond (fun _ => leaves_map _ fun _ => .responded _ _ _ _ _ _ _ _ e rfl) fun _ =>
        .failed _ _ _ _ _ _ e rfl) fun _ => .abort _
  · exact .same
end Graupel.Turns.Whole
