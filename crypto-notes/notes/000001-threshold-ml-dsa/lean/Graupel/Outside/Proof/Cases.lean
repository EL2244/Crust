import Graupel.Outside.Proof.Mend
/-! Each step of Graupel's party and of a light signer as an equation -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Function Common Common.Threshold Form
variable {Λ : Form} {s : Graupel.State Λ.E} {r : ℕ} {t : Task} {string : Seed} {tid rid view : Digest} {own : Opener}
  {L : ByParty Digest} {μ : Bytes} {b : Bodies}

/-- The tests of the steps on lists. -/
def Starts (p : Secrets) (t : Task) : Prop := p.id ∈ t.signers ∧ p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < p.N
def Opened (p : Secrets) (t : Task) (kept : ByAttempt (Kept Λ.E)) (o : Attempt → ByParty Opener) : Prop :=
  ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a) ∧ ∀ v ∈ kept a, o a p.id = some v.opener
def Summed (p : Secrets) (t : Task) (kept : ByAttempt (Kept Λ.E × Digest)) (x : Bodies) : Prop :=
  ∀ a, On (fun j => j ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 p.id = some v.2
def liveOf {β : Type} (kept : ByAttempt β) (c : ByAttempt (Option (Option Pick))) : ByAttempt (β × Pick) :=
  fun a => do pure (← kept a, ← (c a).join.join)
def nowOf {β : Type} (live : ByAttempt β) (v' : ByAttempt (Fin P4)) : ByAttempt (β × Fin P4) :=
  fun a => do pure (← live a, ← v' a)

theorem at_start (h : s.run r = .idle) : Graupel.step s r (.start t) = if Starts s.secrets t then
    sample (unif Seed) >>= fun string => Graupel.hash (.task s.secrets.handle t) >>= fun tid =>
      coins s.secrets string .coinOpener ⟨tid, 0, 0⟩ >>= fun o => oracle (.coinCommit tid s.secrets.id o) >>= fun c =>
        pure (.coinCommitment c.1, s.put r (.coinCommitted t string tid o c.1)) else pure (.refused, s) := by
  unfold Graupel.step Starts; simp only [h]; congr
theorem at_list {c L'} (h : s.run r = .coinCommitted t string tid own c) : Graupel.step s r (.coinCommitments L') =
    pure (if On (· ∈ t.signers) L' ∧ L' s.secrets.id = some c then (.coinOpener own, s.put r (.coinOpened t string tid own L'))
      else (.dropped, s.put r .idle)) := by
  unfold Graupel.step; simp only [h]; split_ifs <;> rfl
theorem at_coin {o} (h : s.run r = .coinOpened t string tid own L) : Graupel.step s r (.coinOpeners o) =
    if ¬ (On (· ∈ t.signers) o ∧ o s.secrets.id = some own) then pure (.dropped, s.put r .idle) else
    toss t tid L o >>= fun
      | none => pure (.dropped, s.put r .idle)
      | some coin => (Λ.blocks s.secrets.table ⟨t, L, coin, .block 0⟩).via oracle >>= fun l =>
        Graupel.hash (.batch tid L coin) >>= fun sid => l.mapM (fun b => Graupel.hash (.block b)) >>= fun ds =>
        Graupel.hash (.blocks sid ds) >>= fun rid =>
        if (∀ b ∈ l, Λ.E.passes b) ∧ s.batch rid = none then
          forEach (fun a => l[a.val / 7]?) (commitW s.secrets t.signers string rid) >>= fun y =>
          pure (.commitments rid fun a => (y a).map (·.2),
            (s.put r (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (v.1, v.2.1)))
        else pure (.dropped, s.put r .idle) := by
  unfold Graupel.step toss Form.blocks; simp only [h]
  split_ifs
  · rw [LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun | none => rfl | some pieces => ?_)
    simp only [bind_map_left, via_map, via_each, via_bind, via_call]
  · rfl
theorem at_bodies {x kept} (h : s.run r = .bound rid) (h' : s.batch rid = some (.committed t kept)) :
    Graupel.step s r (.bodies x) = if Summed s.secrets t kept x then
      (fun view => (.done, (s.put r .idle).store rid (.ready t view x fun a => (kept a).map (·.1)))) <$> Graupel.hash (.bodies rid x)
    else pure (.dropped, (s.put r .idle).store rid .dropped) := by
  unfold Graupel.step Summed; simp only [h, h']; congr
theorem at_bodies' {x} (h : s.run r = .bound rid) (h' : ∀ t kept, s.batch rid ≠ some (.committed t kept)) :
    Graupel.step s r (.bodies x) = pure (.refused, s) := by
  unfold Graupel.step; simp only [h]
theorem at_sign {S I msg kept} (h : s.run r = .idle) (h' : s.batch rid = some (.ready t view b kept)) :
    Graupel.step s r (.sign S rid I msg) = if S = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then
      digest shake s.secrets.table.pk msg >>= fun μ => Graupel.hash (.request view I μ) >>= fun view' =>
      gated s.secrets t.signers view' (fun a => (if a ∈ I then kept a else none).map (·.opener)) >>= fun y =>
      pure (.openers view' y.1 y.2, (s.put r (.opened t rid view' μ b fun a => if a ∈ I then kept a else none)).store rid
          (.ready t view b fun a => if a ∈ I then none else kept a))
    else pure (.refused, s) := by
  unfold Graupel.step; simp only [h, h']
theorem at_sign' {S I msg} (h : s.run r = .idle) (h' : ∀ t view b kept, s.batch rid ≠ some (.ready t view b kept)) :
    Graupel.step s r (.sign S rid I msg) = pure (.refused, s) := by
  unfold Graupel.step; simp only [h]
theorem at_open {kept o} (h : s.run r = .opened t rid view μ b kept) : Graupel.step s r (.openers o) =
    if ¬ s.Alive rid then pure (.refused, s) else if ¬ Opened s.secrets t kept o then
      pure (.dropped, (s.put r .idle).store rid .dropped) else
    picks s.secrets.table.A t.signers rid μ b kept o >>= fun c =>
      if ∃ a, c a = some none then pure (.dropped, (s.put r .idle).store rid .dropped) else
      Graupel.hash (.openers view o) >>= fun view' => (fun y => (.valueShares y, s.put r (.told t rid view' (liveOf kept c)))) <$>
        forEach (liveOf kept c) (shareValue s.secrets t.signers view') := by
  unfold Graupel.step Opened picks liveOf; simp only [h]; congr
theorem at_tell {live v'} (h : s.run r = .told t rid view live) : Graupel.step s r (.values v') =
    if ¬ s.Alive rid then pure (.refused, s) else if ¬ On (fun a => (live a).isSome) v' then
      pure (.dropped, (s.put r .idle).store rid .dropped) else
    Graupel.hash (.values view v') >>= fun view' => (fun y => (.responseShares y, s.put r .idle)) <$>
      forEach (nowOf live v') (shareResponse s.secrets t.signers rid view') := by
  unfold Graupel.step nowOf; simp only [h]
/-- The pairs of a state and an input that fit a step. -/
def Fits {E : Evaluator} : Run E → Input → Prop
  | .idle, .start _ | .coinCommitted .., .coinCommitments _ | .coinOpened .., .coinOpeners _ | .bound _, .bodies _
  | .idle, .sign .. | .opened .., .openers _ | .told .., .values _ => True
  | _, _ => False
theorem at_other {x} (h : ¬ Fits (s.run r) x) : Graupel.step s r x = pure (.refused, s) := by
  unfold Graupel.step
  rcases e : s.run r with _ | _ | _ | _ | _ | _ <;> rw [e] at h <;> cases x <;> first | rfl | exact absurd trivial h

variable {u : Λ.State} {y : Λ.Added}
/-- The pairs on which a light signer departs from Graupel's party. -/
def Departs (Λ : Form) : Run Λ.E → Input → Prop
  | .coinOpened .., .coinOpeners _ => True
  | .opened .., .openers _ | .told .., .values _ => ¬ Λ.lists.ahead
  | _, _ => False
theorem light_other {x} (h : ¬ Departs Λ (u.base.run r) x) : Form.step u r x y = asBase u r x := by
  unfold Form.step
  rcases e : u.base.run r with _ | _ | _ | _ | _ | _ <;> rw [e] at h <;> cases x <;>
    first | rfl | exact absurd trivial h | exact if_pos (not_not.1 h)
def givenOf (t : Task) (y : Λ.Added) (b : Fin (t.extra + 1)) : Λ.GivenBlock := y.blocks (b.castLE t.extra.2)
def noted (u : Λ.State) (t : Task) (L : ByParty Digest) (coin : Digest) (y : Λ.Added) : Λ.State :=
  { u with took := u.took ++ List.ofFn fun b => (⟨t, L, coin, .block (b.castLE t.extra.2)⟩, .inl (givenOf t y b)) }
theorem light_coin {o} (h : u.base.run r = .coinOpened t string tid own L) : Form.step u r (.coinOpeners o) y =
    if ¬ (On (· ∈ t.signers) o ∧ o u.base.secrets.id = some own) then pure (.dropped, { u with base := u.base.put r .idle }) else
    up (toss t tid L o) >>= fun
      | none => pure (.dropped, { u with base := u.base.put r .idle })
      | some coin => up (Graupel.hash (.batch tid L coin)) >>= fun sid => blocksPass u.base.secrets.id t sid y >>= fun ok =>
        if ¬ ok then pure (.dropped, { u with base := u.base.put r .idle }) else
        up (Graupel.hash (.blocks sid (List.ofFn fun b => Λ.hash (.block (givenOf t y b).digests)))) >>= fun rid =>
        if ¬ ((∀ b, Λ.V.fits (givenOf t y b).digests.bounds) ∧ u.base.batch rid = none) then
          pure (.dropped, { noted u t L coin y with base := u.base.put r .idle }) else
        up (forEach (fun a => (List.ofFn fun b => (givenOf t y b).block)[a.val / 7]?) (commitW u.base.secrets t.signers string rid)) >>= fun z =>
          pure (.commitments rid fun a => (z a).map (·.2), { noted u t L coin y with
            base := (u.base.put r (.bound rid)).store rid (.committed t fun a => (z a).map fun v => (v.1, v.2.1))
            source := update u.source rid (Query.mk t L coin) }) := by
  unfold Form.step noted givenOf; simp only [h]; congr
theorem light_open {kept o} (h : u.base.run r = .opened t rid view μ b kept) (h' : ¬ Λ.lists.ahead) :
    Form.step u r (.openers o) y = if ¬ u.base.Alive rid then pure (.refused, u) else if ¬ Opened u.base.secrets t kept o then
      pure (.dropped, { u with base := (u.base.put r .idle).store rid .dropped }) else
    up (picks u.base.secrets.table.A t.signers rid μ b kept o) >>= fun c =>
      if ∃ a, c a = some none then pure (.dropped, { u with base := (u.base.put r .idle).store rid .dropped }) else
      ctsPass (fun a => (liveOf kept c a).map fun k => .value rid a k.2.1) y >>= fun ok =>
      if ¬ ok then pure (.dropped, { u with base := (u.base.put r .idle).store rid .dropped }) else
      up (Graupel.hash (.openers view o)) >>= fun view' =>
      up (forEach (liveOf kept c) fun a k => shareValueOn u.base.secrets t.signers view' a k.1.string (y.cts a).ct) >>= fun z =>
        pure (.valueShares z, { u with
          base := u.base.put r (.told t rid view' (liveOf kept c)), kept := update u.kept r fun a => (y.cts a).ct
          took := u.took ++ lines u rid (fun a => (liveOf kept c a).map fun k => .value a k.2.1) y }) := by
  unfold Form.step Opened liveOf; simp only [h]; rw [if_neg h']; congr
theorem light_tell {live v'} (h : u.base.run r = .told t rid view live) (h' : ¬ Λ.lists.ahead) :
    Form.step u r (.values v') y = if ¬ u.base.Alive rid then pure (.refused, u) else if ¬ On (fun a => (live a).isSome) v' then
      pure (.dropped, { u with base := (u.base.put r .idle).store rid .dropped }) else
    ctsPass (fun a => (nowOf live v' a).map fun k => .verdict rid a k.1.2.1 k.2) y >>= fun ok =>
      if ¬ ok then pure (.dropped, { u with base := (u.base.put r .idle).store rid .dropped }) else
      up (Graupel.hash (.values view v')) >>= fun view' =>
      up (forEach (nowOf live v') fun a k => shareResponseOn u.base.secrets t.signers rid view' a k (u.kept r a) (y.cts a).ct) >>= fun z =>
        pure (.responseShares z, { u with
          base := u.base.put r .idle
          took := u.took ++ lines u rid (fun a => (nowOf live v' a).map fun k => .verdict a k.1.2.1 k.2) y }) := by
  unfold Form.step nowOf; simp only [h]; rw [if_neg h']
end Graupel.Outside
