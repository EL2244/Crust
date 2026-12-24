import Graupel.Turns.Crew.Proof.WrapsPlan
/-! # Graupel by turns: what one of Graupel's steps hashes, reads and leaves -/
noncomputable section
namespace Graupel.Turns.Crew.Paths
open Classical Finset Function Common
variable {E : Evaluator} {F : Primitives E} {α β γ : Type} {n : ℕ}

/-! ## Code that hashes no view -/
/-- The call hashes no input of a view, and a call of the PRF meets P. -/
def Fine (P : Party → PrfInput → Prop) : Call E → Prop
  | .oracle _ => True | .hash y => ∀ v, twins v y = [] | .prf j y => P j y
def Calm (P : Party → PrfInput → Prop) : Graupel.Code E α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Calm P (k b)
  | .ask x k => Fine P x ∧ ∀ r, Calm P (k r)
variable {P : Party → PrfInput → Prop}
theorem Calm.bind {p : Graupel.Code E α} {f : α → Graupel.Code E β} (h : Calm P p) (h' : ∀ a, Calm P (f a)) : Calm P (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Calm.map {p : Graupel.Code E α} {g : α → β} (h : Calm P p) : Calm P (g <$> p) := h.bind fun _ => trivial
theorem calm_call {x : Call E} (h : Fine P x) : Calm P (call x : Graupel.Code E _) := ⟨h, fun _ => trivial⟩
theorem calm_each {f : Fin n → Graupel.Code E α} (h : ∀ i, Calm P (f i)) : Calm P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem calm_forEach {L : Fin n → Option β} {f : Fin n → β → Graupel.Code E γ} (h : ∀ a v, Calm P (f a v)) : Calm P (forEach L f) :=
  calm_each fun a => by cases L a; exacts [trivial, (h a _).map]
theorem calm_mapM {f : β → Graupel.Code E γ} (h : ∀ b, Calm P (f b)) (l : List β) : Calm P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
theorem calm_oracle (z) : Calm P (oracle (E := E) z) := calm_call trivial
theorem calm_hash {y : HashInput E} (h : ∀ v, twins v y = []) : Calm P (hash y) := calm_call h
theorem calm_opens {D : Finset Party} {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, Calm P (commit j o)) (L o) :
    Calm P (openAll D commit L o) := (calm_each fun _ => by split_ifs; exacts [(h _ _).map, trivial]).map
theorem calm_pick (A μ w) : Calm P (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  refine Calm.bind (calm_each fun _ => calm_oracle _) fun _ => ?_
  exact Calm.bind (calm_each fun _ => Calm.map (calm_oracle _)) fun _ => trivial
/-- A pad toward a signer of D or a coin of the party, on the view w. m and u name the kinds in use. -/
def Reads (i : Party) (D : Finset Party) (w : Digest) (m : Masked → Prop) (u : Seed → Use → Context → Prop) (j : Party) :
    PrfInput → Prop
  | .pad lo hi k x => j ∈ D ∧ lo = min i j ∧ hi = max i j ∧ m k ∧ x.view = w
  | .coins i' s k x => j = i ∧ i' = i ∧ u s k x ∧ x.view = w
  | .gate .. => False
section
variable {q : Secrets} {D : Finset Party} {w : Digest} {m : Masked → Prop} {u : Seed → Use → Context → Prop}
theorem calm_pad {k a h} (o : m k) : Calm (Reads q.id D w m u) (pad (E := E) q D k ⟨w, a, h⟩) :=
  (calm_each fun j => by
    split_ifs with c
    exacts [calm_call ⟨mem_of_mem_erase c, rfl, rfl, o, rfl⟩, trivial]).map
theorem calm_coins {s k a h} (o : u s k ⟨w, a, h⟩) : Calm (Reads q.id D w m u) (coins (E := E) q s k ⟨w, a, h⟩) :=
  calm_call ⟨rfl, rfl, o, rfl⟩
end
/-- The uses of coins in steps B4, W2 and W3. -/
def InB4 (string s : Seed) (k : Use) (x : Context) : Prop :=
  s = string ∧ x.ciphertexts = 0 ∧ (k = .wideNoise ∨ k = .narrowNoise ∨ k = .wOpener)
def InW3 (k : Use) : Prop := k = .unlock ∨ k = .lockNoise ∨ k = .responseNoise
theorem calm_commitW (q : Secrets) (D s rid a b) :
    Calm (Reads q.id D rid (· = .w) (InB4 s)) (commitW (E := E) q D s rid a b) := by
  unfold commitW
  refine Calm.bind (calm_coins ⟨rfl, rfl, .inl rfl⟩) fun _ => Calm.bind (calm_coins ⟨rfl, rfl, .inr (.inl rfl)⟩) fun _ => ?_
  refine Calm.bind (calm_pad rfl) fun _ => Calm.bind (calm_coins ⟨rfl, rfl, .inr (.inr rfl)⟩) fun _ => ?_
  exact Calm.bind (calm_oracle _) fun _ => trivial
theorem calm_shareValue (q : Secrets) (D view a k) :
    Calm (Reads q.id D view (· = .value) fun _ k _ => k = .valueNoise) (shareValue (E := E) q D view a k) := by
  unfold shareValue
  refine Calm.bind (calm_hash fun _ => rfl) fun _ => Calm.bind (calm_coins rfl) fun _ => ?_
  exact Calm.map (calm_pad rfl)
theorem calm_shareResponse (q : Secrets) (D rid view a k) :
    Calm (Reads q.id D view (fun k => k = .lock ∨ k = .response) fun _ k _ => InW3 k) (shareResponse (E := E) q D rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Calm.bind (by first
        | exact calm_oracle _ | exact calm_pad (.inl rfl) | exact calm_pad (.inr rfl) | exact calm_coins (.inl rfl)
        | exact calm_coins (.inr (.inl rfl)) | exact calm_coins (.inr (.inr rfl)) | exact calm_each fun _ => calm_oracle _
        | exact calm_hash fun _ => rfl | exact calm_each fun _ => calm_hash fun _ => rfl) fun _ => ?_

/-! ## Paths -/
/-- A call of the PRF, with the list of hashed inputs at that time. -/
abbrev Read (E : Evaluator) := Party × PrfInput × List (HashInput E)
variable (F) (v : Digest)
/-- On each path on which the hash gives its values, the result, the list of hashed inputs and the calls of the PRF meet Q. -/
def Walk : Graupel.Code E α → List (HashInput E) → List (Read E) → (α → List (HashInput E) → List (Read E) → Prop) → Prop
  | .ret a, l, ρ, Q => Q a l ρ
  | .draw _ k, l, ρ, Q => ∀ b, Walk (k b) l ρ Q
  | .ask (.oracle _) k, l, ρ, Q => ∀ r, Walk (k r) l ρ Q
  | .ask (.hash y) k, l, ρ, Q => Walk (k (F.hash y)) (twins v y ++ l) ρ Q
  | .ask (.prf j y) k, l, ρ, Q => ∀ r, Walk (k r) l ((j, y, l) :: ρ) Q
variable {F v} {l : List (HashInput E)} {ρ : List (Read E)}
/-- All calls were made at the list l and meet P. -/
def All (P : Party → PrfInput → Prop) (l : List (HashInput E)) (ρ : List (Read E)) : Prop := ∀ e ∈ ρ, P e.1 e.2.1 ∧ e.2.2 = l
theorem Calm.walk {p : Graupel.Code E α} {f : α → Graupel.Code E β} {Q} (h : Calm P p) (a₀ : All P l ρ)
    (h' : ∀ a ρ', All P l ρ' → Walk F v (f a) l ρ' Q) : Walk F v (p >>= f) l ρ Q := by
  induction p generalizing ρ with
  | ret a => exact h' a ρ a₀
  | draw q k ih => exact fun b => ih b (h b) a₀
  | ask x k ih =>
    rcases x with z | y | ⟨j, y⟩
    · exact fun r => ih r (h.2 r) a₀
    · show Walk F v (k (F.hash y) >>= f) (twins v y ++ l) ρ Q
      rw [h.1 v]; exact ih _ (h.2 _) a₀
    · exact fun r => ih r (h.2 r) (List.forall_mem_cons.2 ⟨⟨h.1, rfl⟩, a₀⟩)
/-- Code that reads no value of the PRF and hashes no view. -/
theorem Calm.skip {p : Graupel.Code E α} {f : α → Graupel.Code E β} {Q} (h : Calm (fun _ _ => False) p)
    (h' : ∀ a, Walk F v (f a) l [] Q) : Walk F v (p >>= f) l [] Q :=
  h.walk nofun fun a ρ' z => by
    obtain rfl : ρ' = [] := List.eq_nil_iff_forall_not_mem.2 fun e m => (z e m).1
    exact h' a

variable (F v) (s : State E) (r : ℕ) (x : Graupel.Input) (l)
/-- The ways in which a step on an input other than a request to sign can end. -/
inductive After : Graupel.Output × State E → List (HashInput E) → List (Read E) → Prop
  | same : After (.refused, s) l []
  | stop : After (.dropped, s.put r .idle) l []
  | drop (rid) : After (.dropped, (s.put r .idle).store rid .dropped) l []
  | start (t string tid o c ρ) : x = .start t → s.secrets.id ∈ t.signers →
      All (Reads s.secrets.id ∅ tid (fun _ => False) fun _ k _ => k = .coinOpener) l ρ →
      After (.coinCommitment c, s.put r (.coinCommitted t string tid o c)) l ρ
  | listed (t string tid o c L) : s.run r = .coinCommitted t string tid o c →
      After (.coinOpener o, s.put r (.coinOpened t string tid o L)) l []
  | bound (t string tid own L o rid y kept ρ) : s.run r = .coinOpened t string tid own L → x = .coinOpeners o → s.batch rid = none →
      All (Reads s.secrets.id t.signers rid (· = .w) (InB4 string)) l ρ →
      After (.commitments rid y, (s.put r (.bound rid)).store rid (.committed t kept)) l ρ
  | ready (rid t kept b kept') : s.batch rid = some (.committed t kept) →
      After (.done, (s.put r .idle).store rid (.ready t (F.hash (.bodies rid b)) b kept')) (.bodies rid b :: l) []
  | told (t rid view μ b kept o y live ρ) : s.run r = .opened t rid view μ b kept → x = .openers o →
      (∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a)) →
      All (Reads s.secrets.id t.signers (F.hash (.openers view o)) (· = .value) fun _ k _ => k = .valueNoise)
        (.openers view o :: .openers v o :: l) ρ →
      After (.valueShares y, s.put r (.told t rid (F.hash (.openers view o)) live)) (.openers view o :: .openers v o :: l) ρ
  | closed (t rid view live w y ρ) : s.run r = .told t rid view live → x = .values w →
      All (Reads s.secrets.id t.signers (F.hash (.values view w)) (fun k => k = .lock ∨ k = .response) fun _ k _ => InW3 k)
        (.values view w :: .values v w :: l) ρ →
      After (.responseShares y, s.put r .idle) (.values view w :: .values v w :: l) ρ
theorem walk_step (no : ∀ S rid I m, x ≠ .sign S rid I m) : Walk F v (Graupel.step s r x) l [] (After F v l s r x) := by
  unfold Graupel.step
  dsimp only
  split
  · next t e =>
    split_ifs with c
    swap; · exact .same
    intro string
    show Walk F v (hash (.task s.secrets.handle t) >>= _) l [] _
    refine Calm.skip (calm_hash fun _ => rfl) fun tid => ?_
    refine (calm_coins (D := ∅) (m := fun _ => False) (u := fun _ k _ => k = .coinOpener) rfl).walk nofun fun o ρ z => ?_
    exact (calm_oracle _).walk z fun c' ρ' z' => .start _ _ _ _ _ _ rfl c.1 z'
  · next e => split_ifs; exacts [.listed _ _ _ _ _ _ e, .stop]
  · next t string tid own L o e =>
    split_ifs
    swap; · exact .stop
    refine Calm.skip (calm_opens (fun _ _ => calm_oracle _) ..) fun y => ?_
    cases y; · exact .stop
    refine Calm.skip (calm_oracle _) fun coin => Calm.skip (calm_each fun _ => (calm_oracle _).bind fun _ => calm_oracle _) fun α => ?_
    refine Calm.skip (calm_hash fun _ => rfl) fun _ => Calm.skip (calm_mapM (fun _ => calm_hash fun _ => rfl) _) fun _ => ?_
    refine Calm.skip (calm_hash fun _ => rfl) fun rid => ?_
    split_ifs with c
    swap; · exact .stop
    exact (calm_forEach fun _ _ => calm_commitW ..).walk nofun fun y ρ z => .bound _ _ _ _ _ _ _ _ _ _ e rfl c.2 z
  · split
    · next e => split_ifs; exacts [.ready _ _ _ _ _ e, .drop _]
    · exact .same
  · exact (no _ _ _ _ rfl).elim
  · next t rid view μ b kept o e =>
    split_ifs with _ c
    · refine Calm.skip (calm_forEach fun _ _ => (calm_opens (fun _ _ => calm_oracle _) ..).bind fun y => ?_) fun y => ?_
      · cases y; exacts [trivial, (calm_pick ..).map]
      split_ifs; · exact .drop _
      exact (calm_forEach fun _ _ => calm_shareValue ..).walk nofun fun y ρ z => .told _ _ _ _ _ _ _ _ _ _ e rfl (fun a => (c a).1) z
    · exact .drop _
    · exact .same
  · next e =>
    split_ifs
    · exact (calm_forEach fun _ _ => calm_shareResponse ..).walk nofun fun y ρ z => .closed _ _ _ _ _ _ _ e rfl z
    · exact .drop _
    · exact .same
  · exact .same
end Graupel.Turns.Crew.Paths
