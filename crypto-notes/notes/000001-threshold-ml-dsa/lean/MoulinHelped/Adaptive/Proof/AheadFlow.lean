import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Simulation.FrontOuts
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
/-! # What the steps of a party may still give: attempts below 32, a ready batch after two replies, and four rounds at most -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q β γ : Type} {R : Q → Type}

/-- Each result of the steps meets P. -/
def PartySteps.Results (P : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => P b
  | .fail => True
  | .send _ k => ∀ r l, (k r l).Results P
  | .ask _ k => ∀ y, (k y).Results P
/-- The steps, at a transcript of n replies, may end at L replies with a ready batch that holds attempt τ. -/
def PartySteps.Yields (τ L : ℕ) : PostCommit G (Option ReadyBatch) → ℕ → Prop
  | .done b, n => ∃ pool, b = some pool ∧ pool.image τ ≠ none ∧ L = n
  | .fail, _ => False
  | .send _ k, n => ∃ r l, (k r l).Yields τ L (n + 1)
  | .ask _ k, n => ∃ y, (k y).Yields τ L n
/-- After n messages, the steps send four in all at most. -/
def PartySteps.Thrice : PostCommit G Unit → ℕ → Prop
  | .send _ k, n => n < 4 ∧ ∀ r l, (k r l).Thrice (n + 1)
  | .ask _ k, n => ∀ y, (k y).Thrice n
  | _, _ => True
/-- The attempts that are not void lie below 32. -/
def PrepResult.Low (κ : PrepResult G) : Prop := ∀ τ, κ.revealed τ ≠ none → τ < 32

variable [Bad]
omit [Bad] in
theorem results_bind {P : β → Prop} (p : PartySteps G O Q R γ) {f : γ → PartySteps G O Q R β} (h : ∀ a, (f a).Results P) :
    (p >>= f).Results P := by
  induction p with
  | done a => exact h a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l
  | ask x k ih => exact fun y => ih y
omit [Bad] in
theorem results_bind_of {P : β → Prop} {P' : γ → Prop} {p : PartySteps G O Q R γ} {f : γ → PartySteps G O Q R β} (hp : p.Results P')
    (h : ∀ a, P' a → (f a).Results P) : (p >>= f).Results P := by
  induction p with
  | done a => exact h a hp
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (hp r l)
  | ask x k ih => exact fun y => ih y (hp y)
omit [Bad] in
theorem gives_bind_of {S α : Type} {P : β → Prop} {P' : α → Prop} {p : Program S α} {f : α → Program S β} (hp : p.Gives P')
    (h : ∀ a, P' a → (f a).Gives P) : (p >>= f).Gives P := by
  induction hp with
  | done hb => exact h _ hb
  | fail => exact .fail
  | step _ ih => exact .step ih
theorem gives_par_right {S α : Type} {P : β → Prop} (p : Program S α) : ∀ {q : Program S β}, q.Gives P → (p.par q).Gives fun y => P y.2 := by
  induction p with
  | done a => intro q hq; exact gives_bind_of (f := fun b => pure (a, b)) hq fun b hb => .done hb
  | fail => intro q _; cases q <;> exact .fail
  | step c k ih =>
    intro q hq
    cases hq with
    | done hb => exact gives_bind (f := fun a => pure (a, _)) (.step c k) fun a => .done hb
    | fail => exact .fail
    | step hk => exact .step fun r => ih _ (hk _)
omit [Bad] in
theorem results_openings {t : Task G} {P : Plan} {i : Party G} {Z : β → Prop} {p : Program Affine β} (hp : p.Gives Z) :
    ∀ m seen n x, (P.openings t i p m seen n x).Results fun y => Z y.1 := by
  induction hp with
  | done hb => exact fun _ _ _ _ => hb
  | fail => exact fun _ _ _ _ => trivial
  | step _ ih => exact fun _ _ _ _ _ _ => ih _ _ _ _ _
theorem low_program {t : Task G} (ok : t.Ok) (e live) : (t.plan.program e live).Gives fun out => ∀ τ, out.revealed τ ≠ none → τ < 32 := by
  have make (r : Row) (kept e : ℕ → Affine) : (keygenProgram r kept e).Gives fun out => ∀ τ, out.revealed τ ≠ none → τ < 32 := by
    unfold keygenProgram
    dsimp only
    refine gives_bind _ ?_
    rintro ⟨⟨tied, gm, x1⟩, gates⟩
    dsimp only
    exact gives_bind _ fun _ => gives_bind _ fun _ => .done fun _ h => absurd rfl h
  cases t with
  | keygen _ => exact make _ _ e
  | reshare _ _ _ => exact make _ _ e
  | batch S key K =>
    obtain ⟨K, k, w, T3⟩ := K
    have hK : K ≤ 32 := ok.2.2.2.2.1
    simp only [Task.plan]
    unfold batchProgram
    dsimp only
    refine gives_bind_of (gives_par_right (P := fun coin : ℕ → Option (ℕ → Affine) => ∀ τ, coin τ ≠ none → τ < K) _ ?_) ?_
    · unfold noiseAndMasks
      refine gives_bind _ fun p => gives_bind _ ?_
      rintro ⟨lt, hot⟩
      refine gives_bind _ ?_
      rintro ⟨y, tied⟩
      exact .done fun τ h => by_contra fun z => h (if_neg z)
    · rintro ⟨⟨shown, nx, u⟩, coin⟩ h
      exact .done fun τ z => (h τ fun q => z (by simp only at q; simp [q])).trans_le hK
theorem low_party {t : Task G} (ok : t.Ok) (j : Party G) : (t.plan.party t j).Results PrepResult.Low := by
  have hK : t.attempts ≤ 32 := by
    cases t with
    | batch S key K => exact ok.2.2.2.2.1
    | _ => exact Nat.zero_le _
  unfold Plan.party
  refine results_bind _ fun _ => ?_
  split_ifs
  · unfold Packed.engine
    refine results_bind _ fun _ => results_bind _ ?_
    rintro ⟨r, _⟩
    refine results_bind _ fun _ => results_bind _ ?_
    rintro ⟨ends, l, u⟩
    refine results_bind _ fun _ => results_bind _ fun _ => results_bind _ fun _ => ?_
    intro τ h
    by_contra z
    exact h (by simp [show ¬ τ < t.attempts by omega])
  · refine results_bind _ fun _ => ?_
    unfold Plan.engine
    refine results_bind _ ?_
    rintro ⟨r, _⟩
    refine results_bind _ fun _ => results_bind_of (results_openings (low_program ok _ _) _ _ _ _) ?_
    rintro ⟨out, seen, n⟩ h
    exact results_bind _ fun _ => results_bind _ fun _ => h
  · exact results_bind _ fun _ => results_bind _ fun _ => fun _ h => absurd rfl h
omit [Bad] in
theorem yields_none (p : PostCommit G β) (τ L n : ℕ) : ¬ ((fun _ => none) <$> p : PostCommit G (Option ReadyBatch)).Yields τ L n := by
  induction p generalizing n with
  | done a => rintro ⟨_, h, -⟩; cases h
  | fail => exact id
  | send m k ih => rintro ⟨r, l, h⟩; exact ih r l _ h
  | ask x k ih => rintro ⟨y, h⟩; exact ih y _ h
omit [Bad] in
theorem yields_open {t : Task G} {j : Party G} {key word told} {τ L n : ℕ}
    (h : (some <$> openMaskedKey t j key word told).Yields τ L n) : told τ ≠ none ∧ L = n + 2 := by
  obtain ⟨r, l, h⟩ := h
  change PartySteps.Yields τ L (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted _ _ l) _) _) _) _ at h
  unfold fitted at h
  rcases e : fit G.point t.parties t.f l with _ | c <;> rw [e] at h
  · exact h.elim
  obtain ⟨r', l', h⟩ := h
  change PartySteps.Yields τ L (PartySteps.bind (PartySteps.bind (PartySteps.bind (fitted _ _ l') _) _) _) _ at h
  unfold fitted at h
  rcases e : fit G.point t.parties t.f l' with _ | c <;> rw [e] at h
  · exact h.elim
  obtain ⟨A, pool, e, h, rfl⟩ := h
  cases e
  exact ⟨fun z => h (by simp [z]), rfl⟩
theorem thrice_signing (t : Task G) (j : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : (fastSigning t j p ts m).Thrice 0 := by
  rw [short_eq]
  refine fun mu => ⟨by omega, fun r _ pick => ?_⟩
  dsimp only
  split_ifs
  · exact ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => ⟨by omega, fun _ _ => trivial⟩⟩⟩
  · trivial
end MoulinHelped.Adaptive
