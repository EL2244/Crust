import Ml87.Nilas.Proof.UHands
-- A copy of `Nilas.Proof.UHandsOnMoves` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Step D: moves of run `u` -/
noncomputable section
namespace Nilas.U.Hands
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {U : ℕ} {W : Widths} {γ : (z : All P I) → All.Ans P I z} {α β : Type}

theorem avg_zero {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ y ∈ p.support, F y = 0) : avg p F = 0 :=
  le_antisymm ((avg_le_avg fun y hy => (h y hy).le).trans (avg_const ..).le) zero_le
/-- A step after which the left game is lost. -/
theorem follows_lost {n u : ℕ} {ρ : Type} {p p' : PMF (ρ × Desk P I U × Signers P)} (h : ∀ y ∈ p.support, y.2.1.flag = .lost) :
    Follows n u γ p p' := fun _ _ z _ _ _ =>
  (avg_zero fun y hy => z y.1 y.2 (h y hy)).trans_le zero_le
theorem raise_lost (d : Desk P I U) {c : Prop} (hc : c) (h : d.flag ≠ .clash) : (d.raise c .lost).flag = .lost := by
  unfold Desk.raise
  split_ifs with k
  · rfl
  · cases e : d.flag
    · exact absurd ⟨e, hc⟩ k
    · rfl
    · exact absurd e h
theorem after_flag (d : Desk P I U) (s b) (h : d.flag ≠ .clash) : (d.after s b).flag ≠ .clash := by
  unfold Desk.after Desk.raise
  split_ifs with k
  · intro c; cases c
  · exact h
theorem plain_flag (J : Set (Handle P U)) (x : Move P I) (d : Desk P I U) (h : d.flag ≠ .clash) :
    Leaves (fun y => y.2.flag ≠ .clash) (plain P I J x d) :=
  Leaves.map _ (Leaves.of_forall (fun _ => after_flag d _ _ h) _)
/-! ## The box's code for another set of deferred handles -/
theorem leftAt_bind (g : Table P I) (J : Set (Handle P U)) (p : Steps.Boxed P I U α) (f : α → Steps.Boxed P I U β) (b) :
    leftAt g J (p >>= f) b = (leftAt g J p b).bind fun y => leftAt g J (f y.1) y.2 :=
  (congrArg (fixed g) (Law.serve_bind p f b)).trans (fixed_bind ..)
theorem leftAt_call (g : Table P I) (J : Set (Handle P U)) (c : BoxCall P U) (b) :
    leftAt g J (toBoxCall P I U c) b = fixed (fun z => g (.inr z)) (Veiled.lateHost J c b) :=
  (congrArg (fixed g) (bind_pure _)).trans (fixed_second ..)
/-- The deferred handles matter only at commitments. -/
theorem lateHost_J {J J' : Set (Handle P U)} (c : BoxCall P U) (hc : ∀ h x p f, c = .commit h x p f → (h ∈ J ↔ h ∈ J'))
    (b : Box P U) : Veiled.lateHost J c b = Veiled.lateHost J' c b := by
  cases c with
  | commit h x p f =>
    have e := hc h x p f rfl
    dsimp only [Veiled.lateHost]
    by_cases h1 : h ∈ b.used
    · simp only [if_pos h1]
    · by_cases h2 : h ∈ J
      · rw [if_neg h1, if_neg h1, if_pos h2, if_pos (e.1 h2)]
      · rw [if_neg h1, if_neg h1, if_neg h2, if_neg (fun k => h2 (e.2 k))]
  | _ => rfl
theorem leftAt_commitAt (g : Table P I) {J J' : Set (Handle P U)} (ℓ k x p f) (b : Box P U)
    (hJ : ∀ h, handle P U ℓ k = some h → (h ∈ J ↔ h ∈ J')) :
    leftAt g J (commitAt P I U ℓ k x p f) b = leftAt g J' (commitAt P I U ℓ k x p f) b := by
  unfold commitAt
  cases e : handle P U ℓ k with
  | none => rfl
  | some h =>
    dsimp only
    rw [leftAt_call, leftAt_call, lateHost_J _ (fun h' x' p' f' c => by cases c; exact hJ h e)]
theorem leftAt_offer (g : Table P I) {J J' : Set (Handle P U)} (p L i) (s : Held P I) (b : Box P U)
    (hJ : ∀ h, handle P U s.2.next 0 = some h → (h ∈ J ↔ h ∈ J')) :
    leftAt g J (boxHost P I U (.offer p L i) s) b = leftAt g J' (boxHost P I U (.offer p L i) s) b := by
  simp only [boxHost]
  split
  · split_ifs
    · rw [leftAt_bind, leftAt_bind]
      refine congrArg _ (funext fun y => ?_)
      rw [leftAt_bind, leftAt_bind, leftAt_commitAt g _ _ _ _ _ _ hJ]
      refine congrArg _ (funext fun z => ?_)
      split <;> rfl
    · rfl
  · rfl
/-- A step whose two laws are one law mapped twice, the maps meeting the relation or ending in a lost left or a won right. -/
theorem follows_map {n u : ℕ} {ρ : Type} {q : PMF β} {fL fR : β → ρ × Desk P I U × Signers P}
    (h : ∀ y ∈ q.support, (fL y).1 = (fR y).1 ∧ ((fL y).2.1.flag = .lost ∨ Good n (fR y).2 ∨
      Same n u γ (fL y).2.1 (fR y).2.1 (fL y).2.2 (fR y).2.2)) : Follows n u γ (q.map fL) (q.map fR) := by
  intro F F' z g one H
  rw [avg_map, avg_map]
  refine avg_le_avg fun y hy => ?_
  obtain ⟨e, k⟩ := h y hy
  show F ((fL y).1, (fL y).2) ≤ F' ((fR y).1, (fR y).2)
  rw [e]
  rcases k with k | k | k
  · rw [z _ _ k]; exact zero_le
  · rw [g _ _ k]; exact one _ _
  · exact H _ _ _ k
/-- A corruption of the group's party loses the left game. -/
theorem onStep_corrupt (n u p : ℕ) (eL eR : Desk P I U × Signers P) (R : Same n u γ eL.1 eR.1 eL.2 eR.2)
    (hp : ¬ Off u (.corrupt p) eL.1) :
    Follows n u γ (fixed γ (stepAt P I U W (ofRun P U u) u (u + 1) (u + 1) (.corrupt p) eL))
      (fixed γ (stepAtL P I U W ∅ u u (u + 1) (.corrupt p) eR)) := by
  obtain ⟨r, hr, rp⟩ : ∃ r, eL.1.s.2.runs u = some r ∧ r.p = p := by
    simp only [Off, not_forall, not_not] at hp; obtain ⟨r, e, k⟩ := hp; exact ⟨r, e, k⟩
  have g : eL.1.grp.map (·.1) = some p := by
    cases e : eL.1.grp with
    | none => rw [R.early e] at hr; cases hr
    | some g =>
      obtain ⟨-, r', hr', e'⟩ := R.group g e
      rw [hr] at hr'; cases hr'; rw [e', rp]; rfl
  refine follows_lost fun y hy => ?_
  rw [stepAt_eq] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact runAt_leaves (γ := γ) (manyHost P U W (u + 1)) (show Leaves (fun z => z.2.flag = .lost)
    (host P I (ofRun P U u) u (u + 1) (.corrupt p) eL.1) from Leaves.map _ ((plain_flag _ _ _
      (by rw [R.fair.1]; exact fun e => nomatch e)).mono fun z k => raise_lost _ g k)) _ z hz
end Nilas.U.Hands
