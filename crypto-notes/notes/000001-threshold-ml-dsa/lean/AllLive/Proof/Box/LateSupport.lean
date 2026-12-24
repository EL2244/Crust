import AllLive.Proof.Box.LateEasy
import Common.Tools.GaussPair
/-! # What a redrawn content keeps -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (prodL)
variable {r : Row} {C : Finset r.Party} {α β : Type} {A : Mat} {x : r.Party → Pair} {c : Held.Content r}

theorem nonce_pos (hV : 0 < r.V) (y : Pair) : nonceLaw r y ≠ 0 := by
  have h1 : √(32 * (r.V : ℝ)) ≠ 0 := by positivity
  have h2 : √(r.V : ℝ) ≠ 0 := by positivity
  unfold nonceLaw
  rw [Gauss.gauss₂_apply]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (Gauss.gauss_pos h1 0 _).ne')
    (Finset.prod_ne_zero_iff.2 fun i _ => (Gauss.gauss_pos h2 0 _).ne')
theorem coset_mem (hV : 0 < r.V) {y y' : Pair} (h : y' ∈ (coset r A y).support) : image A y' = image A y :=
  Rime.Core.given_mem (E := (image A · = image A y)) ⟨y, rfl, nonce_pos hV y⟩ h
theorem post_mem {p : PMF α} {k : α → PMF β} {v : β} {y : α} (h : y ∈ (post p k v).support) : y ∈ p.support := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have : z ∈ (p.bind fun y => (k y).map (y, ·)).support := by
    unfold given at hz; split_ifs at hz with e
    · exact ((PMF.mem_support_filter_iff _).1 hz).2
    · exact hz
  obtain ⟨a, ha, hz⟩ := (PMF.mem_support_bind_iff ..).1 this
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  exact ha
theorem live_mem (hV : 0 < r.V) {j k y} (h : y ∈ (live A x c j k).support) : image A y = image A (ys c j k) := by
  unfold live at h; split at h
  · exact coset_mem hV (post_mem h)
  · exact coset_mem hV h
theorem entry_mem (hV : 0 < r.V) {j k y} (h : y ∈ (entry C A x c j k).support) :
    image A y = image A (ys c j k) ∧ (Dead C c j k → y = ys c j k) := by
  unfold entry at h; split_ifs at h with d
  · have := (PMF.mem_support_pure_iff _ _).1 h; exact ⟨by rw [this], fun _ => this⟩
  · exact ⟨live_mem hV h, fun e => (d e).elim⟩
theorem grid_mem (hV : 0 < r.V) {Y} (h : Y ∈ (grid C A x c).support) (j k) :
    image A (Y j k) = image A (ys c j k) ∧ (Dead C c j k → Y j k = ys c j k) :=
  entry_mem hV (Rime.Core.mem_support_each (Rime.Core.mem_support_each h j) k)
theorem again_some (Y) (j) : ((again c Y).y j).isSome = (c.y j).isSome := by simp [again]
theorem again_none (Y) (j) : (again c Y).y j = none ↔ c.y j = none := by simp [again]
theorem ys_again {j} (h : (c.y j).isSome) (Y) : ys (again c Y) j = Y j := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h; simp [ys, again, hy]
theorem Ok.again (ok : Ok C c) (Y) : Ok C (again c Y) :=
  ⟨fun j h => ok.honest j (again_some Y j ▸ h), fun j h => (again_some Y j).trans (ok.flagged j h),
    fun h j hj => (again_some Y j).trans (ok.done h j hj), ok.clean, ok.asked⟩
theorem bare_again {Y} (h : ∀ j, (c.y j).isSome → imgs A (Y j) = imgs A (ys c j)) : bare A (again c Y) = bare A c := by
  simp only [bare, again]; congr 1; funext j
  rcases e : c.y j with _ | y
  · rfl
  · have := h j (by simp [e]); simp only [ys, e, Option.getD_some] at this; simp [this]
theorem mem_left {b} (h : b ∈ (leftLaw C A x c).support) : ∃ Y ∈ (grid C A x c).support, b = again c Y := by
  obtain ⟨Y, hY, e⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨Y, hY, e.symm⟩
theorem mem_right {b} (h : b ∈ (rightLaw C A x c).support) :
    ∃ pl, b = { bare A c with plan := pl } ∧ pl.isSome = c.picks.isSome ∧ ∀ p, c.picks = some p → ∃ b, pl = some (planOf p b) := by
  unfold rightLaw at h
  rcases e : c.picks with _ | p <;> rw [e] at h
  · exact ⟨none, (PMF.mem_support_pure_iff _ _).1 h, rfl, nofun⟩
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact ⟨_, rfl, rfl, fun p' e' => by cases e'; exact ⟨z, rfl⟩⟩
theorem count_of {κ κ' : Type} {l : List κ} {K : κ → PMF κ'} {v} (hv : v ∈ (prodL (l.map K)).support) {P : κ → Bool} {P' : κ' → Bool}
    (h : ∀ c, ∀ b ∈ (K c).support, P' b = P c) : v.countP P' = l.countP P := by
  have := Rime.Core.Late.prodL_support hv
  clear hv
  induction l generalizing v with
  | nil => cases this; rfl
  | cons a l ih => cases this with | cons h1 h2 => simp only [List.countP_cons, ih h2, h a _ h1]
end AllLive.Proof.Late
