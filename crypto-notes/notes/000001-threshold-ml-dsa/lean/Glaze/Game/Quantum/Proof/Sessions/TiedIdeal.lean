import Glaze.Game.Quantum.Proof.Sessions.TiedPools
import Glaze.Game.Quantum.Proof.Sessions.TiedSide
import Glaze.Game.Quantum.Proof.Sessions.TiedFrame
/-! # Calls of the check by the adversary keep the invariant -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_on update_off update_ne_none)
variable (F : Ctx Γ)

theorem left_ideal (c x) (t : Sess.Top Γ) (u : LSt Γ) : leftMove F (.ideal c x) (t, u) = if ∀ i ∈ c, i ∈ F.U.1 then
    (chk c x u.1.pools).map fun r => (some r.1, t, ⟨u.1.vault, r.2⟩, u.2) else .pure (none, t, u) := by
  simp only [leftMove, under, ruling]
  split_ifs
  · rw [lawWith_map, lawWith_call, leftIn_ask, PMF.map_comp, PMF.map_comp]; rfl
  · rw [lawWith_pure, PMF.pure_map]
theorem below_ideal (c x) (t : Sess.Top Γ) (v : RSt Γ) : lawWith (below F) (down (.ideal c x)) (t, v) = if ∀ i ∈ c, i ∈ F.U.1 then
    (chk c x v.1.1.pools).map fun r => (some r.1, t, (⟨v.1.1.vault, r.2⟩, v.1.2), v.2) else .pure (none, t, v) := by
  rw [below_run F (p := down (.ideal c x)) (P := fun _ => True) ⟨trivial, fun _ => trivial⟩, side_ideal]
  split_ifs
  · rw [rightIn_ask, PMF.map_comp, PMF.map_comp]; rfl
  · rw [PMF.pure_map]
variable {F}
/-- A corrupt party proves a statement, which the right side takes under the spare content. -/
theorem Proofs.cheater {tw spare pr z z' z₁ z₁'} (H : Proofs F tw spare pr z z') {id n l ct c o r} (hl : l ∈ F.U.1) (level : Level z₁ z₁')
    (grow : Grow z' z₁') (e : pv z₁ = update (pv z) (id, n, l, ct, c, o) (some r)) (e' : pv z₁' = update (pv z') (id, n, l, spare, c, o) (some r))
    (ok : Holds z₁' id n l c o r) : Proofs F tw spare (update pr (id, n, l, ct, c, o) (some r)) z₁ z₁' := by
  have off {t : B32 × Claimed Γ → Option ℤ} {d id' n' l' d' c' o'} (h : l' ∉ F.U.1) :
      update t (id, n, l, d, c, o) (some r) (id', n', l', d', c', o') = t (id', n', l', d', c', o') := update_off fun k => h (by cases k; exact hl)
  refine ⟨level, fun id' n' l' d c' o' h => ?_, fun id' n' l' d c' o' r' h => ?_, fun id' n' l' d c' o' h k => ?_,
    fun id' n' l' d c' o' h k => ?_, fun id' n' l' d c' o' h k => ?_⟩
  · rw [e]
    by_cases k : (id', n', l', d, c', o') = (id, n, l, ct, c, o)
    · rw [k, update_on, update_on]
    · rw [update_off k, update_off k]; exact H.noted _ _ _ _ _ _ h
  · by_cases k : (id', n', l', d, c', o') = (id, n, l, ct, c, o)
    · cases k; cases update_on.symm.trans h; exact ok
    · exact (H.holds _ _ _ _ _ _ _ ((update_off k).symm.trans h)).grow grow
  · by_cases j : (id', n', l', d, c', o') = (id, n, l, spare, c, o)
    · cases j; exact .inl rfl
    · rw [e', update_off j] at k
      exact (H.corrupt _ _ _ _ _ _ h k).imp_right (.imp fun _ a => ⟨a.1, update_ne_none _ a.2⟩)
  · rw [e, off h] at k; simpa only [e', off h] using H.left _ _ _ _ _ _ h k
  · rw [e', off h] at k; simpa only [e, off h] using H.right _ _ _ _ _ _ h k
variable (F)
theorem keeps_calm {c x} (hx : Calmly c x) : Keeps F (.ideal c x) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ ⟨hl, he, hg⟩
  have e : translating F.U.1 (.ideal c x) N = (·, N) <$> down (.ideal c x) := by
    rcases c with _ | l <;> cases x <;> first | rfl | exact hx.elim | cases hx
  rw [left_ideal, rightMove, under, e, lawWith_map, below_ideal]
  split_ifs
  · rw [PMF.map_comp, PMF.map_comp]
    exact Coupled.map ((chk_calm hg.proofs.level hx).mono (fun r r' k => .inr ⟨congrArg some k.1, hl, he, hg.calm k.2⟩) le_rfl le_rfl)
  · rw [PMF.pure_map, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, hl, he, hg⟩)
theorem keeps_prove (l id n ct c o r) : Keeps F (.ideal (some l) (.prove id n ct c o r)) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ ⟨hl, he, hg⟩
  rw [left_ideal, rightMove, under, translating, lawWith_map, below_ideal]
  split_ifs with a
  · rw [PMF.map_comp, PMF.map_comp]
    refine Coupled.map ((chk_prove hg.proofs.level l id n ct N.spare c o r).mono ?_ le_rfl le_rfl)
    rintro ⟨_ | _, z₁⟩ ⟨_, z₁'⟩ ⟨rfl, k1, k2, k3, k4, k5⟩
    · exact .inr ⟨rfl, hl, he, hg.calm ⟨k1, k2, k3, k4⟩⟩
    · exact .inr ⟨rfl, hl, he, hg.repool k2 (hg.proofs.cheater (a l rfl) k1 k2 k3 k4 (k5 rfl))⟩
  · rw [PMF.pure_map, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, hl, he, hg⟩)
theorem keeps_check (a id x) : Keeps F (.ideal a (.check id x)) := by
  rintro ⟨t, u⟩ ⟨N, t', v⟩ ⟨hl, he, hg⟩
  obtain ⟨n, l, ct, c, o⟩ := x
  obtain ⟨w, h, e⟩ : ∃ w : Option (Dig × Dig), (if l ∈ F.U.1 then none else (N.twin (id, n / Γ.ρ.K, l)).filter (·.1 = ct)) = w ∧
      translating F.U.1 (.ideal a (.check id (n, l, ct, c, o))) N = (·, N) <$>
      (w.elim ((·.map fun _ => decide (l ∈ F.U.1 ∧ N.proved (id, n, l, ct, c, o) ≠ none)) <$> down (.ideal a (.tag id)))
        fun t => down (.ideal a (.check id (n, l, t.2, c, o)))) := ⟨_, rfl, by cases a <;> rfl⟩
  have P := hg.proofs
  rw [left_ideal, rightMove, under, e, lawWith_map, chk_check, PMF.pure_map]
  dsimp only at P ⊢
  rcases w with _ | w
  · rw [Option.elim_none, lawWith_map, below_ideal, chk_tag]
    split_ifs <;> simp only [PMF.pure_map] <;> refine Coupled.pure (.inr ⟨?_, hl, he, hg⟩)
    · refine congrArg some (decide_eq_decide.2 ?_)
      by_cases b : l ∈ F.U.1
      · simp only [P.noted _ _ _ _ _ _ b, b, true_and]
      · refine iff_of_false (fun k => ?_) fun k => b k.1
        obtain ⟨ct', k, -⟩ := P.left _ _ _ _ _ _ b k
        simp [b, k] at h
    · rfl
  · rw [Option.elim_some, below_ideal, chk_check]
    split_ifs at h with b
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
    obtain ⟨_, ct'⟩ := w
    obtain rfl := of_decide_eq_true h2
    split_ifs <;> simp only [PMF.pure_map] <;> refine Coupled.pure (.inr ⟨?_, hl, he, hg⟩)
    · refine congrArg some (decide_eq_decide.2 ⟨fun k => ?_, fun k => ?_⟩)
      · obtain ⟨_, j, k⟩ := P.left _ _ _ _ _ _ b k
        cases h1.symm.trans j; exact k
      · obtain ⟨_, j, k⟩ := P.right _ _ _ _ _ _ b k
        cases h1.symm.trans j; exact k
    · rfl
theorem keeps_ideal (c x) : Keeps F (.ideal c x) := by
  cases x with
  | check id x => exact keeps_check F c id x
  | prove id n ct d o r => cases c; exacts [keeps_calm F rfl, keeps_prove F _ id n ct d o r]
  | _ => exact keeps_calm F trivial

end Glaze.Game.Quantum.Sessions.Pairing
