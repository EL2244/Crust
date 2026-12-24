import QuorumLock.Proof.Hiding.Seeds
/-! # The ideal run reads the multipliers of called messages alone -/
open Finset
open scoped BigOperators ENNReal
namespace QuorumLock
open Shared.QueryTrees

variable {P : Params}

def qName : Query P → Option (P.Slot × P.Msg)
  | .multHash s g => some (s, g)
  | .lock s _ g _ => some (s, g)
  | _ => none

def Voted (st : IdealState P) (a : P.Slot × P.Msg) : Prop := ∃ j, st.2.votes a.1 j = some a.2

variable {φ : P.Slot → P.Free} {T : P.Input → P.Salt × P.Payload} {e : P.Label → P.Salt × P.Payload}
  {H ρ : P.Slot × P.Msg → Fin P.K → P.F}

theorem determined_local {votes : P.Honest → Option P.Msg} {s : P.Slot} {g : P.Msg} (hv : ∀ j g', votes j = some g' → ρ (s, g') = H (s, g'))
    (hg : ρ (s, g) = H (s, g)) (k : P.Kind) : Determined ρ votes s g k ↔ Determined H votes s g k := by
  unfold Determined
  rw [hg, inSpan_local _ (fun g' => H (s, g')) (fun g' => ρ (s, g')) votes hv]

theorem upd_agree {votes : P.Honest → Option P.Msg} {s : P.Slot} {g : P.Msg} (hv : ∀ j g', votes j = some g' → ρ (s, g') = H (s, g'))
    (hg : ρ (s, g) = H (s, g)) (i : P.Honest) : ∀ j g', Function.update votes i (some g) j = some g' → ρ (s, g') = H (s, g') := by
  intro j g' h
  by_cases e : j = i
  · subst e; simp at h; subst h; exact hg
  · rw [Function.update_of_ne e] at h; exact hv j g' h

theorem step_local (st : IdealState P) (q : Query P) (hv : ∀ a, Voted st a → ρ a = H a) (hq : ∀ a, qName q = some a → ρ a = H a) :
    idealStep ⟨φ, ρ, T, e⟩ st q = idealStep ⟨φ, H, T, e⟩ st q := by
  have hv' : ∀ s j g', st.2.votes s j = some g' → ρ (s, g') = H (s, g') := fun s j g' h => hv (s, g') ⟨j, h⟩
  cases q with
  | saltHash q => rfl
  | multHash s g => rw [ideal_he, ideal_he]; simp only [hq (s, g) rfl]
  | deal s ψ => rw [ideal_mat, ideal_mat]
  | lockHash q =>
    rw [ideal_hl, ideal_hl]
    obtain ⟨s, g, sa, i, k, y⟩ := q
    have iff : (∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), st.2.ψ s = some ψ ∧
          st.2.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧ y = P.val ψ (φ s) (ρ (s, g)) i k ∧
          Determined ρ (st.2.votes s) s g k) ↔ (∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), st.2.ψ s = some ψ ∧
          st.2.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧ y = P.val ψ (φ s) (H (s, g)) i k ∧
          Determined H (st.2.votes s) s g k) := by
      refine exists_congr fun hi => exists_congr fun ψ => exists_congr fun u => and_congr_right fun _ =>
        and_congr_right fun h2 => ?_
      have hg := hv' s ⟨i, hi⟩ g (by simp [SimState.votes, h2])
      rw [determined_local (hv' s) hg, hg]
    simp only [Coins.step]
    congr 2
    by_cases hc : ∃ (hi : i ∉ P.Corrupt) (ψ : P.Known) (u : P.Kind → Bool), st.2.ψ s = some ψ ∧
          st.2.voted s ⟨i, hi⟩ = some (g, sa, u) ∧ u k = true ∧ y = P.val ψ (φ s) (H (s, g)) i k ∧
          Determined H (st.2.votes s) s g k
    · refine (dif_pos (iff.2 hc)).trans (Eq.symm ((dif_pos hc).trans ?_))
      rcases k with j | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
    · exact (dif_neg (fun h => hc (iff.1 h))).trans (Eq.symm ((dif_neg hc).trans rfl))
  | tag s i j =>
    rw [ideal_tag, ideal_tag]
    simp only [Coins.step]
    cases st.2.ψ s with
    | none => rfl
    | some ψ =>
      cases h : st.2.voted s i with
      | none => rfl
      | some x =>
        obtain ⟨g, sa, u⟩ := x
        simp only [hv' s i g (by simp [SimState.votes, h])]
  | lock s i g p =>
    have hg := hq (s, g) rfl
    by_cases ho : st.2.Accepts s i
    · obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 ho.1
      have hd : drawn ρ (st.2.votes s) s i g = drawn H (st.2.votes s) s i g := by
        funext k; unfold drawn; exact decide_eq_decide.2 (not_congr (determined_local (upd_agree (hv' s) hg i) hg k))
      rw [ideal_lock st g p hψ ho.2, ideal_lock st g p hψ ho.2]
      simp only [istVote, cellOf, hd, hg]
    · rw [ideal_lock_no st g p ho, ideal_lock_no st g p ho]

theorem spanHit_local (st : IdealState P) (q : Query P) (l l' : List P.LockInput) (hv : ∀ a, Voted st a → ρ a = H a)
    (hq : ∀ a, qName q = some a → ρ a = H a) : SpanHit ⟨φ, ρ, T, e⟩ st l q ↔ SpanHit ⟨φ, H, T, e⟩ st l' q := by
  cases q with
  | lock s i g p =>
    have hu := upd_agree (votes := st.2.votes s) (s := s) (fun j g' h => hv (s, g') ⟨j, h⟩) (hq (s, g) rfl) i
    simp only [SpanHit, SlotSpan]
    refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun ⟨j, hj⟩ => and_congr_right fun _ => ?_
    rw [hu j t hj, inSpan_local _ (fun g' => H (s, g')) (fun g' => ρ (s, g')) _ hu]
  | _ => exact Iff.rfl

theorem voted_step (c : Coins P) (st : IdealState P) (q : Query P) (a : P.Slot × P.Msg) (h : Voted (idealStep c st q).2 a) :
    Voted st a ∨ qName q = some a := by
  cases q with
  | saltHash q => exact Or.inl h
  | multHash s g => exact Or.inl h
  | deal s ψ => rw [ideal_mat] at h; split_ifs at h <;> exact Or.inl h
  | lockHash q => rw [ideal_hl] at h; exact Or.inl h
  | tag s i j => rw [ideal_tag] at h; exact Or.inl h
  | lock s i g p =>
    by_cases ho : st.2.Accepts s i
    · obtain ⟨ψ, hψ⟩ := Option.ne_none_iff_exists'.1 ho.1
      rw [ideal_lock st g p hψ ho.2] at h
      obtain ⟨j, hj⟩ := h
      simp only [istVote, SimState.votes, upd2] at hj
      split_ifs at hj with e
      · right
        obtain ⟨s', g'⟩ := a
        simp only [Option.map_some, Option.some.injEq] at hj e
        rw [← hj, e.1]; rfl
      · exact Or.inl ⟨j, hj⟩
    · rw [ideal_lock_no st g p ho] at h; exact Or.inl h

end QuorumLock
