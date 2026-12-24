import Refine.Freshet.Witness.Honest.Live
import Refine.Freshet.Witness.Honest.Real
/-! # The crate's bodies meet all premises together, and too few votes give nothing -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical

theorem bodiesJoin : BodiesJoin := fun hc hw K Q hK hk n m okn fit => by
  obtain ⟨O, re, -, R, hg, -⟩ := bodiesMeet hc K Q hK hk
  obtain ⟨r, e₁, hr⟩ := spec_imp_exists (settings.1 n)
  obtain ⟨x, rfl, hx⟩ := (if_pos okn).mp hr
  obtain ⟨grp, e₃, gi, -⟩ := spec_imp_exists ((groups O).1 (X := Freshet.made K Q) x _ m (arr 32#usize fun _ => 7) ⟨hw, R, hx⟩)
  rw [show bytes (arr 32#usize fun _ => 7).val = .replicate 32 7 from (bytes_arr 32#usize _).trans (List.ofFn_const ..)] at gi
  have eq : bytesG O "freshet/rho" (.replicate 32 7) 32 =
      bytesG (oracles Fips204.Keccak.cshake256) "freshet/rho" (.replicate 32 7) 32 := by unfold bytesG; rw [re.g]; rfl
  have ex := expands
  rw [← eq] at ex
  obtain ⟨l, rl⟩ := hg ⟨⟨n.val⟩, membersOf m, _, O.mat _⟩ ex
  exact ⟨O, x, _, grp, _, re, e₁, e₃, ⟨hw, R, gi, fit⟩, rfl, l, rl rfl⟩

section
variable [Lock] {s : Setting}
/-- The tally is closed and holds ballots of the listed parties alone. -/
def Few (x : Tally) (L : List ℕ) : Prop := x.opened = [] ∧ ∀ i, x.Has i → i ∈ L
theorem Few.add {x y : Tally} {L : List ℕ} (h : Few x L) {i : ℕ} {vote : Bytes} (e : x.add s i vote = .ok y) : Few y (i :: L) := by
  unfold Tally.add at e
  split_ifs at e with c
  obtain ⟨b, -, e⟩ := Laying.bind_ok e
  cases e
  refine ⟨h.1, fun j hj => by_contra fun n => ?_⟩
  rw [List.mem_cons, not_or] at n
  refine n.2 (h.2 j ?_)
  unfold Tally.Has Tally.ballot at hj ⊢
  split_ifs at hj ⊢ with d
  · exact hj
  · rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD] at hj
theorem few_new (lock : ℕ) (dig : Bytes) : Few (.new s lock dig) [] := ⟨rfl, fun i h => by
  unfold Tally.Has Tally.ballot Tally.new at h
  split at h
  · cases h
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate] at h
    split at h <;> cases h⟩
theorem Few.closed {x : Tally} {L : List ℕ} (h : Few x L) (c : L.length < s.t) (O : Oracles) (order : List ℕ) :
    (x.open O s order).opened = [] := by
  have : (x.present s).length ≤ L.length := (List.subperm_of_subset ((rising_nodup (parties_rising s)).filter _)
    fun i hi => h.2 i (of_decide_eq_true (List.mem_filter.1 hi).2)).length_le
  rw [Tally.open, if_pos (.inr (by omega)), h.1]
theorem few_fold {σ : Type} {f : σ → ℕ × Bytes → Except Spec.Abort σ} {t : σ → Tally}
    (hf : ∀ x v y, f x v = .ok y → ∃ w, (t x).add s v.1 w = .ok (t y)) (votes : List (ℕ × Bytes)) {x y : σ} {L : List ℕ} (h : Few (t x) L)
    (e : votes.foldlM f x = .ok y) : ∃ L', Few (t y) L' ∧ L'.length = L.length + votes.length := by
  induction votes generalizing x L with
  | nil => cases e; exact ⟨L, h, rfl⟩
  | cons v votes ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨w, e1, e2⟩ := Laying.bind_ok e
    obtain ⟨_, e3⟩ := hf _ _ _ e1
    obtain ⟨L', a, b⟩ := ih (h.add e3) e2
    exact ⟨L', a, by rw [b, List.length_cons, List.length_cons]; omega⟩
end

theorem needsVotes : NeedsVotes := fun O T M votes order c => by
  refine ⟨fun r e => ?_, fun z o coins e => ?_⟩
  · obtain ⟨L, h, l⟩ := few_fold (s := T.s) (t := Spec.Rows.tally) (fun x v y e => by
      unfold Spec.Rows.add at e
      split at e
      · cases e
      obtain ⟨b, e1, e⟩ := Laying.bind_ok e
      cases e; exact ⟨_, e1⟩) votes (few_new ..) e
    exact if_pos (h.closed (by simpa [l] using c) O order)
  · obtain ⟨L, h, l⟩ := few_fold (s := T.s) (t := Spec.Shares.tally) (fun x v y e => by
      unfold Spec.Shares.add at e
      split at e
      · cases e
      split at e
      · cases e
      obtain ⟨b, e1, e⟩ := Laying.bind_ok e
      cases e; exact ⟨_, e1⟩) votes (few_new ..) e
    unfold Spec.Shares.assemble
    dsimp only
    split
    · rfl
    · rw [if_pos (h.closed (by simpa [l] using c) O order)]

end Refine.Freshet.Prepare.Honest
