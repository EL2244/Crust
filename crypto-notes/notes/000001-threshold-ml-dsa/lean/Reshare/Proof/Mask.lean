import Reshare.Statement.Mask
import Reshare.Proof.Shift

/-! The shares are those of the form that deals weighted shares, and the masks move with the secret. -/

namespace Reshare.Mask
open Shift

variable {F P : Type} [Field F] [DecidableEq P] {p : Plan F P}

theorem share_eq (s : F) (ω : Coins p) (m : Table p) (k : ℕ) (i : P) :
    share p s ω m k i = Shift.share p s ω k i := by
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    cases k with
    | zero => rw [share, Shift.share]
    | succ r =>
      rw [share, Shift.share]
      split
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih _ (Nat.lt_succ_of_le (p.source_le r))]
        ring
      · rfl

theorem keeps : Keeps := by
  intro F P _ _ p s ω m k S hk hS
  simp only [share_eq]
  exact Shift.keeps F P p s ω k S hk hS

/-- The translation of the masks. -/
noncomputable def move (p : Plan F P) (E : ℕ → Finset P) (δ : F) : Table p := fun r j =>
  weight p (p.dealers r) j * (δ * (vanish p (E (p.source r))).eval (p.x j))

variable {E : ℕ → Finset P}

theorem opened_offset (hE : ∀ k, (E k).card ≤ p.degree k) (s δ : F) (ω : Coins p) (m : Table p) :
    opened p (s + δ) (ω + offset p E δ) (m + move p E δ) = opened p s ω m := by
  funext r j
  simp only [opened, share_eq, share_offset hE s δ ω _ ((p.source_le r).trans r.isLt.le), Pi.add_apply, move]
  split
  · ring
  · rfl

theorem view_offset (hE : ∀ k, (E k).card ≤ p.degree k) (s δ : F) (ω : Coins p) (m : Table p) (a : Place p)
    (ha : a.2 ∈ E a.1.val) : view p (s + δ) (ω + offset p E δ) (m + move p E δ) a = view p s ω m a := by
  have old := Shift.view_offset hE s δ ω a ha
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp only [view, share_eq]
    exact congrArg Prod.fst old
  · funext r j
    simp only [view]
    split
    · next c =>
      have hz : (vanish p (E (r.val + 1))).eval (p.x a.2) = 0 := vanish_mem p (c.1 ▸ ha)
      simp only [offset, move, Prod.snd_add, Pi.add_apply, poly_add, poly_smul, poly_vanish hE, hz]
      ring
    · rfl
  · exact congrArg (fun v => v.2.2) old
  · funext r
    simp only [view]
    split
    · next c =>
      have hz : (vanish p (E (p.source r))).eval (p.x a.2) = 0 := vanish_mem p (c.1 ▸ ha)
      simp [move, hz]
    · rfl

theorem mem_exposed {τ : List (Entry p)} {e : Entry p} (he : e ∈ τ) : e.1.2 ∈ exposed p τ e.1.1.val := by
  simp only [exposed, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨e, ⟨he, by simp⟩, rfl⟩

theorem hides : Hides := by
  intro F P _ _ _ _ p next n o τ hE s s'
  obtain ⟨δ, rfl⟩ : ∃ δ, s' = s + δ := ⟨s' - s, by ring⟩
  have same : ∀ ω m, ∀ e ∈ τ, view p (s + δ) (ω + offset p (exposed p τ) δ) (m + move p (exposed p τ) δ) e.1 =
      view p s ω m e.1 := fun ω m e he => view_offset hE s δ ω m e.1 (mem_exposed he)
  classical
  unfold count
  refine Finset.card_equiv (Equiv.addRight (offset p (exposed p τ) δ, move p (exposed p τ) δ)) fun c => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add,
    opened_offset hE]
  exact and_congr_right fun _ => ⟨transcript_congr (next o) _ _ n τ (same c.1 c.2),
    transcript_congr (next o) _ _ n τ fun e he => (same c.1 c.2 e he).symm⟩

end Reshare.Mask
