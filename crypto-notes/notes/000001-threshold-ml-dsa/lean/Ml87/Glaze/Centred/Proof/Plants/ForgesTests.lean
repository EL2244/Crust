import Ml87.Glaze.Centred.Proof.Plants.ForgesDefs
-- A copy of `Glaze.Centred.Proof.Plants.ForgesTests` at the constants of ML-DSA-87.
/-! # Forged tags: the calls that test a value -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Forging
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} {C : Finset (Party Γ.ρ)} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}
variable {b : Notes π Γ.ρ} {T : Table π Γ R₀} {ω g : Cells Γ R₀}

theorem Tracks.beside {β β' : Type} {L : Party Γ.ρ → β → β' → Prop} {i : Party Γ.ρ} {d : β} {d' : β'} {f : Party Γ.ρ → OnLow π Γ R₀ β} {f' : Party Γ.ρ → OnLow π Γ R₀ β'}
    (own : L i d d') (h : ∀ j ≠ i, Tracks T (L j) (f j) (f' j)) : Tracks T (fun v v' => ∀ j, L j (v j) (v' j)) (beside i d f) (beside i d' f') :=
  Tracks.each fun j => by
    by_cases e : j = i
    · subst e; simpa using Tracks.pure own
    · simpa [e] using h j e
/-- Calls that read public points alone. -/
theorem step_plain {y : Chan π Γ} (q : Notes π Γ.ρ → OnLow π Γ R₀ y.Ans) (one : ∀ g b, fixedAt g (code C 1 z u y b) = (·, b) <$> q b)
    (two : ∀ b, code C 2 z u y b = (·, b) <$> q b) : Step C z u y :=
  step_of (fun _ _ _ => False) (fun _ _ => by simp) fun b _ _ g good _ fits _ => by
    rw [one, two]; exact (Tracks.refl _).bind fun _ _ e => .pure ⟨e ▸ rfl, fun _ k => fits.keeps good k⟩
theorem step_pub (y) : Step C z u (.pub y) := step_plain (fun _ => low (.pub y)) (fun _ _ => by simp [code, fixedAt, low]) fun _ => rfl
theorem step_root (i cm G) : Step C z u (.root i cm G) := step_plain _ (fun _ _ => by simp only [code, fixedAt_map, fixedAt_pub]; rfl) fun _ => rfl
theorem step_use (i cm y) : Step C z u (.use i cm y) :=
  step_plain (fun b => do y.read (fun p => low (.pub p)) (← low (.pub (.root ((b.sec (i, cm)).sid.getD 0) y.group (among (b.sec (i, cm)).seeds y.group)))))
    (fun _ _ => by cases y <;> simp [code, fixedAt, low, rootAt, Use.read]) fun _ => by simp [code, rootAt]

theorem step_take (i cm cms parcels) : Step C z u (.take i cm cms parcels) := by
  refine step_of (fun b T ω => ∃ j, ∃ x ∈ linkOf C z i (parcels j).ct, ω (.tag j i (cms j) x (Box.only j i (parcels j).box)) = (parcels j).tag)
    (fun b T => hits fun j => ?_) fun b T ω g good o fits n => ?_
  · rcases e : linkOf C z i (parcels j).ct with _ | x
    · simp
    · simpa using hit (.tag j i (cms j) x (Box.only j i (parcels j).box)) (· = (parcels j).tag) (guess _).le
  simp only [code, taking, fixedAt_bind, fixedAt_pure, fixedAt_beside]
  refine (Tracks.beside (L := fun j (a a' : Option (Capsule π × Box Γ.ρ)) => a.map (·.1) = a'.map (·.1) ∧
    ∀ U, Deals j U → i ∉ U.1 → a.map (·.2 U) = a'.map (·.2 U)) ⟨rfl, fun _ _ _ => rfl⟩ fun j ne => ?_).bind fun got got' l => .pure ?_
  · rcases e : linkOf C z i (parcels j).ct with _ | x
    · refine (?_ : Tracks T Eq _ _).mono fun _ _ e => e ▸ ⟨rfl, fun _ _ _ => rfl⟩
      simp only [tagAt, padAt, e, Option.elim_none, ne_eq, not_true_eq_false, and_false, if_false, fixedAt_bind, fixedAt_pub, fixedAt_pad, fixedAt_tag, fixedAt_same, fixedAt_ite, fixedAt_map, fixedAt_pure]
      exact .refl _
    · simp only [tagAt, padAt, e, Option.elim_some, ne_eq, reduceCtorEq, not_false_eq_true, and_true, if_false, fixedAt_bind, fixedAt_pub, fixedAt_pad, fixedAt_tag, fixedAt_same, fixedAt_ite, fixedAt_map,
        fixedAt_pure, one_ne_zero, le_refl, if_true, Nat.not_ofNat_le_one, LawfulMonad.pure_bind, map_pure]
      by_cases s : Sent C z b T (.tag j i (cms j) x (Box.only j i (parcels j).box))
      · obtain ⟨ct, tag, m, l⟩ := s
        obtain rfl : ct = (parcels j).ct := (linkOf_ct l).symm.trans (linkOf_ct e)
        obtain ⟨a, a'⟩ := fits.mail _ _ _ _ _ _ _ m l
        rw [a, m]
        by_cases t : (parcels j).tag = tag
        · rw [if_pos t, if_pos (by rw [t])]
          exact .pure ⟨rfl, fun U d n => by simp [a' U d n]⟩
        · rw [if_neg t, if_neg fun c => t (by cases c; rfl)]
          exact .pure ⟨rfl, fun _ _ _ => rfl⟩
      · rw [if_neg fun c => n ⟨j, x, e, (fits.free _ s).symm.trans c.symm⟩, if_neg fun c => s ⟨_, _, c, e⟩]
        exact .pure ⟨rfl, fun _ _ _ => rfl⟩
  · have e₁ : (∀ j ≠ i, got j ≠ none) = ∀ j ≠ i, got' j ≠ none := propext (forall₂_congr fun j _ => by
      rw [Ne, Ne, ← Option.map_eq_none_iff (f := (·.1)), (l j).1, Option.map_eq_none_iff])
    have e₂ : (fun j => (got j).map (·.1)) = fun j => (got' j).map (·.1) := funext fun j => (l j).1
    have e₃ (U) (n : i ∉ U.1) : ((anyOf (Deals · U)).bind fun j => (got j).map (·.2 U)) = (anyOf (Deals · U)).bind fun j => (got' j).map (·.2 U) :=
      Option.bind_congr fun j d => (l j).2 U (Keys.anyOf_spec (P := (Deals · U)) d) n
    refine ⟨?_, fun T' k => fits.frame good k rfl rfl rfl (fun y s => ?_) (fun y U x n s => ?_) fun y s => ?_⟩
    · simp only [e₁, e₂]; congr 6; funext U; split
      · rfl
      · next n => rw [e₃ U n]
    all_goals by_cases e : y = (i, cm)
    · subst e; simp only [update_self]; split <;> simp
    · dsimp only; rwa [update_of_ne e]
    · subst e; simp only [update_self]; split <;> simp [n, s]
    · dsimp only; rwa [update_of_ne e]
    · subst e; have := (good.fine.stage i cm).2.1 s; have := o.2.1; omega
    · simp [update_of_ne e]

theorem step_meet (i cm same) : Step C z u (.meet i cm same) := by
  refine step_of (fun b T ω => let s := b.sec (i, cm); let sid := s.sid.getD 0
      ∃ l, ∃ y ∈ (s.sent l).bind (fun e => linkOf C z l e.1), ∃ r ∈ T (.pub (.root sid {i, l} (among s.seeds {i, l}))), ω (.same sid l i y r) = same l)
    (fun b T => hits fun l => ?_) fun b T ω g good o fits n => ?_
  · rcases ((b.sec (i, cm)).sent l).bind (fun e => linkOf C z l e.1) with _ | x
    · simp
    rcases T _ with _ | r
    · simp
    · simp only [Option.mem_def, Option.some.injEq, exists_eq_left']; exact hit (.same _ l i x r) (· = same l) (guess _).le
  obtain ⟨sid, hs⟩ := Option.ne_none_iff_exists'.1 ((good.fine.stage i cm).2.2 (.inl o.2))
  dsimp only at n; rw [hs, Option.getD_some] at n
  simp only [code, meeting, fixedAt_bind, fixedAt_pure, fixedAt_beside, hs, Option.getD_some]
  refine (Tracks.beside (L := fun _ => Eq) rfl fun l ne => ?_).bind fun ok ok' l => .pure ?_
  · by_cases hl : l ∈ C
    · rcases (b.sec (i, cm)).sent l with _ | e <;> simp only [hl, not_true_eq_false, and_false, if_false, Option.elim_none, Option.elim_some, fixedAt_pure,
        sameAt, linkOf_bad hl, rootAt_low (show 1 < 4 by omega), rootAt_low (show 2 < 4 by omega), fixedAt_bind, fixedAt_pub, fixedAt_pad, fixedAt_tag, fixedAt_same] <;> exact .refl _
    obtain ⟨e, he, hx⟩ := good.sent i cm l (by rw [o.2]; omega) hl ne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (good.roots i cm sid l hs)
    have bad (s : ¬ Sent C z b T (.same sid l i x r)) : (g (.same sid l i x r) = same l) = False :=
      eq_false fun c => n ⟨l, x, by simp [he, hx], r, hr, (fits.free _ s).symm.trans c⟩
    simp only [hl, not_false_eq_true, and_true, Nat.not_ofNat_le_one, if_false, le_refl, if_true, he, Option.elim_some, sameAt, hx, one_ne_zero,
      rootAt_low (show 1 < 4 by omega), rootAt_low (show 2 < 4 by omega), fixedAt_bind, fixedAt_pub, fixedAt_pad, fixedAt_tag, fixedAt_same, fixedAt_pure, LawfulMonad.pure_bind, bind_assoc]
    refine .left hr ?_
    rcases ho : b.owner (sid, l) with _ | cm'
    · exact .pure (bad fun s => good.said _ _ _ s.1 ho)
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 (good.roots l cm' sid i ((good.fine.owner ..).1 ho))
    refine .right hr (.right (pair_comm l i ▸ hr') (.pure ?_))
    by_cases s : Sent C z b T (.same sid l i x r)
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 s.1
      obtain ⟨-, s₁, s₂⟩ := s
      rw [fits.said _ _ _ _ _ _ hv s₁ s₂]
      simp only [linkAt, rootOf, ho, Option.bind_some, Option.bind_eq_some_iff, hr', Option.some.injEq] at s₁ s₂
      obtain ⟨e', h₁, h₂⟩ := s₁
      simp [hv, s₂, h₁, (linkOf_ct h₂).symm.trans (linkOf_ct hx)]
    · rw [bad s]
      refine (eq_false fun c => s ⟨by simp [c.2.1], ?_, by simp [rootOf, ho, hr', c.1]⟩).symm
      obtain ⟨e', h₁, h₂⟩ := Option.map_eq_some_iff.1 c.2.2
      simp [linkAt, ho, h₁, h₂, hx]
  · obtain rfl : ok = ok' := funext l
    refine ⟨rfl, fun T' k => fits.frame good k rfl rfl rfl (fun y s => ?_) (fun y U x n s => ?_) fun y s => ?_⟩
    all_goals by_cases e : y = (i, cm)
    · subst e; simp only [update_self]; split <;> simp
    · dsimp only; rwa [update_of_ne e]
    · subst e; simpa using s
    · dsimp only; rwa [update_of_ne e]
    · subst e; simp
    · simp [update_of_ne e]

end Glaze.Game.Generated.Plants.Forging
