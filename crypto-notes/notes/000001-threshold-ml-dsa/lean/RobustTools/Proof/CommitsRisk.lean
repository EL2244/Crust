import RobustTools.Proof.CommitsRun
/-! When a party takes a root that it may not pass on, the entries under this root sum to zero with chance one over `least` at most. -/
noncomputable section
namespace RobustTools.Proof.Commit
open Finset Function Classical Common Committing
open scoped ENNReal
variable {H : Type} [Fintype H] {S : Committing H}

/-- The draws under the key `κ`, moved by `a` in the ring `c`. -/
def bump (κ : S.Key) (c : S.Rg) (a : H → S.V c) : Draws S ≃ Draws S where
  toFun w i := ((w i).1 + if i.1 = κ then Pi.single c (a i.2) else 0, (w i).2)
  invFun w i := ((w i).1 - if i.1 = κ then Pi.single c (a i.2) else 0, (w i).2)
  left_inv w := by simp
  right_inv w := by simp

namespace Pub
variable {p : Pub S} {T : Tb S} {w w' : Draws S} {κ : S.Key}

omit [Fintype H] in
/-- Draws can move the honest entries by any amounts whose sum the goal allows. -/
theorem reach {c : S.Rg} {fr : S.Frame} (hc : c ∈ fr.rings) (μ : H → S.V c) (hz : ∀ z, p.fin κ = some z → z ∈ fr.P \ S.corrupt)
    (hμ : ∀ t I, p.fin κ ≠ none → p.goal κ c = some (t, I) → ∑ l ∈ fr.P \ S.corrupt, μ l ∈ I) :
    ∃ a, ∀ w l, p.val (bump κ c a w) κ l fr = p.val w κ l fr + Pi.single c (μ l) := by
  have other (a w l c') (e : c' ≠ c) : p.val (bump κ c a w) κ l fr c' = (p.val w κ l fr + Pi.single c (μ l) : S.Entry) c' := by
    simp [val, Goal.entry, bump, Finset.sum_apply, e]
  by_cases h : ∃ z t I, p.fin κ = some z ∧ p.goal κ c = some (t, I)
  · obtain ⟨z, t, I, e, e'⟩ := h
    refine ⟨update μ z (∑ l ∈ fr.P \ S.corrupt, μ l), fun w l => funext fun c' => ?_⟩
    by_cases k : c' = c
    swap
    · exact other _ _ _ _ k
    subst k
    by_cases a : l = z
    · subst a
      have s : ∑ l' ∈ (fr.P \ S.corrupt).erase l, update μ l (∑ l ∈ fr.P \ S.corrupt, μ l) l' = ∑ l' ∈ fr.P \ S.corrupt, μ l' - μ l := by
        rw [sum_congr rfl fun l' h => update_of_ne (mem_erase.1 h).1 .., ← add_sum_erase _ _ (hz l e), add_sub_cancel_left]
      simp only [val, Goal.entry, bump, Equiv.coe_fn_mk, if_pos hc, e, e', if_true, Option.elim, Finset.sum_apply, Pi.add_apply,
        Pi.single_eq_same, update_self, sum_add_distrib, s, pick_add I _ (hμ t I (by simp [e]) e')]
      abel
    · simp [val, Goal.entry, bump, hc, e, a, Ne.symm a]
  · refine ⟨μ, fun w l => funext fun c' => ?_⟩
    by_cases k : c' = c
    swap
    · exact other _ _ _ _ k
    subst k
    by_cases a : p.fin κ = some l
    · rcases e : p.goal κ c' with _ | ⟨t, I⟩
      · simp [val, Goal.entry, bump, hc, e]
      · exact absurd ⟨l, t, I, a, e⟩ h
    · simp [val, Goal.entry, bump, hc, a]

theorem knows_bump {c : S.Rg} {a : H → S.V c} (hs : p.sums κ = none)
    (h : ∀ l y, p.seat κ l = some y → y.root ≠ none ∨ y.given ≠ none → p.val (bump κ c a w) κ l y.frame = p.val w κ l y.frame) :
    p.Knows (bump κ c a w) ↔ p.Knows w := forall_congr' fun κ' => by
  by_cases e : κ' = κ
  · subst e
    refine and_congr (forall₃_congr fun l y hy => and_congr (forall₃_congr fun ρ d r => ?_) (forall₂_congr fun m r => ?_)) (by simp [hs])
    · rw [h l y hy (.inl (by simp [r]))]; rfl
    · rw [h l y hy (.inr (by simp [r]))]
  · have v := val_congr (p := p) (κ := κ') (w := bump κ c a w) (w' := w) fun l => by simp [bump, e]
    simp only [total, v]; rfl

variable (p κ) in
/-- The lists of commitments on which `v` may not pass, as things stand when it takes its root. -/
def risk (v : H) (a : S.Frame) (hs : H → Option S.Dg) : Prop := ¬ p.Full κ a.P ∨ (¬ p.freed a.blind ∧
  (¬ p.tight κ ∨ ∃ l ∈ a.P \ S.corrupt, l ≠ v ∧ ∃ y, p.seat κ l = some y ∧ y.root = none ∧ hs l ≠ some y.h))

theorem root_guess (inv : p.Inv) (clean : p.Clean T) {v : H} {x x' : Chair S} (hx : p.seat κ v = some x) (shut : x.root = none)
    (here : ¬ x.gone) (e₁ : x'.frame = x.frame) (e₂ : x'.h = x.h) (e₃ : x'.risky = p.risk κ v x.frame) (ρ : S.Dg) :
    mean (unif (Draws S)) (fun w => ind (p.Knows w ∧ p.ZeroAt T w κ v x' ρ)) ≤
      1 / S.least * mean (unif (Draws S)) fun w => ind (p.Knows w) := by
  by_cases ex : ∃ hs, T (.root κ hs) = some ρ ∧ p.risk κ v x.frame hs ∧ hs v = some x.h
  swap
  · refine le_trans (mean_le _ fun w _ => (ind_neg ?_).le) zero_le
    rintro ⟨-, hs, a, b, c, -⟩
    exact ex ⟨hs, a, e₃ ▸ b, e₂ ▸ c⟩
  obtain ⟨hs, hρ, hr, hv⟩ := ex
  obtain ⟨mem, ⟨c₀, hc₀⟩, frame⟩ := inv.frame κ v x hx
  have hz (z) (e : p.fin κ = some z) : z ∈ x.frame.P \ S.corrupt := by
    obtain ⟨y, hy, -⟩ := inv.fin κ z e
    exact frame z y hy ▸ (inv.frame κ z y hy).1
  have mine : x.given = none := by_contra fun n => here (inv.given κ v x hx n).1
  -- a ring, a large subgroup, and moves that leave all shown and all standing entries but that of `v`
  suffices h : ∃ c ∈ x.frame.rings, ∃ I : AddSubgroup (S.V c), S.least ≤ Nat.card I ∧ p.sums κ = none ∧ ∃ μ : I → H → S.V c,
      (∀ d t I', p.fin κ ≠ none → p.goal κ c = some (t, I') → ∑ l ∈ x.frame.P \ S.corrupt, μ d l ∈ I') ∧ (∀ d, μ d v = d) ∧
      ∀ d l y, l ≠ v → p.seat κ l = some y → y.root ≠ none ∨ y.given ≠ none ∨ hs l = some y.h → μ d l = 0 by
    obtain ⟨c, hc, I, hI, sums, μ, ok, own, rest⟩ := h
    choose a ha using fun d => reach hc (μ d) hz (ok d)
    refine (guess (fun d => bump κ c (a d)) (fun d w => knows_bump sums fun l y hy s => ?_) fun w d d' _ h h' => ?_).trans ?_
    · have ne : l ≠ v := by
        rintro rfl
        rw [hx] at hy; cases hy; simp [shut, mine] at s
      rw [frame l y hy, ha, rest d l y ne hy (s.imp_right .inl), Pi.single_zero, add_zero]
    · obtain ⟨hs₁, r₁, -, -, m, st, z⟩ := h
      obtain ⟨hs₂, r₂, -, -, m', st', z'⟩ := h'
      obtain rfl := (Hash.root.inj (clean.1 _ _ _ hρ r₁)).2
      obtain rfl := (Hash.root.inj (clean.1 _ _ _ hρ r₂)).2
      rw [e₁] at st st' z z'
      have gap (l) (hl : l ∈ x.frame.P) : m l c - m' l c = if l = v then (d - d' : S.V c) else 0 := by
        rcases st l hl with ⟨y, hy, o, e⟩ | ⟨σ, g, t, o⟩ <;> rcases st' l hl with ⟨y', hy', o', e'⟩ | ⟨σ', g', t', o'⟩
        · rw [hy] at hy'; cases hy'
          rw [e, e', frame l y hy, ha, ha]
          split_ifs with k
          · simp [k, own]
          · simp [rest _ l y k hy (.inr (.inr o))]
        · exact absurd (t'.trans (o'.symm.trans o)) (clean.2 _ κ l y hy)
        · exact absurd (t.trans (o.symm.trans o')) (clean.2 _ κ l y' hy')
        · have := (Hash.commit.inj (clean.1 _ _ _ t (t'.trans (o'.symm.trans o)))).2.2.1
          rw [this, sub_self, if_neg]
          rintro rfl
          exact clean.2 _ κ l x hx (t.trans (o.symm.trans hv))
      have := sum_congr rfl gap
      rw [sum_sub_distrib, z c hc, z' c hc, sub_self, sum_ite_eq', if_pos (mem_sdiff.1 mem).1] at this
      exact Subtype.ext (sub_eq_zero.1 this.symm)
    · gcongr
      rwa [← Nat.card_eq_fintype_card]
  have top (c : S.Rg) : S.least ≤ Nat.card (⊤ : AddSubgroup (S.V c)) := by
    rw [AddSubgroup.card_top, Nat.card_eq_fintype_card]; exact S.large c
  have lone {c} (I : AddSubgroup (S.V c)) (d : I) : ∑ l ∈ x.frame.P \ S.corrupt, (Pi.single v d : H → S.V c) l = d := by
    rw [sum_pi_single', if_pos mem]
  by_cases full : p.Full κ x.frame.P
  swap
  · have e : p.fin κ = none := by_contra fun n => by
      obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 n
      obtain ⟨y, hy, f, -⟩ := inv.fin κ z e
      exact full (frame z y hy ▸ f)
    refine ⟨c₀, hc₀, ⊤, top _, by_contra fun n => ?_, fun d => Pi.single v d, fun _ _ _ n => absurd e n, by simp,
      fun d l _ ne _ _ => Pi.single_eq_of_ne ne _⟩
    obtain ⟨l, y, hy, f, -⟩ := inv.sums κ n
    exact full (frame l y hy ▸ f)
  obtain ⟨shut', hr⟩ := hr.resolve_left (not_not.2 full)
  have sums : p.sums κ = none := by_contra fun n => by
    obtain ⟨l, y, hy, -, f⟩ := inv.sums κ n
    exact shut' (frame l y hy ▸ f)
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (inv.full κ v x hx full)
  obtain ⟨y, hy, -, ok, tight⟩ := inv.fin κ z e
  rw [frame z y hy] at tight
  rcases hr with loose | ⟨l₀, hl, ne, y₀, hy₀, r₀, off⟩
  · obtain ⟨c, hc, no⟩ : ∃ c ∈ x.frame.rings, ∀ t, p.goal κ c ≠ some (t, ⊥) := by
      simpa only [tight, Goal.Tight, not_forall, not_exists, exists_prop] using loose
    rcases g : p.goal κ c with _ | ⟨t, I⟩
    · exact ⟨c, hc, ⊤, top _, sums, fun d => Pi.single v d, fun _ _ _ _ n => by simp [g] at n, by simp,
        fun d l _ ne _ _ => Pi.single_eq_of_ne ne _⟩
    · refine ⟨c, hc, I, (ok c t I g).resolve_left fun b => no t (b ▸ g), sums, fun d => Pi.single v d, fun d _ _ _ n => ?_, by simp,
        fun d l _ ne _ _ => Pi.single_eq_of_ne ne _⟩
      rw [g] at n; cases n
      rw [lone]; exact d.2
  · refine ⟨c₀, hc₀, ⊤, top _, sums, fun d => Pi.single v d - Pi.single l₀ d, fun d _ I _ _ => ?_, by simp [ne.symm], fun d l y' n hy' s => ?_⟩
    · simp only [Pi.sub_apply, sum_sub_distrib, lone, sum_pi_single', if_pos hl, if_pos mem, sub_self]; exact I.zero_mem
    · have : l ≠ l₀ := by
        rintro rfl
        rw [hy₀] at hy'; cases hy'
        rcases s with s | s | s
        · exact s r₀
        · exact shut' (frame l y₀ hy₀ ▸ (inv.given κ l y₀ hy₀ s).2)
        · exact off s
      simp [n, this]
end Pub
end RobustTools.Proof.Commit
