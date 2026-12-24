import Model.Skel.Renyi
namespace Skel
open Dist

/-- Order infinity: P ≤ F · Q on every nonnegative function (the max-ratio is at most F). -/
def Dom {α : Type} (F : Rat) (P Q : Dist α) : Prop :=
  ∀ g : α → Rat, (∀ x, 0 ≤ g x) → P.E g ≤ F * Q.E g

def DomBad {α : Type} (F δ : Rat) (P Q : Dist α) : Prop :=
  ∀ g : α → Rat, Test g → P.E g ≤ F * Q.E g + δ

theorem exists_cover3 {α : Type} (P Q S : Dist α) : ∃ u : List α, u.Nodup ∧
    (∀ x, P.Supp x → x ∈ u) ∧ (∀ x, Q.Supp x → x ∈ u) ∧ (∀ x, S.Supp x → x ∈ u) := by
  obtain ⟨u, hn, hu⟩ := exists_cover
    (P.atoms.map Prod.fst ++ Q.atoms.map Prod.fst ++ S.atoms.map Prod.fst)
  refine ⟨u, hn, fun x ⟨w, hw, _⟩ => hu x ?_, fun x ⟨w, hw, _⟩ => hu x ?_,
    fun x ⟨w, hw, _⟩ => hu x ?_⟩ <;> simp only [List.mem_append, List.mem_map]
  · exact Or.inl (Or.inl ⟨_, hw, rfl⟩)
  · exact Or.inl (Or.inr ⟨_, hw, rfl⟩)
  · exact Or.inr ⟨_, hw, rfl⟩

theorem dom_iff {α : Type} [DecidableEq α] {F : Rat} {P Q : Dist α} :
    Dom F P Q ↔ ∀ x, P.pmf x ≤ F * Q.pmf x := by
  constructor
  · intro h x; exact h _ (fun y => by split <;> decide)
  · intro h g hg
    obtain ⟨u, hn, hP, hQ, _⟩ := exists_cover3 P Q Q
    rw [P.E_eq_sum_pmf hn hP, Q.E_eq_sum_pmf hn hQ, ← lsum_mul_left]
    apply lsum_le; intro x _
    have := Rat.mul_le_mul_of_nonneg_right (h x) (hg x)
    grind

namespace Dom
variable {α β : Type} {F F' : Rat} {P P' Q Q' S : Dist α}

theorem refl (P : Dist α) : Dom 1 P P := fun g _ => by simp

theorem of_eqv (h : Eqv P Q) : Dom 1 P Q := fun g _ => by rw [h g]; simp

theorem congr (h : Dom F P Q) (hP : Eqv P P') (hQ : Eqv Q Q') : Dom F P' Q' :=
  fun g hg => by rw [← hP g, ← hQ g]; exact h g hg

theorem mono (h : Dom F P Q) (hF : F ≤ F') : Dom F' P Q := fun g hg =>
  Rat.le_trans (h g hg) (Rat.mul_le_mul_of_nonneg_right hF (Q.E_nonneg hg))

theorem bind {k k' : α → Dist β} (h : Dom F P Q) (hF' : 0 ≤ F')
    (hk : ∀ x, P.Supp x → Dom F' (k x) (k' x)) : Dom (F * F') (P.bind k) (Q.bind k') := by
  intro g hg
  rw [E_bind, E_bind]
  have h1 : P.E (fun x => (k x).E g) ≤ P.E (fun x => F' * (k' x).E g) :=
    E_mono_supp (fun x hx => hk x hx g hg)
  have h2 := h (fun x => F' * (k' x).E g) (fun x => Rat.mul_nonneg hF' ((k' x).E_nonneg hg))
  rw [E_mul_left] at h1 h2
  rw [E_mul_left] at h2
  grind

theorem kernel (h : Dom F P Q) (k : α → Dist β) : Dom F (P.bind k) (Q.bind k) := by
  have := h.bind (F' := 1) (by decide) (fun x _ => refl (k x))
  rwa [Rat.mul_one] at this

theorem map (h : Dom F P Q) (f : α → β) : Dom F (P.map f) (Q.map f) := h.kernel _

theorem mix (d : Dist β) {k k' : β → Dist α} (hF : 0 ≤ F)
    (hk : ∀ x, d.Supp x → Dom F (k x) (k' x)) : Dom F (d.bind k) (d.bind k') := by
  have := (refl d).bind hF hk
  rwa [Rat.one_mul] at this

end Dom

theorem RenyiLe.dom_left {α : Type} {b : Nat} {F R : Rat} {P P' Q : Dist α} (h : Dom F P P')
    (h' : RenyiLe b P' Q R) (hF : 0 ≤ F) : RenyiLe b P Q (F ^ (b+1) * R) := by
  classical
  obtain ⟨u, hn, hP, hP', hQ⟩ := exists_cover3 P P' Q
  have hd := dom_iff.mp h
  obtain ⟨hac, hS⟩ := (renyiLe_iff hn hP' hQ).mp h'
  refine (renyiLe_iff hn hP hQ).mpr ⟨fun x h0 => ?_, ?_⟩
  · have := hd x; rw [hac x h0] at this; have := P.pmf_nonneg x; grind
  · have := Rat.mul_le_mul_of_nonneg_left hS (Rat.pow_nonneg (n := b+1) hF)
    refine Rat.le_trans ?_ this
    unfold powerSum; rw [← lsum_mul_left]
    apply lsum_le; intro x _
    have h1 := pow_le_pow_left (P.pmf_nonneg x) (hd x) (b+1)
    rw [mul_pow'] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right h1
      (inv_nonneg' (Rat.pow_nonneg (n := b) (Q.pmf_nonneg x)))
    rw [Rat.div_def, Rat.div_def]; grind

theorem domBad_of_restrict {α : Type} {F : Rat} {P Q : Dist α} (bad : α → Bool)
    (h : Dom F (P.restrict (fun x => !bad x)) Q) : DomBad F (P.Pr bad) P Q := by
  intro g hg
  have h1 := h g (fun x => (hg x).1)
  rw [E_restrict] at h1
  have h2 : P.E g ≤ P.E (fun x => (if (!bad x) then g x else 0) + ind (bad x)) :=
    P.E_mono (fun x => by have := hg x; cases bad x <;> simp <;> grind)
  rw [E_add] at h2
  unfold Pr; grind

namespace Close
variable {α β : Type} {δ δ' : Rat} {P P' Q Q' S : Dist α}

theorem bind {k k' : α → Dist β} (h : Close δ P Q) (hδ' : 0 ≤ δ')
    (hk : ∀ x, P.Supp x → Close δ' (k x) (k' x)) : Close (δ + δ') (P.bind k) (Q.bind k') := by
  intro g hg
  rw [E_bind, E_bind]
  have h1 : P.E (fun x => (k x).E g) ≤ P.E (fun x => (k' x).E g + δ') :=
    E_mono_supp (fun x hx => hk x hx g hg)
  rw [E_add, E_const] at h1
  have h2 := h (fun x => (k' x).E g)
    (fun x => ⟨(k' x).E_test_nonneg hg, (k' x).E_test_le_one hg⟩)
  have h3 := Rat.mul_le_mul_of_nonneg_right P.mass_le_one hδ'
  grind

theorem kernel (h : Close δ P Q) (k : α → Dist β) : Close δ (P.bind k) (Q.bind k) := by
  have := h.bind (δ' := 0) Rat.le_refl (fun x _ => refl (k x))
  rwa [Rat.add_zero] at this

theorem mix (d : Dist β) {k k' : β → Dist α} (hδ : 0 ≤ δ)
    (hk : ∀ x, d.Supp x → Close δ (k x) (k' x)) : Close δ (d.bind k) (d.bind k') := by
  have := (refl d).bind hδ hk
  rwa [Rat.zero_add] at this

end Close

end Skel
