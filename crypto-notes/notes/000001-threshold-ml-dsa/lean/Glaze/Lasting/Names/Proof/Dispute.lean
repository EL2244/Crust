import Glaze.Lasting.Names.Statement.Dispute

/-! # The dispute: values of pairs cancel, and a party that follows the steps passes each rule -/

noncomputable section

namespace Glaze.Lasting.Names

open Finset Matrix
open scoped Classical

section
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V'] {N : ℕ} {S : Finset (Fin N)}

theorem signed_congr {j : Fin N} {a b : Fin N → V} (h : ∀ i ∈ S.erase j, a i = b i) : signed S j a = signed S j b :=
  sum_congr rfl fun i hi => by rw [h i hi]

theorem map_signed (f : V →+ V') (j : Fin N) (a : Fin N → V) : f (signed S j a) = signed S j fun i => f (a i) := by
  unfold signed
  rw [map_sum]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem signed_add (j : Fin N) (a b : Fin N → V) : signed S j (fun i => a i + b i) = signed S j a + signed S j b := by
  unfold signed
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp only [neg_add]

/-- If both ends of each pair give one value, the signed sums of all members add up to 0. -/
theorem sum_signed (a : Fin N → Fin N → V) (h : ∀ j ∈ S, ∀ i ∈ S.erase j, a j i = a i j) :
    ∑ j ∈ S, signed S j (a j) = 0 := by
  have e : ∀ j ∈ S, signed S j (a j) =
      ∑ i ∈ S, (if j < i then a j i else 0) - ∑ i ∈ S, (if i < j then a i j else 0) := by
    intro j hj
    rw [← sum_sub_distrib, ← sum_erase_add _ _ hj]
    simp only [lt_irrefl, if_false, sub_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_gt_of_ne (mem_erase.1 hi).1 with c | c
    · simp [c, c.not_gt, h j hj i hi]
    · simp [c, c.not_gt]
  rw [sum_congr rfl e, sum_sub_distrib, sum_comm, sub_self]

end

variable {R Λ Key Hash : Type} [CommRing R] [Fintype Λ] {N : ℕ}

/-- The inner product with `χ` as an additive map. -/
def dot (χ : Λ → R) : (Λ → R) →+ R := ⟨⟨fun v => χ ⬝ᵥ v, dotProduct_zero χ⟩, dotProduct_add χ⟩

theorem signed_q (t : Dispute R Λ Key Hash N) (j h : Fin N) :
    (signed t.S j fun i => t.q (t.key j i) h) = t.pad (t.pc · h) j + t.χ ⬝ᵥ t.pad t.veil j := by
  have := map_signed (S := t.S) (dot t.χ) j fun i => t.veil (t.key j i)
  simp only [Dispute.q, signed_add, Dispute.pad]
  exact congrArg _ this.symm

theorem cancelClaim : CancelClaim := by
  intro R Λ Key Hash _ _ N t h hh d2 same own
  have z := sum_signed (S := t.S) (fun j i => t.answer j i h) same
  rw [← sum_erase_add _ _ hh, signed_congr own, signed_q, ← sum_congr rfl d2, sum_sub_distrib] at z
  unfold Dispute.Holds Dispute.target
  rw [dotProduct_sub, dotProduct_sum]
  linear_combination z

variable {t : Dispute R Λ Key Hash N}

theorem swap_mem {S : Finset (Fin N)} {a b : Fin N} (ha : a ∈ S) (hb : b ∈ S.erase a) : a ∈ S.erase b :=
  mem_erase.2 ⟨(mem_erase.1 hb).1.symm, ha⟩

/-- A key that is held or opened and passes the record of a member that follows the steps is its key. -/
theorem Dispute.Forms.key_eq (c : t.Clean) {j a : Fin N} (f : t.Forms j) (ha : a ∈ t.S.erase j) {k : Key}
    (hk : ∃ a b, k = t.key a b ∨ t.opened a b = some k) (pass : t.hash k ∈ t.records j a) : k = t.key j a := by
  rw [f.signs a ha] at pass
  exact c hk ⟨j, a, .inl rfl⟩ pass

theorem Dispute.Forms.same_key (c : t.Clean) {j i : Fin N} (f : t.Forms j) (f' : t.Forms i) (hj : j ∈ t.S)
    (hi : i ∈ t.S.erase j) : t.key j i = t.key i j :=
  f'.key_eq c (swap_mem hj hi) ⟨j, i, .inl rfl⟩ (f.stored i hi)

theorem Dispute.Forms.not_named (c : t.Clean) (hL : t.listed ⊆ t.S) {j : Fin N} (f : t.Forms j) : ¬t.Named j := by
  rintro (⟨h, hh, hj, d⟩ | ⟨a, ha, k, e, pass, h, hh, d⟩)
  · refine d ?_
    unfold Dispute.D2
    rw [signed_congr fun i hi => f.answers i hi h hh, signed_q, f.opens h (mem_erase.2 ⟨hj, hL hh⟩), Dispute.claims,
      dotProduct_add]
    ring
  · exact d (by rw [f.answers a ha h hh, f.key_eq c ha ⟨a, j, .inr e⟩ pass])

theorem formsClaim : FormsClaim := by
  intro R Λ Key Hash _ _ N t c hL
  refine ⟨fun j hj f => ⟨f.not_named c hL, fun i hi f' => ?_⟩, fun all h hh => ?_⟩
  · cases e : t.opened j i with
    | none => rfl
    | some k =>
      obtain ⟨h, hh, ne⟩ := (f.only i hi k e).1
      exact absurd (by rw [f.answers i hi h hh, f'.answers j (swap_mem hj hi) h hh, f.same_key c f' hj hi]) ne
  · refine cancelClaim R Λ Key Hash N { t with answer := fun j i h => t.q (t.key j i) h } h hh (fun j hj => ?_)
      (fun a ha b hb => ?_) fun _ _ => rfl
    · change t.ρ j h - t.χ ⬝ᵥ t.sent j = signed t.S j fun i => t.q (t.key j i) h
      rw [signed_q, (all j (mem_erase.1 hj).2).opens h (swap_mem hh hj), Dispute.claims, dotProduct_add]
      ring
    · change t.q (t.key a b) h = t.q (t.key b a) h
      rw [(all a ha).same_key c (all b (mem_erase.1 hb).2) ha hb]

theorem Dispute.Follows.not_mute {j : Fin N} (f : t.Follows j) : ¬t.Mute j := by
  rintro ⟨b, hb, ⟨k, e, d⟩ | ⟨d, e, -⟩⟩
  · obtain ⟨⟨h, hh, ne⟩, rfl⟩ := f.only b hb k e
    rcases d with d | d
    · exact d (f.stored b hb)
    · exact ne ((f.answers b hb h hh).trans (d h hh).symm)
  · exact f.shown b hb d e

/-- If no member is named or silent in D2 and D3, both ends of each pair gave one value. -/
theorem Dispute.agree (quiet : ∀ b ∈ t.S, ¬t.Named b ∧ ¬t.Mute b) {a b : Fin N} (ha : a ∈ t.S)
    (hb : b ∈ t.S.erase a) : ¬t.Differ a b := by
  intro d
  have one : ∀ {a b : Fin N}, a ∈ t.S → b ∈ t.S.erase a → t.opened a b = none := by
    intro a b ha hb
    cases e : t.opened a b with
    | none => rfl
    | some k =>
      by_cases fit : t.hash k ∉ t.records b a ∨ ∀ h ∈ t.listed, t.answer b a h = t.q k h
      · exact absurd ⟨b, hb, .inl ⟨k, e, fit⟩⟩ (quiet a ha).2
      · push Not at fit
        exact absurd (.inr ⟨a, swap_mem ha hb, k, e, fit⟩) (quiet b (mem_erase.1 hb).2).1
  exact (quiet a ha).2 ⟨b, hb, .inr ⟨d, one ha hb, one (mem_erase.1 hb).2 (swap_mem ha hb)⟩⟩

theorem Dispute.Follows.loud {h : Fin N} (f : t.Follows h) (hS : h ∈ t.S) (hh : h ∈ t.listed) :
    ¬∀ b ∈ t.S, ¬t.Named b ∧ ¬t.Mute b := by
  intro quiet
  refine f.reports.1 hh (cancelClaim R Λ Key Hash N t h hS (fun j hj => ?_) (fun a ha b hb => ?_)
    fun i hi => f.answers i hi h hh)
  · by_contra c
    exact (quiet j (mem_erase.1 hj).2).1 (.inl ⟨h, hh, (mem_erase.1 hj).1.symm, c⟩)
  · by_contra c
    exact Dispute.agree quiet ha hb ⟨h, hh, c⟩

theorem disputeClaim : DisputeClaim := by
  intro R Λ Key Hash _ _ N t c hL
  have calm : ∀ j ∈ t.S, t.Follows j → ¬t.Silent j := by
    rintro j hj f (d | ⟨d, quiet⟩)
    · exact f.not_mute d
    · exact f.loud hj d quiet
  have some : (¬∀ b ∈ t.S, ¬t.Named b ∧ ¬t.Mute b) → ∃ j ∈ t.S, ¬t.Follows j ∧ (t.Named j ∨ t.Mute j) := fun d => by
    push Not at d
    obtain ⟨j, hj, d⟩ := d
    have d' : t.Named j ∨ t.Mute j := by tauto
    exact ⟨j, hj, fun f => d'.elim (f.toForms.not_named c hL) f.not_mute, d'⟩
  refine ⟨calm, fun h hS f fail => some (f.loud hS (f.reports.2 fail)), fun ⟨h, hh⟩ => ?_⟩
  by_cases quiet : ∀ b ∈ t.S, ¬t.Named b ∧ ¬t.Mute b
  · exact ⟨h, hL hh, fun f => f.loud (hL hh) hh quiet, .inr (.inr ⟨hh, quiet⟩)⟩
  · obtain ⟨j, hj, nf, d⟩ := some quiet
    exact ⟨j, hj, nf, d.imp id .inl⟩

theorem earlyClaim : EarlyClaim := by
  intro R Key Hash _ N m n t G z ct ps hs hv
  have hp : ∀ j, t.pad t.veil j = G *ᵥ t.pad ps j := fun j => by
    have := map_signed (S := t.S) (Matrix.mulVecLin G).toAddMonoidHom j fun i => ps (t.key j i)
    simp only [Dispute.pad, hv]
    exact this.symm
  refine ⟨fun h hh => ?_, fun j y ax nz => ?_, fun e h => by rw [Dispute.q, hv]⟩
  · rw [Dispute.target, hp, ← sum_erase_add _ z hh, ← sum_erase_add _ ct hh, add_sub_cancel_right, add_sub_cancel_right,
      mulVec_add, mulVec_sum]
    simp only [hs, sum_sub_distrib]
    abel
  · intro sa res ph hz
    rw [Dispute.claims, hp, hs, hz]
    simp only [ph, res, sa, mulVec_add, mulVec_sub]
    abel

theorem finalClaim : FinalClaim := by
  intro R Λ Key Hash _ _ N t lane hv
  have hp : ∀ j, t.pad t.veil j = -t.pad lane j := fun j => by
    have := map_signed (S := t.S) (negAddMonoidHom (α := Λ → R)) j fun i => lane (t.key j i)
    simp only [Dispute.pad, hv]
    exact this.symm
  refine ⟨fun j hj c hc => ⟨?_, ?_⟩, fun e h => by rw [Dispute.q, hv, dotProduct_neg, sub_eq_add_neg]⟩
  · rw [Dispute.claims, hp, hc]; abel
  · rw [Dispute.target, hp, ← sum_erase_add _ t.sent hj, hc]; abel

end Glaze.Lasting.Names

end
