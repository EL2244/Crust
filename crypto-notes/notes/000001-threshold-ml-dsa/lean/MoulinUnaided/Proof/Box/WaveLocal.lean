import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.WaveMean
open Moulin
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {U : Type}

namespace Local
variable (ω : Local)
abbrev gate := ω.1.1
abbrev cell := ω.1.2.1
abbrev digit := ω.1.2.2.1
abbrev cover := ω.1.2.2.2.1
abbrev veil := ω.1.2.2.2.2
abbrev spare := ω.2
end Local
abbrev Spare (U : Type) := Local × Local × U
abbrev Moves (U : Type) := Spare U → Local × U
def keep : Moves U := fun p => (p.1, p.2.2)
def onDigits (e : Fin 256 → F) : Moves Unit := fun p =>
  (((p.1.gate, p.1.cell, p.2.1.digit, p.1.cover, p.1.veil), ∑ g, p.1.digit g * e g), ())
def onGate (e0 e1 e2 : F) : Moves Unit := fun p =>
  (((p.2.1.gate, p.2.1.cell, p.1.digit, p.1.cover, p.1.veil), p.1.spare * e0 + p.1.gate * e1 + p.1.cell * e2), ())
def showVeil : Moves F := fun p => (((p.1.gate, p.1.cell, p.1.digit, p.1.cover, p.2.1.veil), p.1.spare), -p.1.veil)
def showSpare : Moves F := fun p => ((p.1.1, p.2.1.spare), p.1.spare - p.1.veil)
def onCover (c : Vec 5 Fp) (v : F → F) : Moves (Vec 5 Fp) := fun p =>
  (((p.1.gate, p.1.cell, p.2.1.digit, p.2.1.cover, p.1.veil), p.1.spare), c + cov (v p.1.veil) p.1.cover)
def fold (p : Local × U) : Local × U := (((p.1.gate, p.1.cell, p.1.digit, p.1.cover, p.1.veil + p.1.spare), p.1.spare), p.2)

section
variable [Fintype U] [AddCommGroup U]
theorem carries_keep : Carries (keep : Moves U) 0 := .onto (fun _ _ => rfl) fun b => ⟨(b.1, 0, b.2), rfl⟩
theorem carries_fold : Carries (fold : Local × U → Local × U) 0 :=
  .onto (fun _ _ => Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (add_add_add_comm ..))))) rfl) rfl)
    fun b => ⟨(((b.1.gate, b.1.cell, b.1.digit, b.1.cover, b.1.veil - b.1.spare), b.1.spare), b.2),
      Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (sub_add_cancel ..))))) rfl) rfl⟩
end
theorem carries_onDigits {e : Fin 256 → F} (he : e ≠ 0) : Carries (onDigits e) 0 := by
  obtain ⟨g, hg⟩ := ne_iff.1 he
  refine .onto (fun a b => ?_) fun b => ⟨(((b.1.gate, b.1.cell, Pi.single g (b.1.spare / e g), b.1.cover, b.1.veil), 0),
    b.1, ()), ?_⟩
  · refine Prod.ext (Prod.ext rfl ?_) rfl
    show ∑ k, (a.1.digit k + b.1.digit k) * e k = ∑ k, a.1.digit k * e k + ∑ k, b.1.digit k * e k
    simp only [add_mul, sum_add_distrib]
  · have h : ∑ k, (Pi.single g (b.1.spare / e g) : Fin 256 → F) k * e k = b.1.spare := by
      rw [sum_eq_single g (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zero_mul]) fun h => absurd (mem_univ g) h,
        Pi.single_eq_same, div_mul_cancel₀ _ hg]
    exact Prod.ext (Prod.ext rfl h) rfl
theorem carries_onGate {e0 e1 e2 : F} (he : e0 ≠ 0 ∨ e1 ≠ 0 ∨ e2 ≠ 0) : Carries (onGate e0 e1 e2) 0 := by
  have some (y : F) : ∃ a b c : F, a * e0 + b * e1 + c * e2 = y := by
    rcases he with h | h | h
    exacts [⟨y / e0, 0, 0, by simp [h]⟩, ⟨0, y / e1, 0, by simp [h]⟩, ⟨0, 0, y / e2, by simp [h]⟩]
  refine .onto (fun a b => ?_) fun b => ?_
  · refine Prod.ext (Prod.ext rfl ?_) rfl
    show (a.1.spare + b.1.spare) * e0 + (a.1.gate + b.1.gate) * e1 + (a.1.cell + b.1.cell) * e2 =
      a.1.spare * e0 + a.1.gate * e1 + a.1.cell * e2 + (b.1.spare * e0 + b.1.gate * e1 + b.1.cell * e2)
    ring
  · obtain ⟨x, y, z, h⟩ := some b.1.spare
    exact ⟨(((y, z, b.1.digit, b.1.cover, b.1.veil), x), b.1, ()), Prod.ext (Prod.ext rfl h) rfl⟩
theorem carries_showVeil : Carries showVeil 0 :=
  .onto (fun _ _ => Prod.ext rfl (neg_add ..))
    fun b => ⟨(((b.1.gate, b.1.cell, b.1.digit, b.1.cover, -b.2), b.1.spare), b.1, 0), Prod.ext rfl (neg_neg _)⟩
theorem carries_showSpare : Carries showSpare 0 :=
  .onto (fun _ _ => Prod.ext rfl (add_sub_add_comm ..))
    fun b => ⟨((b.1.1, b.2 + b.1.veil), b.1, 0), Prod.ext rfl (add_sub_cancel_right ..)⟩
theorem carries_onCover (hv : Covers) (c : Vec 5 Fp) (v : F → F) :
    Carries (onCover c v) (avg (unif F) fun x => if v x = 0 then 1 else 0) := fun f hf => by
  let V := Vec 5 Fp
  let old : Lens (Spare V) (Fin 429 → F) := Lens.fst.comp (Lens.fst.comp (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp Lens.fst))))
  let veil : Lens (Spare V) F := Lens.fst.comp (Lens.fst.comp (Lens.snd.comp (Lens.snd.comp (Lens.snd.comp Lens.snd))))
  let draw : Lens (Spare V) V := Lens.snd.comp Lens.snd
  let new (p : Spare V) : Local := ((p.1.gate, p.1.cell, p.2.1.digit, p.2.1.cover, p.1.veil), p.1.spare)
  have h0 : Carries (fun p : Spare V => (new p, p.2.2)) 0 := .onto (fun _ _ => rfl) fun b => ⟨(b.1, b.1, b.2), rfl⟩
  have h1 := old.fresh (fun p α => f (new p, c + cov (v p.1.veil) α)) fun _ _ => rfl
  have h2 := draw.fresh (fun p u => f (new p, u)) fun _ _ => rfl
  refine h1.trans_le (le_trans ?_ (add_le_add ((h0 f hf).trans_eq (add_zero _)) (veil.law _).le))
  refine le_trans (mean_mono _ fun p _ => ?_) ((mean_add ..).trans_le (add_le_add h2.ge le_rfl))
  by_cases h : v p.1.veil = 0
  · exact (mean_le _ fun _ _ => hf _).trans ((if_pos h).ge.trans le_add_self)
  · exact le_add_right ((hv.2.2.2.2 _ h fun u => f (new p, c + u)).trans (mean_unif_add' c fun u => f (new p, u))).le
theorem veil_hits (hs : Spreads) (y : F) : avg (unif F) (fun x => if x + y = 0 then 1 else 0) = unit := by
  simp only [add_eq_zero_iff_eq_neg]
  rw [mean_unif_point, hs.1, unit, Nat.cast_pow]
end MoulinUnaided.Box.Waves
