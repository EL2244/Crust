import LargeFew.Witness.Wire.Controls
import LargeFew.Witness.Wire.Rings

/-! # The premises of the facts on values are met, the handed MACs pass Take, and pads cancel on one view -/
noncomputable section
namespace LargeFew.Witness.OnValues
open Common Common.KeyOnly SeedEngine Finset Function Classical LargeFew.Wire LargeFew.Wire.Fresh
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)
/-- A view with one position, masked at the challenge c. -/
def one (x : p.Req) (n a κ : ℕ) (c : Chal) : View p := { list := ⟨(x, n), [], 0, [⟨a, 0, κ⟩]⟩, steps := [⟨[], [⟨[], 0, c⟩], R.form.symm 0⟩] }
theorem one_sound (x : p.Req) (n a κ : ℕ) (c : Chal) (h : x.Pairs a κ) : Sound R (one R x n a κ c) := by
  refine ⟨by simp [one], ⟨by simp [one, View.picks], by simp only [one, Profile.longest, List.length_singleton]; split_ifs <;> omega⟩, ⟨by simp [one, Listing.items], by simpa [one] using h⟩, fun t y hy => ?_⟩
  obtain rfl : t = 0 := by
    have := (List.getElem?_eq_some_iff.1 hy).1
    simpa [one] using this
  obtain rfl : _ = y := Option.some.inj hy
  refine ⟨by simp [numbers, upTo, View.picks, View.told], fun i => by simp, by simp [upTo, View.picks, View.told]⟩
/-- The premises of terms_sum, two_responses and one_pad hold together at the four rows, with an honest signer and any two challenges. -/
theorem met : ∀ y ∈ ringed, ∀ (chain : Bool) (c c' : Chal), ∃ (p : Profile) (R : Rings p) (C : Finset p.Helper) (Cs : Finset p.Signer) (v v' : View p),
    p.N = y.1.N ∧ p.f = y.1.f ∧ Fine R C Cs C ∧ Sound R v ∧ Sound R v' ∧ v'.list.coin.1 = v.list.coin.1 ∧ v'.list.coin ≠ v.list.coin ∧ Fits v.list.coin.1 ∧
    (∀ key ν, (⟨key, {}, ν⟩ : Job R).Ok C v.list.coin.1) ∧ Nonempty (Named R) ∧ 0 < v.list.positions.length ∧ 0 < v'.list.positions.length ∧
    (v'.list.at 0).attempt = (v.list.at 0).attempt ∧ chal v 0 = c ∧ chal v' 0 = c' ∧ Masks v 0 ∧ Masks v' 0 ∧ (v.list.signers \ Cs).Nonempty := by
  intro y hy chain c c'
  obtain ⟨p, a1, a2, a3, a4, -, -, -, -, -, ⟨-, -, -, -, fits⟩, R, -, ok, C, Cs, cs, fine, -⟩ := inside_wire y hy 256 1 chain le_rfl le_rfl
  have : y.1.f + 1 ≤ y.1.N := by have := (ringed_ok y hy).1; unfold Size.Ok at this; omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset p.Signer)) (n := p.T) (by simp; omega)
  obtain ⟨x, fit, e1, -, -, z, hz⟩ := fits S hS
  have k := (ok.slots _ _ fit.1.2).1
  have pr : x.Pairs (nameOf x.attempts z.1 0) (nameOf x.kits z.2 0) := ⟨z, hz, 0, k, rfl, rfl⟩
  refine ⟨p, R, C, Cs, one R x 0 _ _ c, one R x 1 _ _ c', a1, a2, fine, one_sound R x 0 _ _ c pr, one_sound R x 1 _ _ c' pr, rfl, by simp [one], fit,
    fun _ _ n _ t => ⟨fun _ => rfl, fun _ => rfl⟩, ⟨⟨fun _ => {}, fun _ => {}, fun _ => ⟨0, 0, 0, 0, 0, 0⟩⟩⟩, by simp [one], by simp [one], rfl,
    by simp [one, chal, View.picks], by simp [one, chal, View.picks], by simp [one, Masks, View.picks, View.told], by simp [one, Masks, View.picks, View.told], ?_⟩
  refine sdiff_nonempty.2 fun h => ?_
  have := card_le_card h
  have f := fine.few
  simp only [one, Listing.signers, e1, hS] at this; omega
variable {R} (G : Outer R) {C : Finset p.Helper} {Cs : Finset p.Signer}
/-- The sum of the handed MACs passes the test of Take. -/
theorem take_passes (x : p.Req) (j : p.Signer) (hj : j ∈ x.signers \ Cs) (m : p.Helper → p.Signer → Word) (hm : ∀ a, ev G (macs Cs x a) = .pure (m a)) :
    ev G (macsHold C j x (∑ a ∈ x.helpers \ C, m a j)) = .pure True := by
  have inj {a b : p.Signer → Word} (q : (PMF.pure a : PMF _) = .pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (q ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have e (a) : m a = fun j => if j ∈ x.signers \ Cs ∧ p.self j ≠ some a then G (.mac x a j) else 0 := inj ((hm a).symm.trans (by
    simp only [macs, ev_each, ev_ite, ev_look, ev_pure, ← apply_ite PMF.pure, each_pure']))
  simp only [macsHold, ev_map, ev_each, ev_ite, ev_look, ev_pure, ← apply_ite PMF.pure, each_pure', PMF.pure_map]
  refine congrArg PMF.pure (eq_true ?_)
  simp only [e, hj, true_and, ite_and]
  rw [Finset.sum_ite_mem, univ_inter]
/-- On one view the pads of honest messages cancel in all four parts. -/
theorem sent_sum (v : View p) (m : p.Signer → Message R) (hm : ∀ j, ev G (send C Cs j v) = .pure (m j)) :
    ∑ j ∈ v.list.signers \ Cs, ((m j).1 - (bd G v j).1) = only v (∑ j ∈ v.list.signers \ Cs, termOf G C (G (.streams v.list.coin.1)) v j) := by
  have inj {a b : Message R} (q : (PMF.pure a : PMF _) = .pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (q ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have z := SeedEngine.Proof.Pad.sum_signed (v.list.signers \ Cs) (G (.pads v))
  simp only [fun j => inj ((hm j).symm.trans (ev_send G j v)), Prod.fst_add, add_sub_cancel_right]
  have o (a : Msg R) : only v a = onlyH v (Cut R) a := rfl
  simp only [o, ← map_sum]
  rw [sum_add_distrib]
  exact congrArg _ ((congrArg (_ + ·) z).trans (add_zero _))
end LargeFew.Witness.OnValues
