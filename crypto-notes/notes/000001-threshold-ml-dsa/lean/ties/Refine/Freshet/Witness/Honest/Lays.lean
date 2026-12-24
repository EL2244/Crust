import Refine.Freshet.Witness.Honest.Run
import Refine.Freshet.Proof.Prepare.Lot.Sort
/-! # The order of the dealers and the places of keys and nonces -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut zeros pack seedBytes shuffled bodyOf blend lagrange points)
open Refine.RangeKeys.Honest (Curve Low)
open Refine.Nilas (label byteList bodyBytes)
variable {R : Run}

theorem lays (h : R.Fair) : R.Lays := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sizes
  obtain ⟨⟨k, kc⟩, -⟩ := h.fits
  obtain ⟨v1, n1, n2, v2, rfl, k1, k2⟩ := keyCount_ok kc
  have sp := h.ok.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have p : R.order.Perm R.S := Refine.RangeKeys.shuffled_perm _ _ le_rfl
  have sub : ∀ i ∈ R.order.take (R.g.s.f + 1), i ∈ R.S := fun i hi => p.subset (List.mem_of_mem_take hi)
  have no : R.order.Nodup := p.nodup_iff.2 (rising_nodup h.rising)
  have q : R.makers.Perm (R.order.take (R.g.s.f + 1)) :=
    (List.perm_ext_iff_of_nodup ((rising_nodup (parties_rising R.g.s)).filter _) (no.sublist (List.take_sublist ..))).2 fun i => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun c => c.2, fun c => ⟨rising_mem h.rising (sub i c), c⟩⟩
  have hS : R.S ⊆ R.g.s.parties := fun i hi => rising_mem h.rising hi
  refine ⟨p, ⟨by rw [q.length_eq, List.length_take, p.length_eq]; omega,
      ⟨(parties_rising R.g.s).1.filter _, fun i hi => (parties_rising R.g.s).2 i (List.mem_of_mem_filter hi)⟩,
      fun i hi => List.mem_of_mem_take (q.subset hi), fun i hi => sub i (q.subset hi)⟩,
    ⟨⟨h.rising.1.sublist (List.take_sublist ..), fun i hi => h.rising.2 i (List.mem_of_mem_take hi)⟩,
      by rw [Run.base, List.length_take]; omega, List.take_subset _ _⟩, fun i κ hκ => ?_, fun v hv j hj => ?_,
    ⟨Nat.min_le_left .., fun e => ?_⟩, v1, by omega, k1, k2⟩
  · obtain ⟨a, -, -, b, -⟩ := sort_ok (O := R.O) h.fits h.ok R.dealt i
    exact b _ (Laying.pick_mem (a ▸ hκ))
  · obtain ⟨a, b, -⟩ := (layout R.O R.g R.sh R.dealt h.ok h.fits).2 R.S R.order hS p.subset no (by rw [p.length_eq]; omega) v
      (by rw [p.length_eq]; exact hv) j hj
    exact ⟨p.subset a, (sort_ok (O := R.O) h.fits h.ok R.dealt _).2.2.2.2.2 _ (List.mem_append_right _ b)⟩
  · rw [Run.supply, e, parties_length, Shape.nonces, Shape.kept]
    refine min_eq_left ((Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 ?_)
    have a := Nat.div_add_mod (R.sh.views * (R.g.s.f + 1) + R.g.s.n - 1) R.g.s.n
    have b := Nat.mod_lt (R.sh.views * (R.g.s.f + 1) + R.g.s.n - 1) (show 0 < R.g.s.n by omega)
    show R.sh.views * (R.g.s.f + 1) ≤ _
    generalize R.g.s.n * _ = y at a ⊢
    omega

end Refine.Freshet.Prepare.Honest
