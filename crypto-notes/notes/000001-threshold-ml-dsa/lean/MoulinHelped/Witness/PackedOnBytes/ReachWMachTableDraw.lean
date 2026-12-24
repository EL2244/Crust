import MoulinHelped.Proof.LinkDeferLaw
import MoulinHelped.Witness.PackedOnBytes.ReachWMachStreams
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem draw_exists (m : ℕ) (hm : m ∈ [Moulin.P, q]) (v : Fin (2 ^ 21) → Fin m) :
    ∃ s : Stream, ∀ k : Fin (2 ^ 21), s.draw m k = v k := by
  by_contra hno
  have h1 := Linking.Defer.draws_law m hm v
  have h0 : {s : Stream | ¬ s.Spent m ∧ ∀ k : Fin (2 ^ 21), s.draw m k = (v k : ℕ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun s h => hno ⟨s, h.2⟩
  rw [h0, MeasureTheory.measure_empty] at h1
  have h2 : (unif Stream).toOuterMeasure {s | ¬ s.Spent m} = 0 :=
    (ENNReal.div_eq_zero_iff.1 h1.symm).resolve_right (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m))
  have h3 := Byte.spent_rare m hm
  have h4 : (unif Stream).toOuterMeasure {s | s.Spent m} = 1 := by
    rw [PMF.toOuterMeasure_apply_eq_one_iff]
    intro s hs
    by_contra hn
    exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 h2) hs hn
  rw [h4] at h3
  exact absurd h3 (not_le.2 (ENNReal.ofReal_lt_one.2 ((div_lt_one (pow_pos two_pos _)).2 (one_lt_pow₀ one_lt_two (by decide)))))

theorem side_lt (h : Bool) (a : Twin) : side h a < modulus h := by
  cases h
  · exact ZMod.val_lt a.1
  · exact ZMod.val_lt a.2

theorem stream_exists (h : Bool) (a : Fin (2 ^ 21) → Twin) : ∃ s : Stream, ∀ k : Fin (2 ^ 21), s.draw (modulus h) k = side h (a k) :=
  draw_exists (modulus h) (by cases h <;> simp [modulus]) fun k => ⟨side h (a k), side_lt h (a k)⟩

def streamOf (h : Bool) (a : Fin (2 ^ 21) → Twin) : Stream := (stream_exists h a).choose
theorem streamOf_draw (h : Bool) (a : Fin (2 ^ 21) → Twin) (k : Fin (2 ^ 21)) : (streamOf h a).draw (modulus h) k = side h (a k) :=
  (stream_exists h a).choose_spec k

theorem wide_reached (g : Oracles) (w : Vals) (hw : w ∈ (fixed g drawWideMask).support) : ∃ v : Fin 4 → Stream, wideOf v = w := by
  have e : fixed g drawWideMask = (unif (Fin 4 → Stream)).map wideOf := by
    rw [Byte.wide_law]
    rfl
  rw [e] at hw
  obtain ⟨v, -, hv⟩ := (PMF.mem_support_map_iff _ _ _).1 hw
  exact ⟨v, hv⟩
end MoulinHelped.ByteMove.PkWit.R5
