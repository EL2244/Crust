import Pingo.Lasting.Proof.Lines
import Pingo.Scores.Proof.Exact

/-! # A signer reads no level and no chain -/
namespace Pingo.Lasting.OnLine
open Common JointTest Pingo.Coin
variable {r : Row} {A : Mat} {x : Part} {c : Challenge} (h : OnLine r)
include h

theorem variances_ge : 64 * 1183 ^ 2 ≤ (variances r).1 ∧ 2 * 1200 ^ 2 ≤ (variances r).2 :=
  h.elim fun b m _ => Scores.Proof.variances_ge (r := b) m
theorem honest_of (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) (hx : x.Passes r) (hc : Fit c) :
    Honest (images A) (1 / 2 ^ 110) (x.party r c) := by
  obtain ⟨⟨b, m, p, rfl⟩, -⟩ := h
  exact Scores.Proof.honest_of (r := b) m hA hx hc
theorem honest_zero (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) (hx : x.Passes r) :
    Honest (images A) (1 / 2 ^ 110) (x.party r 0) := by
  obtain ⟨⟨b, m, p, rfl⟩, -⟩ := h
  exact Scores.Proof.honest_zero (r := b) m hA hx
theorem onCoset_pairs (A : Mat) (x : Part) (c : Challenge) (w : Vec 6 Fq) : (onCoset (images A) (x.party r c) w).map parts =
    given (around (√((variances r).1 + 256), √((variances r).2 + 256)) (-shifted c x.pair)) (image A · = w) :=
  h.elim fun b m _ => Scores.Proof.onCoset_pairs (r := b) m A x c w
end Pingo.Lasting.OnLine
