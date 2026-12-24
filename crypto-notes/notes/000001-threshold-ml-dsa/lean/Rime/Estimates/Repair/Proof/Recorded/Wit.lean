import Rime.Estimates.Proof.Recorded.Wit
import Rime.Estimates.Repair.Proof.Recorded.Last
import Rime.Estimates.Repair.Proof.Recorded.WitSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (forged forged_exists)
variable {G : Setting}
export Rime.Estimates.Recorded (point_forged at_iff session bind_mem give_mem bind_eq calls head_one one_ne lost kept)
theorem bites : Bites := fun G S k i hi j hj ne oi oj => by
  refine ⟨1, forged 1, session S [], kept k _ fun _ ⟨_, _, _, ⟨_, h⟩, _⟩ => (nomatch h), lost hi k _, kept k _ ?_, ?_⟩
  · rintro has ⟨S', ct, m, ⟨a, b⟩, all⟩
    obtain rfl := bind_eq (List.mem_filter.1 b).1
    obtain ⟨pts, y, g, -⟩ := all j hj oj
    simpa using (List.mem_filter.1 g).2
  · have stays {n} (h : (i, n) ∈ session S []) : (i, n) ∈ (session S []).filter fun e => ¬ (e.1 = j ∧ e.2 matches .answer ..) :=
      List.mem_filter.2 ⟨h, by simp [ne]⟩
    exact (at_iff (noDraw_new calls ..)).2 (Bool.eq_false_iff.2 fun e => ((eval_new _).1 e).2.2 ⟨one_ne k, S, 0, 0,
      ⟨i, stays (bind_mem hi)⟩, i, hi, oi, _, [], stays (give_mem hi), List.mem_singleton_self _,
      (mem_heads _).2 ⟨mem_points (stays (give_mem hi)) (List.mem_singleton_self _), head_one k⟩⟩)
theorem tests : Tests := fun G S k j hj hon => by
  let g : Bytes → Out := fun y => if y = [] then 0 else 1
  have t (m : ℕ) (o : Out) (l : Bytes) : take (m + 1) o ++ l ≠ [] := fun e => by
    have := congrArg List.length e
    rw [List.length_append, take, List.length_take, List.length_ofFn, List.length_nil] at this; omega
  have ok : (Hop.eval g (pointOf (call (R := fun _ => Out)) k (format [] []) (forged 1))).isSome := by
    have t' : take 48 (1 : Out) ≠ [] := by simpa using t 47 1 []
    simp [pointOf, forged, (forged_exists 1).choose_spec, verify, recompute, digest, size, centred, g, t 63, t']
  refine ⟨forged 1, kept k _ fun _ ⟨_, _, _, ⟨_, h⟩, _⟩ => (nomatch h), ?_, session S [], lost hj k _, kept k _ ?_, g, ?_⟩
  · refine (at_iff (noDraw_new calls ..)).2 (Bool.eq_false_iff.2 fun e => ?_)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((eval_new _).1 e).2.1
    exact one_ne k ((head_point _ hz).trans (by change take 48 (0 : Out) = zero; decide))
  · rintro has ⟨S', ct, m, ⟨a, b⟩, -⟩
    simpa using (List.mem_filter.1 b).2
  · rw [fixed_eval _ (noDraw_new calls ..), (eval_new _).2 ⟨by simp, ok, fun u => u.1 ?_⟩]
    obtain ⟨-, S', _, _, ⟨a, b⟩, all⟩ := u
    obtain rfl := bind_eq b
    obtain ⟨pts, y, a, b, d⟩ := all j hj hon
    simp [session] at a; obtain ⟨-, -, rfl⟩ := a; simp at b
    rw [b.2] at d
    exact ((mem_heads _).1 d).2.trans (by change take 48 (0 : Out) = zero; decide)
theorem zeroed : Zero := fun ρ W S k ⟨i, hi⟩ => by
  obtain ⟨x, hx⟩ := point_forged 0 k (format [] [])
  refine ⟨forged 0, session S x, (at_iff (noDraw_new calls ..)).2 ((eval_new _).2 ⟨by simp, by rw [hx]; rfl, fun t => t.1 ?_⟩),
    (at_iff (noDraw_old calls ..)).2 (Bool.eq_false_iff.2 fun e => ?_)⟩
  · rw [head_point _ hx]; change take 48 (0 : Out) = zero; decide
  · obtain ⟨-, y, hy, w⟩ := (eval_old _).1 e
    obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
    exact w ⟨S, 0, 0, ⟨i, bind_mem hi⟩, fun j hj _ => ⟨_, give_mem hj, List.mem_singleton_self _⟩⟩
end Rime.Estimates.Repair.Recorded
