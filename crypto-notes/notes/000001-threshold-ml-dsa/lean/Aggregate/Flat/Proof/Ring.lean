import Aggregate.Flat.Proof.Digest.Field

/-! # The ring rounds are sound, and take their steps -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.FrontProof Aggregate.Flat.DigestRing
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Circuit.Compact (W)
open Aggregate.Iop.StreamProof

theorem rounds_doomed {step Tr} (h : Fits (R := F) step Tr) :
    ∀ k c p, c ≠ Tr k p → Doomed κ (fun o => o.1 = Tr 0 o.2) (ringRounds step (List.range k).reverse (c, p))
  | 0, _, _, hc => hc
  | k + 1, _, _, hc => by
    rw [List.range_succ, List.reverse_append]
    exact fun m => doomed_ground_of (by norm_num) _ (h.bad drawF_mass (readF m.1) (readF m.2) hc) (by decide +kernel)
      fun x hx => rounds_doomed h k _ _ hx

/-- The statement, read as one whose digest takes no round. -/
abbrev Pub.bare (P : Pub) : Digested := ⟨P, false, 0, 0⟩
theorem Pub.summed (P : Pub) (h4 : 4 ≤ P.r) (hn : P.r ≤ P.n + 4) {o : Rows} {z : ℕ → ℕ → W} (h : P.Summed o z) :
    ∑ y ∈ range (2 ^ P.r), eqR P.r (cat 4 (fun k => o.xu (4 + k)) o.xs) y * ofCoords (o.V y) =
      ∑ m ∈ range 12, o.weight m * segExt P.bare z m o.xs o.xu := by
  let B : Ext G := { four with d := 0 }
  let o' : Sums F G := ⟨o.V, o.weight, o.xs, o.xu, 0, 0, 0⟩
  have pw (l t : ℕ) (ht : t < six.d) : P.bare.power six B o' l t = P.power o l t := by
    simp only [Pub.power, Digested.power, if_pos ht, Digested.slots, Bool.false_eq_true, if_false, add_zero]
    rfl
  have hs : P.bare.Summed six B o' z := fun y hy t ht => by
    simp only [pw _ t ht]
    exact h y hy t ht
  have := summed_left six_ok h4 hn hs
  simp only [show ∀ v, six.of v = ofCoords v from fun _ => rfl] at this
  exact this

theorem ring_sound : RingSound := by
  intro P z ⟨hp, _, hs⟩ ⟨j, hj, hbad⟩
  have hnr : P.n ≤ 10 ∧ 4 ≤ P.r ∧ P.r ≤ P.n + 4 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega
  obtain ⟨i₀, hi⟩ := rows_ne six P.bare z six_ok hj hbad
  have e0 : 0 ≤ epsF := by unfold epsF; positivity
  refine doomed_ground_of (by norm_num) _ ((chance_ext drawF_mass (fun j => rows six P.bare z j i₀) (hj.trans_le hs) hi).trans
    (mul_le_mul_of_nonneg_right (show (P.n : ℚ) ≤ 10 by exact_mod_cast hnr.1) e0))
    (by decide +kernel) fun tf htf => ?_
  let g (i : ℕ) : F := if h : i < 256 then
    ∑ j ∈ range (2 ^ P.n), eqZ P.n (point (drawF ∘ tf)) j * rows six P.bare z j ⟨i, h⟩ else 0
  refine doomed_ground_of (by norm_num) _ (chance_ext drawF_mass (n := 8) g i₀.2 (by simp only [g, dif_pos i₀.2]; exact htf))
    (by decide +kernel) fun ρ hρ => ?_
  set t := point (drawF ∘ tf)
  set r := point (drawF ∘ ρ)
  have hG : Deg 2 fun xs => cube (last six P.bare z r xs) 8 0 := Deg.sum _ fun u _ => deg_last_xs six P.bare z r _
  refine Doomed.bind (fun a ha => Doomed.bind (fun b hb v => ?_)
    (rounds_doomed (fits_plain (deg_last_xu six P.bare z r a.2)) 8 a.1 0 fun e => ha ?_))
    (rounds_doomed (fits_slots hG t) P.n 0 0 fun e => hρ ?_)
  · refine doomed_check.2 fun hc => doomed_ret.2 fun hR => hb ?_
    have := (P.summed hnr.2.1 hnr.2.2 (hR fun y t => Fin.is_lt _)).symm.trans hc
    rw [cube_zero]
    exact (by linear_combination -this : b.1 = ∑ m ∈ range 12, P.weight r a.2 b.2 m * segExt P.bare z m a.2 b.2 -
      524091 * (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ m ∈ range 5, P.weight r a.2 b.2 m +
      (∑ j ∈ range P.s, eqR P.n a.2 j) * ∑ k ∈ range 6, P.weight r a.2 b.2 (6 + k))
  · rw [cube_zero, both, prod_range_zero, one_mul]
    exact e
  · rw [Set.mem_ofPred_eq, show 2 ^ 8 = 256 from rfl, sum_range]
    refine Eq.trans ?_ e.symm
    rw [cube]
    simp only [both_mix, g, Fin.is_lt, dif_pos, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [last_bool six P.bare z r hs (mem_range.1 hj), mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem follows_rounds' (step : ℕ → F → F → F → F → F) : ∀ (ks : List ℕ) st, Follows (ringRounds step ks st)
    ((List.range ks.length).flatMap fun _ => [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)),
      .draw (Decode.word.pair (Decode.pi 6 Decode.word))])
  | [], _ => rfl
  | _ :: ks, _ => by
    rw [List.length_cons, flatMap_const_succ]
    have h3 := Keeps.surjective (pi_uniform 3 word_uniform)
    exact follows_send (pair_onto h3 h3) fun _ => follows_ground (pair_uniform word_uniform (pi_uniform 6 word_uniform))
      fun _ => follows_rounds' step ks _

theorem follows_ring (P : Pub) : Follows P.ring P.ringSteps := by
  have h6 := pi_uniform 6 word_uniform
  have e : P.ringSteps = .draw (Decode.word.pair (Decode.pi P.n (Decode.pi 6 Decode.word))) ::
      .draw (Decode.word.pair (Decode.pi 8 (Decode.pi 6 Decode.word))) ::
      (((List.range (List.range P.n).reverse.length).flatMap fun _ => [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)),
        .draw (Decode.word.pair (Decode.pi 6 Decode.word))]) ++
      (((List.range (List.range 8).reverse.length).flatMap fun _ => [.msg ((Decode.pi 3 Decode.word).pair (Decode.pi 3 Decode.word)),
        .draw (Decode.word.pair (Decode.pi 6 Decode.word))]) ++ [.msg (Decode.pi (2 ^ P.r) (Decode.pi 6 Decode.word))])) := by
    simp only [Pub.ringSteps, tested, List.map_append, List.map_cons, List.map_nil, List.map_flatMap, List.length_reverse,
      List.length_range, List.range_add, List.flatMap_append, List.flatMap_map, List.cons_append, List.nil_append,
      List.append_assoc]
  rw [e]
  exact follows_ground (pair_uniform word_uniform (pi_uniform _ h6)) fun _ =>
    follows_ground (pair_uniform word_uniform (pi_uniform _ h6)) fun _ =>
    follows_bind (fun _ => follows_bind (fun _ => follows_send (Keeps.surjective (pi_uniform _ h6)) fun _ =>
      follows_check (follows_ret _)) (follows_rounds' _ _ _)) (follows_rounds' _ _ _)

end Aggregate.Flat
