import Refine.Freshet.Witness.Blame.CaughtNeededRun
import Refine.Freshet.Witness.Honest.Live
/-! # The showing of an honest misfit fails a dealer that passed examine -/
noncomputable section
namespace Refine.Freshet.Prepare.Caught
open Common Rust Spec Classical Honest Blame Polynomial
open Refine.RangeKeys (range_map_get cut_length cut_get)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut zeros seedBytes points)
open Refine.Nilas (byteList)
open Fips204.Keccak (cshake256)
open Sharing Greet
variable {R : Run} {out : Deal}

/-- All values of G mod q are 1, and the number of values in the spares is not zero mod q. -/
structure Ones (R : Run) : Prop extends Seven R where
  (ones : R.O.values = fun _ _ _ _ => 1) (count_ne : ((R.g.s.width * R.sh.spares : ℕ) : Fq) ≠ 0)

theorem sum_moves (h : Ones R) : (sumsAt R out 7 3)[0]! ≠
    (spotSums R.O R.g R.sh (mark R out) 7 (gather R.g (R.high 7 3) (spared R out 7)))[0]! := by
  have ok := sort_ok (O := R.O) h.fits h.ok (mark R out) 7
  have w0 : 0 < R.g.s.width := by have := h.ok.sizes; unfold Setting.width; omega
  have len : (gather R.g (R.high 7 3) (spared R out 7)).length = R.g.s.width * R.sh.spares := by
    rw [gather, length_flatMap (m := R.g.s.width) fun a ha => by
      have := lot_room (spare_lt ok a ha); rw [cut_length, (values h.toFair).highLen]; omega, spared, ok.2.1]
  have e : gather R.g (highs R 7 3) (spared R out 7) = (gather R.g (R.high 7 3) (spared R out 7)).map (· + tilt R 3) := by
    simp only [highs, and_self, if_true, gather, List.map_flatMap, cut, List.map_take, List.map_drop]
  have wc : weightCount (R.g.s.width * R.sh.spares) R.g.s.width = R.g.s.width + R.sh.spares := by
    rw [weightCount, show R.g.s.width * R.sh.spares + R.g.s.width - 1 = R.g.s.width - 1 + R.g.s.width * R.sh.spares by omega,
      Nat.add_mul_div_left _ _ w0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [sumsAt, e, spotSums, spotSums, range_map_get _ Nat.two_pos, range_map_get _ Nat.two_pos, Nat.mul_zero, Nat.mul_zero, List.drop_zero,
    valsG, h.ones, score_shift w0 len fun k hk => range_map_get _ (by omega)]
  exact fun c => mul_ne_zero (tilt_facts h.toSeven).2.2 h.count_ne (by linear_combination c)
theorem place (h : Seven R) {k : ℕ} (hk : k < 7) : R.S[k]! = k + 1 ∧ k < R.S.length := by
  rw [h.all]; interval_cases k <;> decide
theorem shape_eq (h : Seven R) (F : Tilted R out) : (judged R out).counted.dealt.shape = R.sh ∧ (judged R out).counted.dealt.sid = R.sid ∧
    (judged R out).counted.dealt.named = [] := by
  rw [judged, tally, kept_eq h F]; exact ⟨rfl, rfl, rfl⟩
/-- Only the sums of party 3 for dealer 7 differ from those of the true points. -/
theorem gave_true (h : Ones R) (F : Tilted R out) {k l : ℕ} (hk : k < 7) (hl : l ∈ voices) :
    Gave R.O R.g (judged R out) k l (R.high R.S[k]! l) ↔ ¬ (k = 6 ∧ l = 3) := by
  obtain ⟨e, lt⟩ := place h.toSeven hk
  have at' : (judged R out).sums[(judged R out).senders.idxOf l]! = R.S.flatMap (sumsAt R out · l) :=
    (Refine.RangeKeys.Honest.map_at (fun l => R.S.flatMap (sumsAt R out · l)) (List.idxOf_lt_length_of_mem hl)).trans
      (congrArg (fun l => R.S.flatMap (sumsAt R out · l)) (at_idxOf hl))
  rw [Gave, at', (shape_eq h.toSeven F).1,
    show (judged R out).counted.sorted[(judged R out).counted.dealers[k]! - 1]! = _ from lots_all h.toSeven (Laying.pick_mem lt),
    cut_flatMap (f := (sumsAt R out · l)) (m := 2) (fun _ _ => spot_len ..) lt]
  show sumsAt R out R.S[k]! l = spotSums R.O R.g R.sh (mark R out) R.S[k]! (gather R.g (R.high R.S[k]! l) (spared R out R.S[k]!)) ↔ _
  rw [e]
  by_cases c : k = 6 ∧ l = 3
  · obtain ⟨rfl, rfl⟩ := c
    exact iff_of_false (fun c => sum_moves h (congrArg (·[0]!) c)) (· ⟨rfl, rfl⟩)
  · exact iff_of_true (by rw [sumsAt, highs, if_neg fun d => c ⟨by omega, d.2⟩]) c
theorem decoded (h : Seven R) (F : Tilted R out) {k : ℕ} (hk : k < 7) : Decoded R.g (judged R out) k (R.drawn R.S[k]!) := by
  have lt := (place h hk).2
  unfold Decoded
  rw [(shape_eq h F).1, show (judged R out).counted.sorted[me (R.drawn R.S[k]!) - 1]! = _ from lots_all h (Laying.pick_mem lt),
    show (R.drawn R.S[k]!).dealing.low[0]! = _ from ((values h.toFair).zero _).symm]
  exact cut_flatMap (L := R.S) (f := (seedsAt R out · 0)) (fun i _ => (seeds_on h i).1 0) lt
theorem examined (h : Ones R) (F : Tilted R out) {k : ℕ} (hk : k < 7) : let e := (judged R out).examine R.O R.g k
    e.dealer = k + 1 ∧ e.passes = true ∧ e.misfits = if k = 6 then [3] else [] := by
  obtain ⟨e, lt⟩ := place h.toSeven hk
  have m := Laying.pick_mem lt
  have f2 : R.g.s.f = 2 := by rw [h.n]; rfl
  obtain ⟨a, b, -, d⟩ := fronts_at h.toSeven F m
  obtain ⟨-, t⟩ := examine_true h.ok (judged_ok h.toSeven F) lt (lots_of (drew h.toFair h.invites m)) (shape_eq h.toSeven F).1
    (shape_eq h.toSeven F).2.1 rfl ((congrArg (List.drop _) a).trans d) b (decoded h.toSeven F hk)
  generalize hL : List.filter _ (judged R out).senders = liars at t
  have el : liars = if k = 6 then [3] else [] := by
    refine hL.symm.trans ((List.filter_congr (q := fun l => k = 6 ∧ l = 3) fun l hl =>
      decide_eq_decide.2 ((gave_true h F hk hl).not.trans not_not)).trans ?_)
    split <;> simp [judged, *]
  have few : liars.length ≤ 1 := by rw [el]; split <;> simp
  obtain ⟨b1, b2⟩ := t (by omega)
  have p := b1 (by show _ ≤ 5; omega)
  exact ⟨e, p, (b2 p).trans el⟩
theorem not_holds (h : Ones R) (F : Tilted R out) : ¬ Holds R.O R.g (judged R out) 6 [1, 2, 3] (after R out) := fun c => by
  have m7 := (h.mem (l := 7) (by omega) (by omega)).1
  have L := lots_of (drew h.toFair h.invites m7)
  have ok := sort_ok (O := R.O) h.fits h.ok (mark R out) 7
  obtain ⟨sh, sid, -⟩ := shape_eq h.toSeven F
  have i7 : (judged R out).counted.dealers[6]! = 7 := (place h.toSeven (k := 6) (by omega)).1
  have sp : (judged R out).counted.sorted[7 - 1]! = sort R.O R.g R.sh (mark R out) 7 := lots_all h.toSeven m7
  have dec := decoded h.toSeven F (k := 6) (by omega)
  rw [(place h.toSeven (k := 6) (by omega)).1, Decoded, sh, show me (R.drawn (6 + 1)) = 7 from rfl, sp] at dec
  obtain ⟨Q, q1, q2, q3⟩ := sums_poly h.ok L ok (mark R out) Nat.two_pos
  obtain ⟨P, p1, p2, p3⟩ := c 0 Nat.two_pos
  have slots (u : ℕ) : atSlot R.O R.g (judged R out) 6 u =
      (spared R out 7).flatMap fun a => (lotOf R.O R.g (R.drawn 7) a).atSlot R.g.s u := by
    rw [atSlot, i7, sp, spared, ← flat_places (sort R.O R.g R.sh (mark R out) 7).spare]
    refine List.flatMap_congr fun m hm => congrArg (Lot.atSlot · R.g.s u) ?_
    have hm := List.mem_range.1 hm
    rw [opened, i7, sp, sh, sid, ← cut_cut (m := R.sh.opened) _ (by have := ok.2.1; unfold Shape.opened; omega), dec,
      (opens_at ok (row_at L.ok.1 (Nat.succ_pos _)) hm).1]
    rfl
  have held {l : ℕ} : heldBy R.g (judged R out) 6 (after R out) l = gather R.g (highs R 7 l) (spared R out 7) := by
    rw [heldBy, i7, sp, show (after R out l).earlier.held.high[7 - 1]! = _ from on_mem h.rising (highs R · l) [] m7]; rfl
  simp only [slots, held, i7, sh] at p2 p3
  have sl : R.g.s.slots = 3 ∧ R.g.s.degree = 4 := by rw [h.n]; decide
  have nd := slots_nodup h.ok (S := [1, 2]) (by decide) (by decide)
  have same : P = Q := eq_of_natDegree_lt_card_of_eval_eq' P Q (slotPoints R.g.s ++ points [1, 2]).toFinset (fun a ha => by
      rcases List.mem_append.1 (List.mem_toFinset.1 ha) with ha | ha
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
        exact (p2 u (List.mem_range.1 hu)).trans (q3 u (List.mem_range.1 hu))
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
        refine (p3 l (by fin_cases hl <;> decide)).trans (Eq.trans ?_ (q2 l))
        rw [highs, if_neg fun d => by fin_cases hl <;> simp at d]
        rfl)
    (by rw [List.toFinset_card_of_nodup nd, List.length_append, slotPoints_length]; simp only [points, List.length_map, List.length_cons,
      List.length_nil]; omega)
  exact sum_moves h (((p3 3 (by decide)).symm.trans (same ▸ (q2 3).symm)))

theorem needed (h : Ones R) : ShowingNeeded := by
  obtain ⟨out, F⟩ := tilts h.toSeven
  have ok := judged_ok h.toSeven F
  have o := opens_all h.toSeven F
  have n7 : (judged R out).counted.dealers.length = 7 := by show R.S.length = 7; rw [h.all]; rfl
  have a0 := examined h F (k := 0) (by omega); have a1 := examined h F (k := 1) (by omega)
  have a2 := examined h F (k := 2) (by omega); have a3 := examined h F (k := 3) (by omega)
  have a4 := examined h F (k := 4) (by omega); have a5 := examined h F (k := 5) (by omega)
  have a6 := examined h F (k := 6) (by omega)
  have he : (results R.O R.g (judged R out)).map (·.dealer) = (judged R out).counted.dealers := by
    rw [results, n7, show (judged R out).counted.dealers = R.S from rfl, h.all]
    simp [List.range_succ, a0, a1, a2, a3, a4, a5, a6]
  have sub : [7].Sublist (judged R out).counted.dealers := by show [7].Sublist R.S; rw [h.all]; decide
  obtain ⟨w, e, -⟩ := (settled h.ok h.std.lengths ok he 3 [7] []).stands _ _ _ _ _ _ _ (facing_state h.toSeven F (l := 3) (by decide)) o
    (sends h.toSeven (by decide)) rfl sub
  obtain ⟨w', e', -, r⟩ := (settled h.ok h.std.lengths ok he 3 [7] w).stands _ _ _ _ _ _ _ (facing_state h.toSeven F (l := 3) (by decide)) o
    (sends h.toSeven (by decide)) rfl sub
  obtain ⟨r1, r2⟩ := r (Except.ok.inj (e.symm.trans e'))
  refine ⟨R.O, R.g, h.n, h.std.lengths, _, _, _, judged R out, 6, after R out, w, ok, o,
    fun l hl => ⟨_, _, _, facing_state h.toSeven F hl, rfl, sends h.toSeven hl⟩, by omega, (place h.toSeven (k := 6) (by omega)).1, a6.2.1,
    not_holds h F, by rw [results, n7]; simp [disputes, List.range_succ, a0, a1, a2, a3, a4, a5, a6], e, ?_⟩
  simp only [hearing, List.foldl_cons, List.foldl_nil]
  refine ⟨?_, (r2 7).2 (.inr ⟨(judged R out).examine R.O R.g 6, ?_, ⟨⟨by simp [a6], by simp [a6]⟩, (examine_passes.1 a6.2.1).2⟩, a6.1⟩), fun c => ?_⟩
  · rw [r1, results, n7]
    simp [List.range_succ, a6]
  · exact List.mem_map.2 ⟨6, List.mem_range.2 (by omega), rfl⟩
  · rcases (r2 3).1 c with c | ⟨x, -, ⟨⟨a, -⟩, -⟩, b⟩
    · rw [(shape_eq h.toSeven F).2.2] at c; cases c
    · rw [b] at a; simp at a

theorem ones : ∃ R, Ones R := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Rho, (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (.ofFn ρ)).isSome := ⟨_, expands⟩
  let O : Oracles := { Honest.oracles cshake256 with values := fun _ _ _ _ => 1 }
  let g : Group := ⟨⟨7⟩, ⟨[], distinct 7, []⟩, (ρ, 0)⟩
  let R : Run := ⟨O, g, [1, 2, 3, 4, 5, 6, 7], ⟨[1], 0, 1, 1, 48, 15, 0⟩, fun _ => [], fun _ _ => [], zeros 32, Honest.signs g.m, 0, 3⟩
  have L := oracles_lengths (G := cshake256)
  have signed : R.Signed R.joinBody := fun i hi =>
    ⟨mark_length .., by fin_cases hi <;> decide, by
      rw [show R.g.m.keys.length = _ from (distinct_facts (n := 7) (by omega)).1]; fin_cases hi <;> decide, verify_iff.2 rfl⟩
  refine .intro R ⟨⟨⟨⟨⟨⟨⟨L.1, L.2, L.3, L.4, L.5, L.6, L.7, L.8⟩, kem_ok (G := cshake256), once_ok (G := cshake256),
    not_empty (G := cshake256), hρ⟩, (by decide : 4 ≤ 7 ∧ 7 ≤ 128), ?_,
    (by decide : Setting.t ⟨7⟩ ≤ 7), shapes_fit.1, Nat.zero_le _, (by decide : Setting.f ⟨7⟩ < 3 ∧ 3 ≤ 7), List.length_replicate⟩,
    fun _ _ => rfl, signed⟩, fun _ _ => rfl, fun i _ j hj => ?_⟩, rfl, rfl, fun _ _ _ => rfl⟩, rfl, ?_⟩
  · show Setting.Rising ⟨7⟩ [1, 2, 3, 4, 5, 6, 7]
    unfold Setting.Rising Refine.Nilas.Rising; decide
  · rw [Run.secret, if_pos hj]
    exact filled_twice (by norm_num) _
  · rw [show R.g.s.width * R.sh.spares = 32256 from (by decide : Setting.width ⟨7⟩ * Shape.spares ⟨[1], 0, 1, 1, 48, 15, 0⟩ = 32256)]
    decide
theorem showingNeeded : ShowingNeeded := ones.elim fun _ => needed

end Refine.Freshet.Prepare.Caught
