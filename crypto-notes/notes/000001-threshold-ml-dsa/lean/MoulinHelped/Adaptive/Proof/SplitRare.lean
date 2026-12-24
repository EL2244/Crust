import MoulinHelped.Adaptive.Proof.SplitRareView
/-! # Few members of a family miss at the next move -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority MoulinMajority.Check
namespace MoulinHelped.Adaptive.Rift
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
open scoped ENNReal
attribute [local irreducible] instFintypeF4 instFintypeF8
variable {G : Setup} {g : Oracles} {i : Kin G} {k : ℕ} {C : Crowd G} {j : Party G} {d : Transcript G}

theorem mean_place' (a : Fin G.maxRuns) (c : Fin 8) (ψ : Elt → ℝ≥0∞) : avg (unif (Noise G)) (fun n => ψ (n a c)) = avg (unif Elt) ψ :=
  (mean_set a c _).trans (by simp only [update_self, Up.mean_const])
theorem few_two {K : Type} [_root_.Field K] [Fintype K] (α α' : K) {β : K} (hβ : β ≠ 0) : Few 2 fun a => α + a * β = 0 ∨ α' + a * β = 0 :=
  let ⟨Z, h1, h2⟩ := few_line α hβ; let ⟨Z', h3, h4⟩ := few_line α' hβ
  ⟨Z ∪ Z', (card_union_le ..).trans (by omega), fun a h => mem_union.2 (h.imp (h2 a) (h4 a))⟩
omit [Bad] in
theorem weigh_zero (r : Elt) (y : ℕ → Elt) : (r.1 = 0 → (combineBy r y).1 = 0) ∧ (r.2 = 0 → (combineBy r y).2 = 0) :=
  ⟨fun h => by simp [combineBy, h], fun h => by simp [combineBy, h]⟩
/-- A gap that differs from its twin is 0 for two values of the blinding value at most. -/
theorem either_few (r : Elt) {v : Vals} (hv : cut (2944, 1280) v = v) (e : Vals) (y : ℕ → Elt) : avg (unif (Elt × Elt)) (fun κ =>
    Tags.ind (Either (xOf κ.1 κ.2 v e r) (xOf κ.1 κ.2 v e r - tagKey e * combineBy r y))) ≤ 1 / 2 ^ 346 := by
  simp only [xOf_affine _ _ r v hv]
  obtain ⟨z1, z2⟩ := weigh_zero r y
  generalize combineBy r y = Y at z1 z2 ⊢
  generalize wide (skip (5912, 2608) e) - combineBy r (tagAt e) + tagKey e * (combineBy r (shareBlock v) + combineBy r (shareBlock e)) = c
  generalize combineBy r (shareBlock e) = B
  generalize tagKey e = κ
  refine le_trans (chance_or _ _ (fun _ => id) ?_ ?_) (Tags.parts 1 1 347 346 (by decide +kernel))
  · by_cases h : κ.1 * r.1 = 0
    · refine chance_none fun a x => x.1 ?_
      rcases mul_eq_zero.1 h with h | h
      · simp [h]
      · simp [z1 h]
    · exact chance_snd fun tk => chance_fst fun b => chance4 1 347 ((few_two (c + tk * B).1 (c + tk * B - κ * Y).1 h).mono fun a ha =>
        ha.2.imp id fun x => by rw [← x]; simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_mul]; ring) (by norm_num)
  · by_cases h : κ.2 * r.2 = 0
    · refine chance_none fun a x => x.1 ?_
      rcases mul_eq_zero.1 h with h | h
      · simp [h]
      · simp [z2 h]
    · exact chance_snd fun tk => chance_snd fun b => chance8 1 347 ((few_two (c + tk * B).2 (c + tk * B - κ * Y).2 h).mono fun a ha =>
        ha.2.imp id fun x => by rw [← x]; simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_mul]; ring) (by norm_num [q])
/-- A uniform multiple of a gap that is not 0 meets a given value rarely. -/
theorem times_rare (x c : Elt) : avg (unif Elt) (fun y => Tags.ind (x.1 ≠ 0 ∧ (y * x + c).1 = 0 ∨ x.2 ≠ 0 ∧ (y * x + c).2 = 0)) ≤ 1 / 2 ^ 346 := by
  refine le_trans (chance_or _ _ (fun _ => id) ?_ ?_) (Tags.parts 1 1 347 346 (by decide +kernel))
  · by_cases h : x.1 = 0
    · exact chance_none fun a y => y.1 h
    · exact chance_fst fun b => chance4 1 347 ((few_line c.1 h).mono fun a ha => (add_comm ..).trans ha.2) (by norm_num)
  · by_cases h : x.2 = 0
    · exact chance_none fun a y => y.1 h
    · exact chance_snd fun b => chance8 1 347 ((few_line c.2 h).mono fun a ha => (add_comm ..).trans ha.2) (by norm_num [q])
omit [Bad] in
theorem small {a : ℕ} (h : a ≤ 200) : (a : ℝ≥0∞) / 2 ^ 346 ≤ 200 / 2 ^ 346 := ENNReal.div_le_div_right (by exact_mod_cast h) _

variable (hG : G.Ok) (fine : Fine g i) (nb : ¬ i.Rooty) (A : Aimed g i k C j d)
/-- The test on d misses in member n. -/
abbrev MissAt (i : Kin G) (k : ℕ) (C : Crowd G) (d : Transcript G) (n : Noise G) : Prop :=
  Each (i.at n).2.1 k C.t (i.pts C n) C.keyNo (C.record d) (C.sums d)
include hG fine
theorem rare_two (A : Aimed g i 2 C j d) : avg (unif (Noise G)) (fun n => Tags.ind (MissAt i 2 C d n)) ≤ 200 / 2 ^ 346 := by
  have good := fine.good
  have L := A.live hG fine
  have sh : Shut i.s C i.Γ := ⟨A.tests, L.free, fun ⟨τ, hτ, y⟩ => A.first τ hτ y⟩
  have B : Based i C d := based_early good A.mem A.tests (shut_undrawn hG good (good.at A.mem) sh (by decide))
  have ok := good.ok A.mem
  have h2 := hidden_rare (x := G.point) (s := C.t.testers \ G.corrupt) (by
      rw [(testers_land ok A.tests).1]; exact (point_injOn hG _).mono fun _ h => (mem_sdiff.1 h).1) (fun j _ => (point_le hG j).2)
    (honest_testers hG ok A.tests) (dealt C) C.r
  have h1 := root_rare (C.record d C.totT) (first i.s C d) (element (C.totT .tagTest) 2 + element (C.sums d) 0) C.r
  simp only [ite_ind] at h1 h2
  rw [← mean_place' ⟨C.no, good.no_lt A.mem⟩ 5] at h1 h2
  refine (chance_or _ _ (fun n x => ?_) h1 h2).trans ?_
  · obtain ⟨v, T, x⟩ := each_truly hG good L B fine.logged x
    rw [misses_two hG good L B T, spin, if_pos sh, nth_row (good.no_lt A.mem)] at x
    exact x.imp And.right And.right
  · rw [← ENNReal.add_div, show (2 : ℝ≥0∞) ^ 341 = 2 ^ 341 from rfl]
    refine le_trans (le_of_eq ?_) (small (a := 192) (by decide))
    rw [show (2 : ℝ≥0∞) ^ 346 = 32 * 2 ^ 341 by norm_num, show ((192 : ℕ) : ℝ≥0∞) = 32 * (1 + 5) by norm_num,
      ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
include nb
theorem rare_four (A : Aimed g i 4 C j d) : avg (unif (Noise G)) (fun n => Tags.ind (MissAt i 4 C d n)) ≤ 200 / 2 ^ 346 := by
  have good := fine.good
  obtain ⟨L, B, op⟩ := live_reached hG good A.mem A.tests A.reached (A.step ▸ lag_lt (by decide) (by decide))
  have h := either_few C.r (good.cut_first (C := C) (d := d)) (errs i.s C d) (shareBlock (keyOf (first i.s C d)))
  rw [← mean_keys (⟨C.keyNo, key_lt good A.mem A.tests⟩ : Fin G.maxRuns)] at h
  refine le_trans (Up.mean_mono _ fun n _ => ?_) (h.trans (by exact_mod_cast small (a := 1) (by decide)))
  unfold Tags.ind
  split_ifs with x y
  · exact le_rfl
  rotate_left
  · exact zero_le
  · exact le_rfl
  obtain ⟨v, T, x⟩ := each_truly hG good L B fine.logged x
  rw [misses_four hG good L B T (A.fit hG fine nb (by decide)) op, Met, nth_row (key_lt good A.mem A.tests)] at x
  exact absurd (x.resolve_right fun c => absurd c.1 (by decide)).2.2 y
theorem rare_five (A : Aimed g i 5 C j d) : avg (unif (Noise G)) (fun n => Tags.ind (MissAt i 5 C d n)) ≤ 200 / 2 ^ 346 := by
  have good := fine.good
  obtain ⟨L, B, op⟩ := live_reached hG good A.mem A.tests A.reached (A.step ▸ lag_lt (by decide) (by decide))
  have fit := A.fit hG fine nb (by decide)
  have lt := good.no_lt A.mem
  have h1 := x_rare C.r _ (good.cut_first (C := C) (d := d)) (errs i.s C d) fun h => A.unrooted hG fine nb (by decide) (.inl ⟨fit, h⟩)
  simp only [ite_ind] at h1
  rw [← mean_keys (⟨C.keyNo, key_lt good A.mem A.tests⟩ : Fin G.maxRuns)] at h1
  let c := element (C.sums d) 1 + element (C.totT .tagTest) 5
  have h2 : avg (unif (Noise G)) (fun n => Tags.ind ((gapAt i C d n).1 ≠ 0 ∧ (nth n C.no 2 * gapAt i C d n + c).1 = 0 ∨
      (gapAt i C d n).2 ≠ 0 ∧ (nth n C.no 2 * gapAt i C d n + c).2 = 0)) ≤ 1 / 2 ^ 346 := by
    rw [mean_set ⟨C.no, lt⟩ 2]
    refine Up.mean_le _ fun n _ => le_trans (le_of_eq (congrArg _ (funext fun y => ?_))) (times_rare (gapAt i C d n) c)
    have near : Near C.no n (update n ⟨C.no, lt⟩ (update (n ⟨C.no, lt⟩) 2 y)) := near_one lt (by decide) y
    simp only [gapAt, near.high _ (c := 6) (by decide), near.high _ (c := 7) (by decide), nth_set, update_self]
  refine (chance_or _ _ (fun n x => ?_) h1 h2).trans ?_
  · obtain ⟨v, T, x⟩ := each_truly hG good L B fine.logged x
    rw [misses_five hG good L B T fit op (A.undrawn fine (by decide))] at x
    have e : xOf (n ⟨C.keyNo, key_lt good A.mem A.tests⟩ 6) (n ⟨C.keyNo, key_lt good A.mem A.tests⟩ 7) (first i.s C d) (errs i.s C d) C.r =
        gapAt i C d n := by rw [gapAt, nth_row (key_lt good A.mem A.tests)]
    dsimp only at x ⊢
    rw [e]
    rcases x with ⟨p, x⟩ | ⟨p, x⟩
    · by_cases z : (gapAt i C d n).1 = 0
      exacts [.inl (.inl ⟨p, z⟩), .inr (.inl ⟨z, x.resolve_left z⟩)]
    · by_cases z : (gapAt i C d n).2 = 0
      exacts [.inl (.inr ⟨p, z⟩), .inr (.inr ⟨z, x.resolve_left z⟩)]
  · rw [← ENNReal.add_div]
    exact_mod_cast small (a := 2) (by decide)
omit hG fine nb
theorem rare : ∀ k ∈ [2, 4, 5], Rare k := by
  intro k hk G g i I m hG fine un
  have nb : ¬ i.Rooty := fun x => un (.inl x)
  by_cases some : ∃ n, Strikes g (i.at n).2.1 k I m
  swap
  · exact Up.mean_le _ fun n _ => by rw [if_neg fun x => some ⟨n, x⟩]; exact zero_le
  obtain ⟨n₀, h₀⟩ := some
  obtain ⟨b, C, hb, hC⟩ := strikes_run fine h₀
  have A := (strikes_view hG fine hb hC h₀).1
  refine le_trans (Up.mean_mono _ (g' := fun n => Tags.ind (MissAt i k C (b.took m.2.1).transcript n)) fun n _ => ?_) ?_
  · split_ifs with x
    exacts [(if_pos (strikes_view hG fine hb hC x).2).ge, zero_le]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    exacts [rare_two hG fine A, rare_four hG fine nb A, rare_five hG fine nb A]
end MoulinHelped.Adaptive.Rift
