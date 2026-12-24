import Ml87.Glaze.Centred.Game.Proof.Honest.Path
import Ml87.Glaze.Groups.Statement.Honest
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Choices` for keys on small groups.
/-! # The honest run of the joined form: a table, a pick, a coin and a response under which an attempt passes -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest Real
open Finset hiding image
variable {α : Type} {L : Line}

/-- Steering under a constant hash, at the opened sum zero. -/
theorem steered_const {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {o : Out} (hg : ∀ x, fixed g (hash x) = .pure o)
    (f : Fit (sampleInBall o)) (R : Rules) (k : Public) (mu : Bytes) : fixed g (steered R hash k mu 0) =
      PMF.pure (some ⟨R.offset k 0, R.high k 0 0, seedOf o, sampleInBall o, R.cost k 0 0 (sampleInBall o)⟩) := by
  have pick : R.pick k 0 (fun _ => sampleInBall o) = some 0 := by
    simp only [Rules.pick, Pi.zero_apply, ZMod.val_zero, Nat.zero_mod, f, if_true, decide_true, List.filter_true]
    rw [List.finRange_succ, List.head?_cons]
  rw [steered, fixed_seq, fixed_each_pure g (a := fun _ => o) fun _ => hg _, PMF.pure_bind, fixed_seq, challenges,
    fixed_each_pure g (a := fun _ => sampleInBall o) fun _ => ?_, PMF.pure_bind, pick]
  · rfl
  · exact (fixed_seq g _ _).trans (by rw [hg, PMF.pure_bind]; rfl)
/-- If all attempts have one outcome, it is called. -/
theorem called_const {K : ℕ} (h : 0 < K) (c : ℤ) (a : α) : called (fun _ : Fin K => some (c, a)) = some a := by
  unfold called
  cases e : ((List.finRange K).filterMap fun _ => some (c, a)).argmin (·.1) with
  | none => exact absurd (List.filterMap_eq_nil_iff.1 (List.argmin_eq_none.1 e) ⟨0, h⟩ (List.mem_finRange _)) nofun
  | some x =>
    obtain ⟨_, -, m⟩ := List.mem_filterMap.1 (List.argmin_mem e)
    cases m; rfl

/-! ## A coin that meets the window -/
/-- A bound on the size of one score, in units. -/
def reach (L : Line) : ℤ := 12500000 * L.bt + 185 * 2 ^ 21 * L.m₁
theorem exists_tooth (L : Line) : ∃ e ∈ L.tooth.support, e ≤ 4 * 10 ^ 9 := by
  unfold Line.tooth
  split_ifs <;> exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨0, (PMF.mem_support_bind_iff ..).2
    ⟨0, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩, rfl⟩, by decide +kernel⟩
theorem coin_mem {K e : ℕ} (he : e ∈ L.tooth.support) (h : K < L.chain) : ((K : ℤ) * (3 * 2 ^ 37) + e, true) ∈ L.coin.support := by
  obtain ⟨b, eq⟩ := exists_leading h.le
  refine (PMF.mem_support_bind_iff ..).2 ⟨b, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_bind_iff ..).2 ⟨e, he, (PMF.mem_support_pure_iff ..).2 ?_⟩⟩
  simp only [eq, h, if_true, decide_true]
theorem lines_coin : ∀ L ∈ lines, 595000000 * L.level + L.T' * reach L + 3 * 2 ^ 37 ≤ L.chain * (3 * 2 ^ 37) ∧
    L.T' * reach L + 4 * 10 ^ 9 < 589000000 * L.level + 2 * 10 ^ 12 ∧ 1 ≤ L.level ∧ L.level ≤ 6000 ∧ 0 < L.K ∧ 0 < L.chain := by decide +kernel
theorem exists_coin (h : L ∈ lines) {s : ℤ} (hs : |s| ≤ L.T' * reach L) : ∃ E ∈ L.coin.support, L.InWindow (E.1 + s : ℤ) := by
  obtain ⟨r1, r2, r3, r4, -, r5⟩ := lines_coin L h
  obtain ⟨e, he, e1⟩ := exists_tooth L
  obtain ⟨a1, a2⟩ := units_mem (x := L.level / 1000) (by positivity)
  obtain ⟨w1, w2⟩ := units_mem (x := 3.5) (by norm_num)
  have l : (1 : ℝ) ≤ L.level := by exact_mod_cast r3
  have a1 : 589000000 * (L.level : ℤ) ≤ L.start := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.start]; linarith)
  have a2 : L.start ≤ 595000000 * (L.level : ℤ) := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.start]; linarith)
  have w1 : 2 * 10 ^ 12 ≤ Row.window := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.window]; linarith)
  have w2 : Row.window ≤ 3 * 10 ^ 12 := (Int.cast_le (R := ℝ)).1 (by push_cast [Row.window]; linarith)
  have P : ((prime : ℕ) : ℤ) = 16476570255361 := by norm_num [prime]
  rw [abs_le] at hs
  obtain ⟨K, k⟩ : ∃ K : ℕ, K < L.chain ∧ L.start ≤ K * (3 * 2 ^ 37) + e + s ∧ K * (3 * 2 ^ 37) + e + s < L.start + Row.window :=
    ⟨((L.start - s - e + (3 * 2 ^ 37 - 1)) / (3 * 2 ^ 37)).toNat, by omega⟩
  exact ⟨_, coin_mem he k.1, window_of (by omega) (by omega) k.2.1 k.2.2⟩

/-! ## A response that passes Combine -/
/-- Some sum of responses gives a signature with no hint. -/
theorem exists_hints (k : Public) (e : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) (p : Pick) : ∃ v, (combine k 0 p (modp v)).isSome := by
  obtain ⟨y, y1, y2, hy⟩ := exists_short e ((fun i => 523776 * ((p.high i).val : Fq)) + scale p.c (scaleUp (high k.2)))
  have z : (fun i => ((modp p.offset + modp (y.1 - p.offset) - scale p.c (modp (0 : Pair).1)) i).valMinAbs) = y.1 := funext fun i => by
    have := size_le_iff.1 y1 i
    rw [show modp (0 : Pair).1 = 0 from funext fun _ => Int.cast_zero, scale_zero, ZMod.valMinAbs_spec]
    exact ⟨by simp [modp], by omega, by omega⟩
  have mid : ∀ w : ZMod 16, decompose (523776 * (w.val : Fq)) = ((w.val : ℤ), 0) := by decide +kernel
  have r (i) : useHint false ((k.1.2.app (modq y.1) - scale p.c (scaleUp (high k.2))) i) = p.high i := by
    have a := congrFun hy i
    have b := high_stable (523776 * ((p.high i).val : Fq)) (-y.2 i) (by have := size_le_iff.1 y2 i; rw [mid]; omega)
    simp only [image, modq, Pi.add_apply] at a
    refine (congrArg _ ?_).trans (b.trans (by rw [useHint_form, mid]; simp))
    simp only [Pi.sub_apply, Int.cast_neg]
    exact (sub_eq_iff_eq_add.2 (by linear_combination a))
  refine ⟨y.1 - p.offset, ?_⟩
  simp only [combine, z, highBits_form, r, ne_eq, not_true_eq_false, decide_false, implies_true, true_and]
  rw [if_pos ⟨(size_centred_modq _).trans_lt (by omega), by simp [Common.weight]⟩]
  rfl

end Glaze.Game.Joined.Run
