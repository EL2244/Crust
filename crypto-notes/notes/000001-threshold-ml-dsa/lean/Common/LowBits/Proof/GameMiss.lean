import Common.LowBits.Proof.GameWorld
import Common.LowBits.Proof.GameServe
import Common.LowBits.Proof.Chance
import Common.Regularity.Proof.CellsBall
/-! # The chance that the solver misses `t₀` -/
noncomputable section
namespace Common.LowBits
open Classical Function Regularity
open scoped ENNReal

theorem scaleUp_high_add_low (t : Vec 6 Fq) : scaleUp (high t) + modq (low t) = t := by
  funext i
  have lt : (t i).val < 8380417 := ZMod.val_lt (t i)
  have e : (((high t i).val : ℤ) * 2 ^ 13 + low t i) = (t i).val := by
    simp only [high_form, low_form, Fin.val_ofNat, modpm]
    split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → Fq) e
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  rw [← this]
  simp only [Pi.add_apply, scaleUp, modq]
  norm_num
theorem high_scaleUp (t1 : Vec 6 (Fin 1024)) : high (scaleUp t1) = t1 := by
  funext i
  have lt := (t1 i).2
  have e : (scaleUp t1 i).val = (t1 i).val * 8192 := by
    rw [scaleUp, show ((t1 i).val * 2 ^ 13 : Fq) = (((t1 i).val * 8192 : ℕ) : Fq) by push_cast; norm_num,
      ZMod.val_natCast, Nat.mod_eq_of_lt (by unfold q; omega)]
  refine Fin.ext ?_
  simp only [high_form, e, Fin.val_ofNat, modpm]
  split_ifs <;> omega

/-- The vector that the reduction hands to the forger. -/
def guess (S : Solver) {N : ℕ} (t : Vec 6 Fq) (rows : Fin N → Option Row) : Vec 6 Fq :=
  scaleUp (high t) + modq (S.solve (List.ofFn rows).reduceOption)
theorem sum_sq_sampleInBall (o : Out) : ∑ k, sampleInBall o k ^ 2 ≤ 49 := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_abs_sampleInBall o)
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sampleInBall_le o k)
/-- If the solver misses, a second point fits. -/
theorem second_point (fits : AlwaysFits) {H : Bytes → Out} {pre : Bytes} {L : ℕ} {a : Rho × Mat} {k : Pair} (hk : ShortKey k)
    (S : Solver) {N : ℕ} {rows : Fin N → Option Row} (hr : rows ∈ (each N fun _ => probeLaw H pre L a k).support)
    (ne : guess S (image a.2 k) rows ≠ image a.2 k) :
    ∃ x, Fits (List.ofFn rows).reduceOption x ∧ x ≠ fun i => (low (image a.2 k) i : ℝ) := by
  by_contra none
  refine ne ?_
  rw [guess, S.finds _ (low (image a.2 k)) (fun r hmem => ?_) fun y =>
    ⟨fun hy => not_not.1 fun e => none ⟨y, hy, e⟩, fun e => e ▸ fits H pre L a k N hk rows hr⟩]
  · exact scaleUp_high_add_low _
  obtain ⟨n, hn⟩ : ∃ n, rows n = some r := by simpa [List.reduceOption, List.mem_ofFn] using hmem
  have := mem_support_each.1 hr n
  rw [hn, probeLaw, PMF.mem_support_bind_iff] at this
  obtain ⟨m, -, hm⟩ := this
  obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
  obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simp only [rowOf, Row.of]
  exact sum_sq_sampleInBall _
theorem cone_nonneg (N : ℕ) : 0 ≤ cone N := by unfold cone; positivity

theorem miss_fixed (fits : AlwaysFits) (pinned : Pinned) (H : Bytes → Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) {k : Pair}
    (hk : ShortKey k) (S : Solver) (N : ℕ) :
    mean (each N fun _ => probeLaw H pre L a k) (fun rows => oneIf (guess S (image a.2 k) rows ≠ image a.2 k)) ≤
      2 * mean (probeLaw H pre L a k) (fun r => oneIf (∀ x ∈ r, x.c = 0)) +
        (.ofReal (min 1 (L * 2 ^ 27 * fine a.2)) + .ofReal (cone N)) := by
  have one : mean (each N fun _ => probeLaw H pre L a k)
    (fun rows => oneIf (guess S (image a.2 k) rows ≠ image a.2 k)) ≤ 1 := mean_le fun _ _ => oneIf_le_one _
  by_cases h1 : L * 2 ^ 27 * fine a.2 ≤ 1; swap
  · rw [min_eq_left (not_le.1 h1).le, ENNReal.ofReal_one]
    exact one.trans (le_self_add.trans le_add_self)
  by_cases h2 : failAt H pre L a k ≤ 1 / 2; swap
  · refine one.trans (le_trans ?_ le_self_add)
    rw [← outer_eq, ← ofReal_chance, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
    have := not_le.1 h2
    unfold failAt at this
    linarith
  refine le_trans ?_ (le_add_self.trans le_add_self)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (pinned H pre L a k N hk h1 h2))
  rw [ofReal_chance, outer_eq]
  exact mean_mono_on fun rows hr => oneIf_mono (second_point fits hk S hr)

theorem narrow_probeAt (pre : Bytes) (L : ℕ) (a : Rho × Mat) (k : Pair) :
    Narrow (probeAt (call (R := fun _ => Out)) pre L a k) := by
  have fin {α β : Type} [Fintype α] [Nonempty α] (f : α → β) : (f <$> unif α).support.Finite :=
    (PMF.support_map f _).symm ▸ (Set.toFinite _).image f
  refine (narrow_sample (fin _)).bind fun m => Narrow.bind (Narrow.bind ?_ fun mu => Narrow.firstSome ?_ L) fun answer => ?_
  · exact (narrow_call _).bind fun _ => (narrow_call _).bind fun _ => narrow_pure _
  · exact (narrow_sample (fin _)).bind fun y =>
      ((narrow_call _).bind fun _ => (narrow_call _).bind fun _ => narrow_pure _).bind fun _ => narrow_pure _
  · refine Narrow.bind ?_ fun _ => narrow_pure _
    cases answer
    exacts [narrow_pure _, (narrow_call _).bind fun _ => narrow_pure _]

theorem miss_le {W : World} {μ : PMF (Rho × Mat)} (T : Settles W μ) (fits : AlwaysFits) (pinned : Pinned) (pre : Bytes)
    (L : ℕ) (a : Rho × Mat) {k : Pair} (hk : ShortKey k) (S : Solver) (N : ℕ) (s : W.env.σ) :
    val W.env.answer (each N fun _ => probeAt W.hash pre L a k) s
        (fun v => oneIf (guess S (image a.2 k) (fun i => (v i).1) ≠ image a.2 k)) ≤
      2 * val W.env.answer (probeAt W.hash pre L a k) s (fun v => oneIf (∀ x ∈ v.1, x.c = 0)) +
        (.ofReal (min 1 (L * 2 ^ 27 * fine a.2)) + .ofReal (cone N)) := by
  obtain ⟨D₁, w₁⟩ := (narrow_probeAt pre L a k).within
  obtain ⟨D₂, w₂⟩ := (Narrow.each fun _ : Fin N => narrow_probeAt pre L a k).within
  obtain ⟨τ, hτ⟩ := T.eager (D₁ ++ D₂) s
  rw [← probeAt_via, ← via_each, hτ _ _ _ (w₁.mono fun _ => List.mem_append_left _),
    hτ _ _ _ (w₂.mono fun _ => List.mem_append_right _), ← mean_mul, ← mean_const τ (.ofReal _ + _), ← mean_add]
  refine mean_mono fun H => ?_
  have := miss_fixed fits pinned H pre L a hk S N
  rwa [← fixed_probeAt, each_map, mean_map, mean_map, ← fixed_each] at this
end Common.LowBits
