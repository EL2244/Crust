import RangeKeys.Statement.Lists
import RangeKeys.Proof.FullTop
import RangeKeys.Proof.Outer
/-! # A forgery counted by session needs no forged vouch -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {E : Fin G.f ↪ Party G} {w n m : ℕ}

/-- The term for two signatures at one point. -/
abbrev twiceLift (𝒜 : RangeKeys.Adversary G) (m : ℕ) : ℝ := if m ≤ 1 then 0 else World.rom.msis65 (toMsis 𝒜)
theorem session_split (𝒜 : RangeKeys.Adversary G) (hm : ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) :
    RangeKeys.chance 𝒜 InSession ≤ twiceLift 𝒜 m + (realGame G).chance 𝒜 := by
  have key := averaged_sum Point.law (∅ : Finset Unit) (InSession <$> RangeKeys.game 𝒜) (fun _ => pure False)
    (if m ≤ 1 then pure False else msisGame 𝒜) ((realGame G).play 𝒜) fun g => by
    have e : mean (fixed g (if m ≤ 1 then pure False else msisGame 𝒜)) ind = overRun g 𝒜 fun a f _ _ =>
        ind (¬ m ≤ 1 ∧ Short a.2 (pick2 (f.sigs.map fun s => (s.z, w1At f.pk s (hashOf g s.ct))))) := by
      split
      · rename_i h; simp [overRun, h, fixed_pure, ind]
      · rename_i h; simp only [over_msis, h, not_false_eq_true, true_and]
    have e' : mean (fixed g (InSession <$> RangeKeys.game 𝒜)) ind = overRun g 𝒜 fun a f s card =>
        ind (Ok (hashOf g) a f card ∧ ∃ κ l t, (s.proc κ l).t = some t ∧ (PK.of a t).encode = f.pk.encode ∧
          #{x ∈ s.heldOn a f.pk f.msg | x.1 = κ} < f.sigs.length) := by
      simp only [RangeKeys.game, play_eq, mean_fixed_map, mean_fixed_bind, mean_fixed_sample, fixed_hash, mean_passes]; rfl
    rw [e', over_core, e, sum_empty, zero_add]
    simp only [overRun, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r hr => mean_mono _ fun card _ => ?_
    have h := (fixed_leaves g (body_leaves a 𝒜 hm) r hr).2
    refine (ind_mono fun x => ?_).trans (ind_or_le ..)
    by_cases d : (pointsAt (hashOf g) r.2.1).Nodup
    · exact .inr ⟨x.1, d, x.2⟩
    · obtain ⟨κ, l, t, -, e, -⟩ := x.2
      refine .inl ⟨fun h1 => d ?_, short_of_twice _ a _ x.1 (x.1.2.1 (PK.encode_inj e).1.symm) d⟩
      have : (pointsAt (hashOf g) r.2.1).length ≤ 1 := by rw [pointsAt, List.length_map]; omega
      match pointsAt (hashOf g) r.2.1, this with
      | [], _ => exact List.nodup_nil
      | [_], _ => exact List.nodup_singleton _
  rw [sum_empty, zero_add] at key
  refine (toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) key).trans (le_of_eq ?_)
  rw [Hop.plays.2]
  congr 1
  unfold twiceLift; split
  · simp [show (pure False : O G Prop) = .ret False from rfl, lazy]
  · exact (msis_eq 𝒜).symm
/-- The hops of the plan, and the bound for one signer. -/
structure Hops : Prop where
  (outer : Outer) (reshares : Reshares) (seals : Seals) (reads : RangeKeys.Reads) (guards : Guards) (guesses : Guesses)
  (counts : RangeKeys.Counts) (one : BoundRules)
variable (H : Hops) (hG : G.Fit E w) {W : Widths} {eS μ : ℝ} (fit : G.signer.Fit W eS μ)
include H hG fit
theorem first_bound {𝒜 : RangeKeys.Adversary G} {v : Rules} (hA : RangeKeys.Asks 𝒜 n m) (hv : v.Bounds RangeKeys.Move.isHash 𝒜) :
    RangeKeys.chance 𝒜 InSession ≤ inner E 𝒜 W eS μ w n m v :=
  (session_split 𝒜 hA.2).trans (add_le_add le_rfl (lift_mono G v _ (chance_nonneg _ _)
    (signer_le H.outer H.reshares H.seals H.reads H.guards H.guesses H.counts H.one G E w hG W eS μ fit 𝒜 n m v hA hv)
    (core_near H.reshares H.seals H.reads H.guards H.guesses H.counts G E w hG 𝒜 n m v hA hv)))
/-- The same for the gains of `k` classical calls. -/
theorem first_counted {𝒜 : RangeKeys.Adversary G} {k : ℕ} (hA : RangeKeys.Asks 𝒜 n m)
    (hv : ((Rules.counted k).under (max · 1) 0).Bounds RangeKeys.Move.isHash 𝒜) : let c : ℝ := 2 * k + G.extra w n m
    RangeKeys.chance 𝒜 InSession ≤ twiceLift 𝒜 m + lattice E 𝒜 W eS + c ^ 2 / 2 ^ 512 + (c + (G.U * G.N * G.Λ) ^ 2) / q ^ 17
      + G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by
  intro c
  have a := session_split 𝒜 hA.2
  have b := core_near H.reshares H.seals H.reads H.guards H.guesses H.counts G E w hG 𝒜 n m _ hA hv
  have s := signer_le H.outer H.reshares H.seals H.reads H.guards H.guesses H.counts H.one G E w hG W eS μ fit 𝒜 n m _ hA hv
  have s0 : 0 ≤ ∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  simp only [Rules.under, Gains.under, Rules.counted, Gains.counted, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl,
    Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_mul] at b s
  have pair (j : ℕ) : (0 : ℝ) ≤ j * (j - 1) := by rcases j with _ | j <;> simp; positivity
  have n1 := pair (2 * k + G.extra w n m); have n2 := pair (k + G.extra w n m)
  push_cast at n1 n2
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ G.extra w n m := Nat.cast_nonneg _
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at b
  have t1 : (2 * k + G.extra w n m) * (2 * k + G.extra w n m - 1) / 2 * (1 / 2 ^ 512) +
      (k + G.extra w n m) * (k + G.extra w n m - 1) / 2 / 2 ^ 512 ≤ c ^ 2 / (2 : ℝ) ^ 512 := by
    rw [mul_one_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [c]; nlinarith
  have t2 : (k + G.extra w n m) * (1 / (q : ℝ) ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * (q : ℝ) ^ 17) ≤
      (c + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 := by
    rw [mul_one_div, ← div_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    simp only [c]; nlinarith [sq_nonneg ((G.U : ℝ) * G.N * G.Λ)]
  have t3 : (G.U : ℝ) * ((2 * k + (4 * G.L + 8 * m + 4 + G.extra w n m)) * (G.L * μ)) =
      G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by simp only [c]; ring
  linarith
/-- The full game, for the gains of `k` classical calls. -/
theorem full_counted {X : Full.Dealing G} (hX : X.Fit) {𝒜 : Full.Adversary G X} {k : ℕ} (hA : Full.Asks 𝒜 n m)
    (hv : (Rules.counted k).Bounds Full.Move.isHash 𝒜) : let c : ℝ := 2 * k + G.extra w n m
    Full.chance 𝒜 InSession ≤ twiceLift (Full.toBase E 𝒜) m + lattice E (Full.toBase E 𝒜) W eS + c ^ 2 / 2 ^ 512
      + 2 * (c + (G.U * G.N * G.Λ) ^ 2) / q ^ 17 + G.U * G.L * (c + 4 * G.L + 8 * m + 4) * μ := by
  intro c
  have a := first_counted H hG fit (Full.toBase_asks E hA) (Full.toBase_bounds hA hv)
  have b := Full.near (Ev := InSession) hG hX hA hv.1
  have s0 : 0 ≤ RangeKeys.chance (Full.toBase E 𝒜) InSession := ENNReal.toReal_nonneg
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  simp only [Rules.counted, Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_zero] at b
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at b
  have t : (k : ℝ) * (1 / (q : ℝ) ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * (q : ℝ) ^ 17) ≤ (c + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 := by
    rw [mul_one_div, ← div_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    simp only [c]
    nlinarith [sq_nonneg ((G.U : ℝ) * G.N * G.Λ), Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (G.extra w n m)]
  simp only at a
  rw [mul_div_assoc]
  linarith
omit hG fit in
theorem oneList_of : OneList := fun G _ E w hG hX W eS μ fit 𝒜 n m v hA hv =>
  Full.le_lift hG hX hA hv ((first_bound H hG fit (Full.toBase_asks E hA) (Full.toBase_bounds hA hv)).trans (le_of_eq (by
    simp only [inner, Setting.lift, Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl])))
end RangeKeys.Lists
