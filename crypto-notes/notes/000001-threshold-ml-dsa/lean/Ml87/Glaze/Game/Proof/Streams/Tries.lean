import Ml87.Glaze.Game.Statement.Streams
import Ml87.Glaze.Game.Proof.Keys
import Ml87.Glaze.JointTest.Proof.NonceRound
-- A copy of `Glaze.Game.Proof.Streams.Tries` at the constants of ML-DSA-87.
/-! # The reader of a tape of tries is fair -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Subgaussian JointTest Classical Function
open Finset hiding image
open scoped ENNReal
variable {α β τ : Type} {n : ℕ}

theorem firstOf_succ (f : Fin (n + 1) → PMF (Option α)) (last : PMF α) :
    firstOf f last = (f 0).bind fun o => o.elim (firstOf (fun j => f j.succ) last) pure := by
  rw [firstOf, List.finRange_succ, List.foldr_cons, List.foldr_map]; rfl
/-- If one try before `last` gives `last` again, so do `n` independent tries. -/
theorem firstOf_fair (μ : PMF τ) (f : τ → PMF (Option α)) (last : PMF α) (h : (μ.bind f).bind (·.elim last pure) = last) :
    (each n fun _ => μ).bind (fun t => firstOf (fun j => f (t j)) last) = last := by
  induction n with
  | zero => exact PMF.bind_const ..
  | succ n ih =>
    refine .trans (ext_mean fun g => ?_) h
    simp only [each, firstOf_succ, mean_bind, mean_bind', mean_pure', Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun o => ?_)))
    cases o
    · exact (mean_bind ..).symm.trans (congrArg (mean · g) ih)
    · simp only [Option.elim_some, mean_const]
/-- A try that is kept, or else a draw given the test, is a draw given the test. -/
theorem kept_or_given (p : PMF β) (test : β → Prop) [DecidablePred test] (g : β → α) :
    (p.map fun x => if test x then some (g x) else none).bind (·.elim ((given p test).map g) pure) = (given p test).map g := by
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_map, mean_map]
  set c := mean (given p test) fun x => φ (g x) with hc
  calc _ = mean p fun x => (if test x then φ (g x) else 0) + ind (¬ test x) * c := congrArg _ (funext fun x => by
        by_cases t : test x <;> simp [t, hc])
    _ = (mean p (fun x => ind (test x)) + mean p fun x => ind (¬ test x)) * c := by
        rw [mean_add, mean_mul_const, add_mul, mean_ind p test, hc, mul_mean_given]; congr!
    _ = c := by rw [mean_ind_add_not, one_mul]
/-- A coin with the chance `k/N` is a comparison with a uniform word. -/
theorem flip_eq (N : ℕ) [NeZero N] (k : ℤ) :
    JointTest.flip (k / N) = (Common.unif (Fin N)).map fun w => decide ((w.val : ℝ) < N * (k / N)) := by
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have yes : JointTest.flip (k / N) true = (Common.unif (Fin N)).map (fun w => decide ((w.val : ℝ) < N * (k / N))) true := by
    rw [Proof.flip_true, ← mean_ind_eq, mean_map, mean_unif, mul_div_cancel₀ _ pos.ne', Fintype.card_fin]
    have e (w : Fin N) : ind (decide ((w.val : ℝ) < k) = true) = if w.val < k.toNat then 1 else 0 := by
      rw [ind]; congr! 1
      rw [decide_eq_true_iff, Int.lt_toNat]; exact_mod_cast Iff.rfl
    simp only [e]
    rw [sum_boole, Fin.card_filter_val_lt, ← div_self pos.ne', min_div_div_right pos.le, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast]
    congr 1
    rcases le_total k 0 with c | c
    · rw [Int.toNat_of_nonpos c, Nat.min_zero, Nat.cast_zero]
      exact ENNReal.ofReal_of_nonpos (min_le_of_left_le (by exact_mod_cast c))
    · lift k to ℕ using c
      rw [Int.toNat_natCast, Int.cast_natCast, ← Nat.cast_min, ENNReal.ofReal_natCast, min_comm]
  have rest (p : PMF Bool) : p false = 1 - p true := by
    have := p.tsum_coe
    rw [tsum_bool] at this
    exact ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) this
  exact PMF.ext fun | true => yes | false => by rw [rest, rest, yes]
/-- One try of a coefficient. -/
def once (c : ℝ) (keep : ℤ → ℝ) (t : Word 128 × Word 64) : Option ℤ := do
  let v ← table t.1
  if t.2.val < 2 ^ 64 * keep v then some (⌊c + 1 / 2⌋ + v) else none
attribute [local irreducible] table JointTest.flip in
theorem rounded_fair (c : ℝ) {keep : ℤ → ℝ} (h : ∀ v, ∃ k : ℤ, keep v = k / 2 ^ 64) :
    (each n fun _ => Common.unif _).bind (fun t => firstOf (fun j => pure (once c keep (t j))) (JointTest.rounded c keep)) =
      JointTest.rounded c keep := by
  refine firstOf_fair _ (fun t => pure (once c keep t)) _ (.trans (congrArg (PMF.bind · _) (ext_mean fun φ => ?_)) (kept_or_given ..))
  have coin (k : ℤ) := flip_eq (2 ^ 64) k
  simp only [Nat.cast_pow, Nat.cast_ofNat] at coin
  simp only [mean_bind, mean_bind', mean_map, mean_map', mean_pure', mean_unif_prod, once]
  refine congrArg _ (funext fun a => ?_)
  rcases table a with _ | v
  · have := coin 0
    rw [Int.cast_zero, zero_div] at this
    simp [this, not_lt.2 (Nat.cast_nonneg (α := ℝ) _)]
  · obtain ⟨k, e⟩ := h v
    simp only [Option.elim_some, e, coin, mean_map, decide_eq_true_eq, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
theorem unif_eq_pi {ι : Type} [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] : Common.unif (ι → β) = pi fun _ : ι => Common.unif β := by
  ext y
  simp only [pi_apply, unif_apply, prod_const, card_univ]
  rw [← ENNReal.inv_pow, ← Nat.cast_pow, ← Fintype.card_fun]; congr!
theorem each_at (p : Fin n → PMF α) (i : Fin n) : (each n p).map (· i) = p i := ext_mean fun g => by
  rw [mean_map, mean_each_update _ i]
  simp only [update_self, mean_const]
/-- A try reads its `n₀` as the part `π` of a value drawn from `μ`. -/
theorem nonce_fair {d m : ℕ} {W : Type} (I : Images d W) {μ : PMF β} {π : β → Fin d → ℤ} {base : PMF (Fin d → ℤ)} (e : μ.map π = base)
    (c : (Fin d → ℤ) → Fin d → ℝ)
    {keep : (Fin d → ℤ) → Fin d → ℤ → ℝ} (h : ∀ y i v, ∃ k : ℤ, keep y i v = k / 2 ^ 64) {_ : Fintype (Fin d → Fin m → Word 128 × Word 64)}
    {_ : DecidablePred fun z => I.image z ∈ I.good} :
    (each n fun _ => do pure (← μ, ← Common.unif (Fin d → Fin m → Word 128 × Word 64))).bind (fun t => firstOf (fun j =>
      (fun z => if I.image z ∈ I.good then some z else none) <$> indep fun i => firstOf (fun l =>
        pure (once (c (π (t j).1) i) (keep (π (t j).1) i) ((t j).2 i l))) (JointTest.rounded (c (π (t j).1) i) (keep (π (t j).1) i)))
      (programNonce I base c keep)) = programNonce I base c keep := by
  have k := kept_or_given (do let y ← base; indep fun i => JointTest.rounded (c y i) (keep y i)) (fun z => I.image z ∈ I.good) id
  rw [PMF.map_id] at k
  subst e
  refine firstOf_fair _ (fun y : β × (Fin d → Fin m → Word 128 × Word 64) =>
    (fun z => if I.image z ∈ I.good then some z else none) <$> indep fun i => firstOf (fun l =>
      pure (once (c (π y.1) i) (keep (π y.1) i) (y.2 i l))) (JointTest.rounded (c (π y.1) i) (keep (π y.1) i))) _
    (.trans (congrArg (PMF.bind · _) (ext_mean fun φ => ?_)) k)
  simp only [mean_bind, mean_bind', mean_map, mean_map', mean_pure', id]
  refine congrArg _ (funext fun y => (mean_bind ..).symm.trans (congrArg (mean · _) ?_))
  simp only [indep_eq_pi]
  rw [unif_eq_pi, ← pi_bind (fun _ => Common.unif (Fin m → Word 128 × Word 64)) fun i t => firstOf (fun l =>
    pure (once (c (π y) i) (keep (π y) i) (t l))) (JointTest.rounded (c (π y) i) (keep (π y) i)), unif_pi]
  exact congrArg _ (funext fun i => rounded_fair _ (h _ i))
/-- Independent draws, where place `k` of the second reads place `k` of the first alone. -/
theorem each_bind {p : Fin n → PMF α} {f : (Fin n → α) → Fin n → PMF β} (h : ∀ y k, f y k = f (fun _ => y k) k) :
    (each n p).bind (fun y => each n (f y)) = each n fun k => (p k).bind fun a => f (fun _ => a) k := by
  simp only [← pi_eq_each, pi_bind, ← h]
theorem pair_bind {γ : Type} {u : PMF α} {μ : PMF τ} {f : α × τ → PMF β} {g : α → PMF β} {o : α × τ → β → Option γ} {o' : α → β → γ}
    (h : ∀ a, μ.bind (fun t => f (a, t)) = g a) (e : ∀ t y, o t y = some (o' t.1 y)) :
    PMF.bind (u >>= fun a => μ >>= fun t => pure (a, t)) (fun t => f t >>= fun y => pure (o t y)) =
      some <$> (u >>= fun a => g a >>= fun y => pure (o' a y)) :=
  ext_mean fun φ => by simp only [mean_bind, mean_bind', mean_map', mean_pure', e, ← h]
theorem triesFair : TriesFair := by
  intro Γ P h t ht A x q
  refine ext_mean fun φ => ?_
  simp only [tries, mean_bind, mean_bind', mean_map', mean_pure']
  refine congrArg _ (funext fun sd => (mean_bind ..).symm.trans (congrArg (mean · _) ((each_bind fun _ _ => rfl).trans (congrArg _ (funext fun n => ?_)))))
  rcases q n with _ | ⟨p, w⟩
  · exact PMF.bind_const ..
  refine pair_bind (fun u => ?_) fun _ _ => rfl
  exact nonce_fair (images A) ((each_at (fun s : Fin (Γ.ρ.N + 1) => P.base s) (Fin.ofNat _ t)).trans
    (congrArg P.base (Nat.mod_eq_of_lt (Nat.lt_succ_of_le ht)))) (P.centre t x p.1.κ (P.draw t p.2 w.word (p.1.shell w) u))
    (h t x p.1.κ (P.draw t p.2 w.word (p.1.shell w) u))

end Glaze.Game.Streams
