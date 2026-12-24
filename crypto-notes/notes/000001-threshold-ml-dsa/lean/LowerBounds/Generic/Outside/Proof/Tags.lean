import LowerBounds.Generic.Outside.Proof.Tools
import LowerBounds.Generic.Dispersed.Proof.ManyKeys
import Graupel.Outside.Proof.TagsGuess
/-! # Tags under dealt keys: one hop for each hidden pair, and then a guess -/
noncomputable section
namespace LowerBounds.Generic.Outside
open Classical Finset Function Common LowerBounds.Exact
open Graupel (Party Key)
open Graupel.Outside (Vouchers Member G TagInput tagged valued valued_congr Hid guessed fixed_guessed guessed_le filled
  mean_fixed_aside lazy_le_of_fixed)
open Dispersed (keyed toOne mixed manyKeys mixedMean mixedHost pr_mixed Match ro_elim put put_self put_ne)
open scoped ENNReal

section General
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
theorem law_via_pure (f : (z : Z) → V z) (q : Prog Z V α) :
    Exact.law (q.via fun z => pure (f z)) = fixed f q := by
  induction q with
  | ret a => exact law_ret _
  | draw l k ih => exact (law_draw _ _).trans (congrArg _ (funext ih))
  | ask x k ih => exact ih _
theorem fixed_via (f : (z : Z) → V z) (f' : (z : Z') → V' z) (g : (z : Z') → Prog Z V (V' z))
    (h : ∀ z, fixed f (g z) = .pure (f' z)) (q : Prog Z' V' α) : fixed f (q.via g) = fixed f' q := by
  induction q with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (fixed_bind' _ _ _).trans (by rw [h, PMF.pure_bind]; exact ih _)
theorem mean_lazy (ν : (z : Z) → PMF (V z)) (q : Prog Z V α) (φ : α → ℝ≥0∞) :
    mean (lazy ν q fun _ => none) φ = mean (lawWith (ro ν) q fun _ => none) fun r => φ r.1 := by
  rw [lazy_eq_lawWith, mean_map]; rfl
theorem lazy_rename {Y : Type} (ν : PMF Y) (j : Z' → Z) (hj : Injective j) (q : Prog Z' (fun _ => Y) α) (φ : α → ℝ≥0∞) :
    mean (lazy (fun _ => ν) (q.via fun z => call (R := fun _ => Y) (j z)) fun _ => none) φ =
      mean (lazy (fun _ => ν) q fun _ => none) φ := by
  rw [mean_lazy, mean_lazy, lawWith_via]
  refine Match.run (Rel := fun T T' => ∀ z, T (j z) = T' z) (fun x T T' h => ?_) q (fun _ => rfl) _ _ fun _ _ _ _ => rfl
  rw [lawWith_call]
  refine Match.ro ν (o := T' x) (s₁ := T) (s₂ := T') (g₁ := fun v => put T (j x) v) h (fun v y => ?_) ?_ (ro_elim _ _ _)
  · by_cases e : y = x
    · subst e; simp
    · rw [put_ne _ e, put_ne _ (hj.ne e), h]
  · rw [← h]; exact ro_elim (fun _ => ν) _ _
end General

variable {T : Type} (tag : Key → TagInput T → Key) (pair : Member → Party → Prop) (bad : Finset Member) (C : Finset Party)
theorem number_inj {e e' i i'} (h : number e i = number e' i') : e = e' ∧ i = i' := Prod.mk.inj (finProdFinEquiv.injective h)
theorem mem_hidden {e i} : number e i ∈ hidden pair bad C ↔ pair e i ∧ e ∉ bad ∧ i ∉ C := by
  simp only [hidden, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨_, _, h, m⟩ => by obtain ⟨rfl, rfl⟩ := number_inj h; exact m, fun m => ⟨_, _, rfl, m⟩⟩
/-- The same calls, in the terms of the other kind of tag. -/
def across : (c : (tags tag pair).Use) → Prog (tagged tag pair).Use Vouchers.Use.Ans c.Ans
  | .label z => call (R := Vouchers.Use.Ans (W := tagged tag pair)) (.label z)
  | .vouch e s => call (R := Vouchers.Use.Ans (W := tagged tag pair)) (.vouch e s)
  | .test e i s w => call (R := Vouchers.Use.Ans (W := tagged tag pair)) (.test e i s w)
/-- What the adversary sees of the keys. -/
def seen (ks : Pairs → Key) : (tags tag pair).Shown :=
  let known (e i) := if number e i ∈ hidden pair bad C then 0 else ks (number e i)
  (tags tag pair).shown (· ∈ bad) (· ∈ C) ((), known, fun i e => known e i)
/-- The chance of a false tag, if the tags are `val`. -/
def falls (X : (tags tag pair).Forger) (ks : Pairs → Key) (val : Member → Party → T → Key) : ℝ≥0∞ :=
  mean (lawWith ((tagged tag pair).hostOf (valued tag pair val)) ((X (seen tag pair bad C ks)).via (across tag pair))
    (([], []), fun _ => none)) fun y => ind (y.2.1.False bad C)

variable (X : (tags tag pair).Forger)
theorem fixed_withTags (ks : Pairs → Key) (f : Pairs × TagInput T → Key) :
    mean (fixed f (withTags tag pair bad C X ks)) ind = falls tag pair bad C X ks fun e i s => f (number e i, e, i, s) := by
  rw [withTags, mean_fixed_aside, via_bind, via_serve, falls, ← Vouchers.mean_run _ _ _ _ (·.False bad C) ind, Common.serve_via]
  refine congrArg (fun h => mean (lawWith (ro G.dist) (Prog.serve h _ _ >>= _) _) _) (funext fun c => funext fun b => ?_)
  cases c with
  | label z => rfl
  | vouch e s =>
    have : (each 128 fun i => if pair e i then some <$> call (R := Two (fun _ : Pairs × TagInput T => Key) G.Ans)
        (.inl (number e i, e, i, s)) else pure none).via (filled f) =
        pure fun i => if pair e i then some (f (number e i, e, i, s)) else none := by
      rw [via_each, ← each_pure]
      refine congrArg _ (funext fun i => ?_)
      split <;> rfl
    simp only [Vouchers.noting, via_map]
    rw [this]; rfl
  | test e i s w =>
    simp only [Vouchers.noting, via_map, across, Common.serve_call, valued]
    by_cases h : pair e i
    · simp only [h, if_true, true_and]; rfl
    · simp only [h, if_false, false_and]; rfl
theorem forged_tags : (tags tag pair).forged bad C X =
    (mean (unif (Pairs → Key)) fun ks => falls tag pair bad C X ks fun e i s => tag (ks (number e i)) (e, i, s)).toReal := by
  rw [Vouchers.forged_eq]
  refine congrArg _ ((mean_lawWith_sample_seq _ _ (unif (Pairs → Key)) _ _).trans (congrArg _ (funext fun ks => ?_)))
  have e : (tags tag pair).shown (· ∈ bad) (· ∈ C) ((), fun e i => ks (number e i), fun i e => ks (number e i)) =
      seen tag pair bad C ks := by
    unfold seen Vouchers.shown
    refine congrArg (Prod.mk ()) (congrArg₂ Prod.mk (funext fun e => ?_) (funext fun i => ?_))
    · dsimp only
      by_cases h : e ∈ bad
      · rw [if_pos h, if_pos h]
        refine congrArg some (funext fun i => ?_)
        rw [if_neg fun m => ((mem_hidden pair bad C).1 m).2.1 h]
      · rw [if_neg h, if_neg h]
    · dsimp only
      by_cases h : i ∈ C
      · rw [if_pos h, if_pos h]
        refine congrArg some (funext fun e => ?_)
        rw [if_neg fun m => ((mem_hidden pair bad C).1 m).2.2 h]
      · rw [if_neg h, if_neg h]
  rw [falls, ← Vouchers.mean_run _ _ _ _ (·.False bad C) ind, Common.serve_via, ← e]
  refine congrArg (fun h => mean (lawWith (ro G.dist) (Prog.serve h _ _ >>= _) _) _) (funext fun c => funext fun b => ?_)
  cases c <;> rfl
theorem across_tests {t : ℕ} {q : Prog (tags tag pair).Use Vouchers.Use.Ans Unit} (h : q.Calls Vouchers.Use.isTest t) :
    (q.via (across tag pair)).Calls Vouchers.Use.isTest t :=
  (Prog.Calls.via (k := 1) (fun c => by cases c <;> exact Prog.Calls.call _) h).mono (by simp)
theorem mixed_le {t : ℕ} (ht : ∀ x, (X x).Calls Vouchers.Use.isTest t) (ks : Pairs → Key) :
    mixedMean tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) (256 * 128) ks ≤ t * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let g (x : Pairs × TagInput T) : Prog (Pairs × TagInput T) (fun _ => Key) Key :=
    if x.1 ∈ hidden pair bad C then call x else pure (tag (ks x.1) x.2)
  let j (z : TagInput T) : Pairs × TagInput T := (number z.1 z.2.1, z)
  let base (e i s) := tag (ks (number e i)) (e, i, s)
  let c := guessed tag pair bad C base ((X (seen tag pair bad C ks)).via (across tag pair)) fun _ => none
  have e : mixedMean tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) (256 * 128) ks =
      mean (lazy (fun _ => unif Key) ((withTags tag pair bad C X ks).via g) fun _ => none) ind := by
    rw [mean_lazy, lawWith_via, mixedMean]
    refine congrArg (fun h => mean (lawWith h _ fun _ => none) _) (funext fun x => funext fun u => ?_)
    simp only [mixedHost, g, mem_compl, not_not, x.1.isLt, and_true]
    split
    · exact (lawWith_call _ _ _).symm
    · rfl
  rw [e]
  refine (lazy_le_of_fixed _ _ (c.via fun z => call (R := fun _ => Key) (j z)) _ (fun b => ind (b = true)) fun f => ?_).trans ?_
  · rw [fixed_via f (fun x => if x.1 ∈ hidden pair bad C then f x else tag (ks x.1) x.2) g (fun x => by
      simp only [g]; split <;> rfl), fixed_withTags, fixed_via f (fun z => f (j z)) _ fun _ => rfl, falls,
      valued_congr tag pair (val' := fun e i s => if Hid bad C e i then f (j (e, i, s)) else base e i s)
        fun e i s h => by simp only [mem_hidden, h, true_and]; rfl]
    exact fixed_guessed tag pair bad C base (fun z => f (j z)) _ _
  · rw [lazy_rename _ j fun a b h => congrArg Prod.snd h]
    exact guessed_le tag pair bad C base _ _ (across_tests tag pair (ht _)).law

theorem tags_bound {t : ℕ} (ht : ∀ x, (X x).Calls Vouchers.Use.isTest t) :
    (tags tag pair).forged bad C X ≤ tagTerms tag pair bad C X + t / 2 ^ 256 := by
  have h := manyKeys tag (hidden pair bad C)ᶜ (withTags tag pair bad C X) fun ks ks' h => by
    have : (fun e i => if number e i ∈ hidden pair bad C then 0 else ks (number e i)) =
        fun e i => if number e i ∈ hidden pair bad C then 0 else ks' (number e i) := by
      funext e i; split
      · rfl
      · exact h _ (mem_compl.2 ‹_›)
    simp only [withTags]
    rw [this, show (fun i e => if number e i ∈ hidden pair bad C then 0 else ks (number e i)) =
      fun i e => if number e i ∈ hidden pair bad C then 0 else ks' (number e i) from funext fun i => funext fun e =>
        congrFun (congrFun this e) i]
  rw [pr_closed, law_bind, law_sample, mean_bind, compl_compl, pr_mixed] at h
  simp only [law_via_pure, fixed_withTags] at h
  rw [forged_tags, h, add_comm, tagTerms]
  refine add_le_add le_rfl ?_
  have e : ((t : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹).toReal = t / 2 ^ 256 := by simp [div_eq_mul_inv]
  rw [← e]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (mean_le _ fun ks _ => mixed_le tag pair bad C X ht ks)

end LowerBounds.Generic.Outside
