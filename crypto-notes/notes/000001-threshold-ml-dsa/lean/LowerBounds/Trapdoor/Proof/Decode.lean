import LowerBounds.Trapdoor.Proof.Games
/-! # Beside the honest attacker, the extractor returns the signature that the inner prover got

Any other valid signature is a strong forgery. The forger asks for that signature last, so its run is the honest run
with one more line in the log. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {u : ℕ}

theorem allSome_none {Sg : Type} {σ : Fin u → Option Sg} {i : Fin u} (h : ¬ (σ i).isSome) : allSome σ = none :=
  dif_neg fun a => h (a i)
theorem of_allSome_none {Sg : Type} {σ : Fin u → Option Sg} {j : Fin u} {s : Option Sg}
    (ok : ∀ i, i ≠ j → (σ i).isSome) (h : allSome (update σ j s) = none) : s = none := by
  cases s with
  | none => rfl
  | some g =>
    have : ∀ i, (update σ j (some g) i).isSome := fun i => by
      by_cases e : i = j
      · subst e; simp
      · rw [update_of_ne e]; exact ok i e
    rw [allSome, dif_pos this] at h; cases h

namespace Merge
variable (S : Merge Γ u)
/-- The inner prover's step of a trial. -/
def step (pp : S.PP) (pks : Fin u → Γ.PK) (σ : Fin u → Option Γ.Sig) : PMF (Option ((Fin u → Γ.Sig) × S.Y)) :=
  match allSome σ with
  | some s => (S.inner pp pks s).map fun y => some (s, y)
  | none => PMF.pure none
/-- The outer prover's step. -/
def give (pp : S.PP) (pks : Fin u → Γ.PK) : Option ((Fin u → Γ.Sig) × S.Y) → Prog S.X S.A (Option S.Out)
  | some (_, y) => some <$> S.outer pp pks y
  | none => pure none
/-- The chance that a decoder is right on the outcome of a trial. -/
def right (j : Fin u) (d : S.Y → PMF Γ.Sig) : Option ((Fin u → Γ.Sig) × S.Y) → ℝ≥0∞
  | some (σ, y) => d y (σ j)
  | none => 0
theorem missTest_false (j : Fin u) (d : S.Decoder) (w : S.View) :
    S.missTest j d w false = ex (S.trial w) (S.right j (d w)) := by
  rw [missTest_eq, bind_apply_ex]
  congr 1; funext t
  rcases t with _ | ⟨σ, y⟩
  · simp [right, PMF.pure_apply]
  · simp only [right]
    rw [PMF.map_apply, tsum_eq_single (σ j) fun g hg => by simp [hg]]; simp
theorem ex_trial (w : S.View) (F : Option ((Fin u → Γ.Sig) × S.Y) → ℝ≥0∞) :
    ex (S.trial w) F = ex (each u (S.signs w)) fun σ => ex (S.step w.2 (pub w.1) σ) F := by
  rw [trial_eq, ex_bind]; rfl
end Merge

namespace Extractor
variable {S : Merge Γ u} {j : Fin u} (E : Extractor S j)
theorem decode_eq (st : E.St) (w : S.View) (σ : Fin u → Γ.Sig) (y : S.Y) : E.decode st w y =
    (runs (w.1 j).2 (E.rest (S.give w.2 (pub w.1) (some (σ, y))) st) []).map Prod.fst := by
  have : E.rest (S.give w.2 (pub w.1) (some (σ, y))) st =
      ((S.outer w.2 (pub w.1) y).serve E.answer st).bind fun o => E.finish o.2 (some o.1) := by
    show (((S.outer w.2 (pub w.1) y).bind fun a => .ret (some a)).serve E.answer st).bind _ = _
    rw [Law.serve_bind, Law.bind_assoc]; rfl
  rw [this]; rfl
/-- The forger's win after the inner prover's step, from the log `l`. -/
def after (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) (st : E.St) (l : Log Γ) (t : Option ((Fin u → Γ.Sig) × S.Y)) : ℝ≥0∞ :=
  ex (runs (k j).2 (E.rest (S.give pp (pub k) t) st) l) fun r => winF (k j).1 ((S.msg j, r.1), r.2)
/-- The extractor's win after that step. -/
def afterE (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) (st : E.St) (l : Log Γ) (t : Option ((Fin u → Γ.Sig) × S.Y)) : ℝ≥0∞ :=
  ex (runs (k j).2 (E.rest (S.give pp (pub k) t) st) l) (winE (S := S) (j := j) k)

theorem after_none (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) (st : E.St) (l l' : Log Γ)
    (h : ∀ s, (S.msg j, some s) ∈ l' → (S.msg j, some s) ∈ l) (t) : E.afterE k pp st l t ≤ E.after k pp st l' t := by
  rw [afterE, after, runs_append _ _ l, runs_append _ _ l', ex_map, ex_map]
  refine ex_mono _ fun r => winE_le_winF k r.1 fun m => ?_
  rcases List.mem_append.1 m with m | m
  exacts [List.mem_append_left _ m, List.mem_append_right _ (h _ m)]
theorem after_some (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) (st : E.St) (l : Log Γ) (σ : Fin u → Γ.Sig) (y : S.Y) :
    E.afterE k pp st l (some (σ, y)) ≤ E.decode st (k, pp) y (σ j) +
      E.after k pp st ((S.msg j, some (σ j)) :: l) (some (σ, y)) := by
  rw [afterE, after, runs_append _ _ l, runs_append _ _ (_ :: l), ex_map, ex_map, decode_eq _ st (k, pp) σ y,
    apply_eq_ex, ex_map, ← ex_add]
  refine ex_mono _ fun r => ?_
  by_cases e : r.1 = σ j
  · rw [if_pos e]; exact (winE_le_one _ _).trans le_self_add
  · rw [if_neg e, zero_add]
    refine winE_le_winF k r.1 fun m => ?_
    rcases List.mem_append.1 m with m | m
    · exact List.mem_append_left _ m
    · rcases List.mem_cons.1 m with m | m
      · exact absurd (Option.some.inj (Prod.mk.inj m).2) e
      · exact List.mem_append_right _ m

/-- The forger's program from the point where the signatures stand. -/
def tail (pp : S.PP) (pks : Fin u → Γ.PK) (st : E.St) (σ : Fin u → Option Γ.Sig) : Asks Γ (Bytes × Γ.Sig) :=
  .draw (S.step pp pks σ) fun t => (E.rest (S.give pp pks t) st).bind fun s => .ret (S.msg j, s)
theorem ex_tail (k : Fin u → Γ.PK × Γ.SK) (pp : S.PP) (st : E.St) (l : Log Γ) (σ : Fin u → Option Γ.Sig) :
    ex (runs (k j).2 (E.tail pp (pub k) st σ) l) (winF (k j).1) = ex (S.step pp (pub k) σ) (E.after k pp st l) := by
  rw [tail, runs_draw, ex_bind]
  congr 1; funext t
  rw [runs_bind, ex_bind]; simp only [runs_ret, ex_pure]; rfl
/-- The forger's signatures for the other signers. -/
def rest₀ (k : Fin u → Γ.PK × Γ.SK) : Fin u → PMF (Option Γ.Sig) :=
  fun i => if i = j then pure none else distr (Γ.sign (k i).2 (S.msg i))
theorem runs_forger (sk : Γ.SK) (pk : Γ.PK) : runs sk (E.forger pk) [] = (keys Γ u).bind fun k =>
    (runs sk (E.start (update (pub k) j pk) (others k j)) []).bind fun r =>
    (each u (rest₀ (S := S) (j := j) k)).bind fun σ₀ => if ∀ i, i ≠ j → (σ₀ i).isSome then
      (distr (Γ.sign sk (S.msg j))).bind fun s =>
        runs sk (E.tail r.1.1 (update (pub k) j pk) r.1.2 (update σ₀ j s)) ((S.msg j, s) :: r.2)
      else runs sk (E.tail r.1.1 (update (pub k) j pk) r.1.2 σ₀) r.2 := by
  let last : S.PP → (Fin u → Γ.PK) → E.St → Option ((Fin u → Γ.Sig) × S.Y) → Asks Γ (Bytes × Γ.Sig) :=
    fun pp pks st t => ((S.give pp pks t).serve E.answer st).bind fun o =>
      (E.finish o.2 o.1).bind fun s => .ret (S.msg j, s)
  let mid : S.PP → (Fin u → Γ.PK) → E.St → (Fin u → Option Γ.Sig) → Asks Γ (Bytes × Γ.Sig) :=
    fun pp pks st σ => match allSome σ with
      | some s => .draw ((S.inner pp pks s).map fun y => some (s, y)) (last pp pks st)
      | none => last pp pks st none
  have T : ∀ pp pks st σ l, runs sk (mid pp pks st σ) l = runs sk (E.tail pp pks st σ) l := by
    intro pp pks st σ l
    simp only [mid, last, tail, Merge.step, rest, Law.bind_assoc]
    rcases allSome σ with _ | s
    · rw [runs_draw, PMF.pure_bind]
    · rfl
  have : E.forger pk = .draw (keys Γ u) fun k => (E.start (update (pub k) j pk) (others k j)).bind fun a =>
      .draw (each u (rest₀ (S := S) (j := j) k)) fun σ₀ => if ∀ i, i ≠ j → (σ₀ i).isSome then
        .ask (Sum.inr (S.msg j)) fun s => mid a.1 (update (pub k) j pk) a.2 (update σ₀ j s)
      else mid a.1 (update (pub k) j pk) a.2 σ₀ := rfl
  rw [this, runs_draw]
  congr 1; funext k
  rw [runs_bind]
  congr 1; funext r
  rw [runs_draw]
  congr 1; funext σ₀
  split_ifs
  · rw [runs_ask]; simp only [T]
  · exact T ..

/-- **The coupling.** After an honest trial, the extractor wins only if the decoder with its state is right, or the
forger wins. The weight `a` is the chance that the attacker goes on after the trial. -/
theorem weighted_le (a : S.View → Option ((Fin u → Γ.Sig) × S.Y) → ℝ≥0∞) (ha : ∀ w t, a w t ≤ 1) :
    (ex (keys Γ u) fun k => ex (E.first k) fun r => ex (S.trial (k, r.1.1)) fun t =>
      a (k, r.1.1) t * E.afterE k r.1.1 r.1.2 r.2 t) ≤
    (ex E.planted fun p => ex (S.trial p.1) fun t => a p.1 t * S.right j (E.decode p.2 p.1) t) + sufE E.forger := by
  rw [ex_planted, ex_keys (j := j), ex_keys (j := j) (fun k => ex (E.first k) _), sufE, ← ex_add]
  refine ex_mono _ fun c => ?_
  rw [runs_forger, ex_bind, ← ex_add]
  refine ex_mono _ fun k₀ => ?_
  rw [ex_bind, ← first_update, ← ex_add]
  refine ex_mono _ fun r => ?_
  have hc : c = update k₀ j c j := by simp
  have hs : ∀ i, i ≠ j → rest₀ (S := S) (j := j) k₀ i = S.signs (update k₀ j c, r.1.1) i := fun i h => by
    simp only [rest₀, if_neg h, Merge.signs, update_of_ne h]
  rw [← pub_update]
  generalize update k₀ j c = k at hc hs ⊢
  subst hc
  rw [S.ex_trial, S.ex_trial, ex_bind, ex_each_again u _ _ j hs, ex_each_again u (S.signs (k, r.1.1)) _ j hs, ← ex_add]
  refine ex_mono _ fun σ₀ => ?_
  split_ifs with ok
  · rw [ex_bind]
    refine le_trans ?_ (ex_add (S.signs (k, r.1.1) j) _ _).le
    refine ex_mono _ fun s => ?_
    rw [ex_tail]
    refine le_trans ?_ (ex_add (S.step r.1.1 (pub k) (update σ₀ j s)) _ _).le
    unfold Merge.step
    rcases h : allSome (update σ₀ j s) with _ | σ
    · simp only [ex_pure]
      rw [of_allSome_none ok h]
      exact (mul_le_of_le_one_left' (ha ..)).trans
        ((E.after_none k _ _ _ _ (fun g m => by simpa using m) none).trans le_add_self)
    · simp only [ex_map]
      have e : s = some (σ j) := by simpa using Merge.allSome_get h j
      rw [e]
      refine ex_mono _ fun y => (mul_le_mul' le_rfl (E.after_some k _ _ _ σ y)).trans ?_
      rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left' (ha ..))
  · push Not at ok
    obtain ⟨i, hi, hn⟩ := ok
    have n₀ : allSome σ₀ = none := allSome_none (i := i) (by simpa using hn)
    have n₁ : ∀ s, allSome (update σ₀ j s) = none := fun s => allSome_none (i := i) (by
      rw [update_of_ne hi]; simpa using hn)
    rw [ex_tail]
    simp only [Merge.step, n₀, n₁, ex_pure, ex_const]
    exact (mul_le_of_le_one_left' (ha ..)).trans ((E.after_none k _ _ _ _ (fun _ m => m) none).trans le_add_self)

/-- Beside the honest attacker. -/
theorem honest_le : E.extractE S.honest ≤
    (E.planted.bind fun p => S.missTest j (E.decode p.2) p.1) false + sufE E.forger := by
  have h := E.weighted_le (fun _ _ => 1) fun _ _ => le_rfl
  simp only [one_mul] at h
  rw [bind_apply_ex]
  simp only [Merge.missTest_false]
  refine le_of_eq_of_le ?_ h
  rw [extractE]
  congr 1; funext k; congr 1; funext r
  have : E.rest (S.honest (k, r.1.1)) r.1.2 = .draw (S.trial (k, r.1.1)) fun t =>
      E.rest (S.give r.1.1 (pub k) t) r.1.2 := by
    show (Prog.serve _ (.draw _ _) _).bind _ = _
    refine congrArg (Prog.draw _) (funext fun t => ?_)
    rcases t with _ | ⟨σ, y⟩ <;> rfl
  rw [this, runs_draw, ex_bind]; rfl
end Extractor

end LowerBounds.Trapdoor
