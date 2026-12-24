import Ogive.Proof.Core.RejectLaw
/-! # The cut and the ideal test: what tossed and future attempts hold -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
open Rime.Constants (Good)
variable {ρ : Row} {M : Model ρ} {β : Type}

theorem sum_set_le {l : List β} {j : ℕ} {a : β} (h : l[j]? = some a) (f : β → ℝ≥0∞) (b : β) :
    ((l.set j b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing j with
  | nil => cases h
  | cons c l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; ring
    | succ j => simp only [List.set_cons_succ, List.map_cons, List.sum_cons, add_assoc, ih (j := j) h]
theorem prod_set {l : List β} {j : ℕ} {a : β} (h : l[j]? = some a) (f : β → ℝ≥0∞) (b : β) :
    ((l.set j b).map f).prod * f a = (l.map f).prod * f b := by
  induction l generalizing j with
  | nil => cases h
  | cons c l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.prod_cons]; ring
    | succ j => simp only [List.set_cons_succ, List.map_cons, List.prod_cons, mul_assoc, ih (j := j) h]

/-- The value f for a tossed attempt under a key, and d else. -/
def held (f : M.Rest → M.Kind → M.Known → ℝ≥0∞) (d : ℝ≥0∞) :
    Option (M.Rest × Vec 6 Fq) → M.Kind × M.Known × Sim.Stage M → ℝ≥0∞
  | some r, (k, x, .tossed) => f r.1 k x
  | _, _ => d
variable (cut gain : M.Rest → M.Kind → M.Known → ℝ≥0∞) (ε G : ℝ≥0∞)
def owed (σ : Sim.State M) : ℝ≥0∞ := (σ.attempts.map (held cut 0 σ.key)).sum + (M.cap - σ.attempts.length : ℕ) * ε
def gained (σ : Sim.State M) : ℝ≥0∞ := (σ.attempts.map (held gain 1 σ.key)).prod * G ^ (M.cap - σ.attempts.length)
def Dealt (ok : M.Rest → Prop) (σ : Sim.State M) : Prop := (σ.key = none → σ.attempts = []) ∧ ∀ r ∈ σ.key, ok r.1
variable {cut gain ε G}
theorem held_planned (f : M.Rest → M.Kind → M.Known → ℝ≥0∞) (d : ℝ≥0∞) (key k x p) : held f d key (k, x, .planned p) = d := by
  cases key <;> rfl
theorem held_placed (f : M.Rest → M.Kind → M.Known → ℝ≥0∞) (d : ℝ≥0∞) (key k x z) : held f d key (k, x, .placed z) = d := by
  cases key <;> rfl
theorem one_le_gained (hg : ∀ r k x, 1 ≤ gain r k x) (hG : 1 ≤ G) (σ : Sim.State M) : 1 ≤ gained gain G σ := by
  refine one_le_mul (List.one_le_prod_of_one_le fun a ha => ?_) (one_le_pow₀ hG)
  obtain ⟨⟨k, x, s⟩, -, rfl⟩ := List.mem_map.1 ha
  rcases σ.key with _ | r
  · exact le_rfl
  · cases s
    · exact hg ..
    · exact le_rfl
    · exact le_rfl

theorem plan_step {α : ℝ} (hα : 1 < α) {Even : Table → Prop} {w : Start} {img : M.Rest → Vec 6 Fq} {hash : Bytes → P Out}
    {pl pl' : M.Rest → M.Kind → M.Known → ρ.Wrap → PMF (Plan M)} (fin : ∀ r k x, gain r k x ≠ ⊤)
    (st : ∀ r k, Good w.a.2 ∧ Even w.g ∧ M.check r w.s → mean M.known (cut r k) ≤ ε ∧ mean M.known (gain r k) ≤ G ∧
      ∀ x off, Stake α (pl r k x off) (pl' r k x off) (cut r k x) (gain r k x))
    (c : Call M) (σ : Sim.State M) (T : Lazy) (x y : (c.Reply × Sim.State M) × Lazy → ℝ≥0∞)
    (i : Dealt (fun r => Good w.a.2 ∧ Even w.g ∧ M.check r w.s) σ) (fair : Fair Even w σ.key.isSome c) (one : ∀ r, x r ≤ 1)
    (ih : ∀ r, Dealt (fun r => Good w.a.2 ∧ Even w.g ∧ M.check r w.s) r.1.2 →
      x r ≤ owed cut ε r.1.2 + gained gain G r.1.2 ^ α⁻¹ * y r ^ (1 - α⁻¹)) :
    mean (lazyT ro (Sim.answerBy w.a.2 hash img (fun r k x off => some <$> sample (pl r k x off)) c σ) T) x ≤
      owed cut ε σ + gained gain G σ ^ α⁻¹ *
        mean (lazyT ro (Sim.answerBy w.a.2 hash img (fun r k x off => some <$> sample (pl' r k x off)) c σ) T) y ^ (1 - α⁻¹) := by
  have i0 : 0 < α⁻¹ := inv_pos.2 (by linarith)
  have i1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have stay (a : c.Reply) : mean (lazyT ro (pure (a, σ)) T) x ≤
      owed cut ε σ + gained gain G σ ^ α⁻¹ * mean (lazyT ro (pure (a, σ)) T) y ^ (1 - α⁻¹) := by
    rw [lazyT_pure, mean_pure, mean_pure]; exact ih _ i
  have drawn {γ : Type} (q : PMF γ) (f : γ → c.Reply × Sim.State M) (z : (c.Reply × Sim.State M) × Lazy → ℝ≥0∞) :
      mean (lazyT ro (f <$> sample q) T) z = mean q fun b => z (f b, T) := by
    show mean (q.bind fun b => PMF.pure (f b, T)) z = _
    simp only [mean_bind, mean_pure]
  cases c with
  | hash b =>
    simp only [Sim.answerBy, Sim.answer, lazyT_map, mean_map]
    exact mean_power i0 i1 _ (fun r _ => ih _ i) (mean_le _ fun _ _ => le_rfl) (mean_le _ fun _ _ => le_rfl)
  | deal r =>
    simp only [Sim.answerBy, Sim.answer]
    rcases hk : σ.key with _ | k
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false, lazyT_pure, mean_pure]
      have e := i.1 hk
      refine (ih _ ⟨fun h => e, fun r' hr => ?_⟩).trans_eq ?_
      · cases hr; exact fair.resolve_left (by simp [hk])
      · simp only [owed, gained, e, List.map_nil]
    · simp only [Option.isSome_some, if_true]; exact stay none
  | toss k =>
    simp only [Sim.answerBy, Sim.answer]
    split_ifs with h
    swap
    · exact stay none
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h.1
    obtain ⟨hc, hg, -⟩ := st r.1 k (i.2 r hr)
    have e : M.cap - σ.attempts.length = M.cap - (σ.attempts.length + 1) + 1 := by omega
    rw [drawn, drawn]
    refine mean_power i0 i1 _ (fun b _ => ih _ ⟨fun n => ?_, i.2⟩) ?_ ?_
    · exact absurd (hr.symm.trans n) (by simp)
    · simp only [owed, hr, List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_singleton, held, add_zero, mean_add, mean_const]
      rw [e, Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm _ ε]
      gcongr
    · simp only [gained, hr, List.map_append, List.prod_append, List.length_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_singleton, held, mul_one, mean_mul_const, mean_mul]
      rw [e, pow_succ, mul_assoc, mul_comm _ G]
      gcongr
  | complete j off =>
    simp only [Sim.answerBy]
    split
    swap
    · exact stay none
    rename_i r star k b hr hj
    simp only [Functor.map_map, Option.elim]
    rw [drawn, drawn]
    have eo (s : Sim.Stage M) (hs : held cut 0 σ.key (k, b, s) = 0) :
        owed cut ε { σ with attempts := σ.attempts.set j (k, b, s) } + cut r k b = owed cut ε σ := by
      have := sum_set_le hj (held cut 0 σ.key) (k, b, s)
      rw [hs, add_zero] at this
      simp only [owed, List.length_set]; rw [← this, hr, add_right_comm]; rfl
    have eg (s : Sim.Stage M) (hs : held gain 1 σ.key (k, b, s) = 1) :
        gained gain G { σ with attempts := σ.attempts.set j (k, b, s) } * gain r k b = gained gain G σ := by
      have := prod_set hj (held gain 1 σ.key) (k, b, s)
      rw [hs, mul_one] at this
      simp only [gained, List.length_set]; rw [← this, hr, mul_right_comm]; rfl
    rw [← eo (.placed none) (held_placed ..), ← eg (.placed none) (held_placed ..)]
    refine ((st r k (i.2 _ hr)).2.2 b off).power hα (fin r k b) (fun _ => one _) fun p =>
      (ih _ ⟨fun n => absurd (hr.symm.trans n) (by simp), i.2⟩).trans_eq ?_
    have e (f : M.Rest → M.Kind → M.Known → ℝ≥0∞) (d : ℝ≥0∞) : (σ.attempts.set j (k, b, .planned p)).map (held f d σ.key) =
        (σ.attempts.set j (k, b, .placed none)).map (held f d σ.key) := by rw [List.map_set, List.map_set, held_planned, held_placed]
    simp only [owed, gained, List.length_set, e]
  | place j mu =>
    simp only [Sim.answerBy, Sim.answer]
    split
    swap
    · exact stay none
    rename_i k b p hj
    split_ifs
    swap
    · exact stay none
    rw [lazyT_pure, mean_pure, mean_pure]
    refine (ih _ ⟨fun n => ?_, i.2⟩).trans_eq ?_
    · rw [i.1 n] at hj; cases hj
    have e (f : M.Rest → M.Kind → M.Known → ℝ≥0∞) (d : ℝ≥0∞) :
        (σ.attempts.set j (k, b, .placed p.z)).map (held f d σ.key) = σ.attempts.map (held f d σ.key) := by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hj
      have e' : held f d σ.key (k, b, .placed p.z) = held f d σ.key σ.attempts[j] := by rw [he, held_planned, held_placed]
      rw [List.map_set, e', ← List.map_set, List.set_getElem_self]
    simp only [owed, gained, List.length_set, e]
  | release j => exact stay _

/-- The bound for two laws of plans with stakes. -/
theorem planned_power {α εc G : ℝ} (hα : 1 < α) (ε0 : 0 ≤ εc) (G1 : 1 ≤ G) (Even : Table → Prop) (χ : PMF Pair)
    (pl pl' : Start → M.Rest → M.Kind → M.Known → ρ.Wrap → PMF (Plan M))
    (st : ∀ (w : Start) r k, Good w.a.2 → Even w.g → M.check r w.s → ∃ (cut : M.Known → ℝ≥0∞) (gain : M.Known → ℝ), (∀ x, 1 ≤ gain x) ∧
      mean M.known cut ≤ .ofReal εc ∧ mean M.known (fun x => .ofReal (gain x)) ≤ .ofReal G ∧
      ∀ x off, Stake α (pl w r k x off) (pl' w r k x off) (cut x) (.ofReal (gain x))) (B : Caller M) :
    (planned Even χ pl).chance B ≤ M.cap * εc + G ^ (M.cap / α : ℝ) * (planned Even χ pl').chance B ^ (1 - 1 / α) := by
  have a0 : 0 < α := by linarith
  have i0 : 0 < α⁻¹ := inv_pos.2 a0
  have i1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have G0 : 0 < G := by linarith
  have main : ENNReal.ofReal ((planned Even χ pl).chance B) ≤ M.cap * .ofReal εc + (.ofReal G ^ M.cap) ^ α⁻¹ *
      ENNReal.ofReal ((planned Even χ pl').chance B) ^ (1 - α⁻¹) := by
    rw [planned, planned, onTable_mean, onTable_mean]
    refine mean_power i0 i1 _ (fun w _ => ?_) (mean_le _ fun _ _ => le_rfl) (mean_le _ fun _ _ => le_rfl)
    have pick (r : M.Rest) (k : M.Kind) : ∃ (cut : M.Known → ℝ≥0∞) (gain : M.Known → ℝ), (∀ x, 1 ≤ gain x) ∧
        (Good w.a.2 ∧ Even w.g ∧ M.check r w.s → mean M.known cut ≤ .ofReal εc ∧ mean M.known (fun x => .ofReal (gain x)) ≤ .ofReal G ∧
          ∀ x off, Stake α (pl w r k x off) (pl' w r k x off) (cut x) (.ofReal (gain x))) := by
      by_cases h : Good w.a.2 ∧ Even w.g ∧ M.check r w.s
      · obtain ⟨cut, gain, a, b⟩ := st w r k h.1 h.2.1 h.2.2
        exact ⟨cut, gain, a, fun _ => b⟩
      · exact ⟨0, 1, fun _ => le_rfl, fun h' => absurd h' h⟩
    choose cut gain g1 st using pick
    refine le_trans (run_power (w := w) i0 i1 (Dealt fun r => Good w.a.2 ∧ Even w.g ∧ M.check r w.s) (owed cut (.ofReal εc))
      (gained (fun r k x => .ofReal (gain r k x)) (.ofReal G))
      (fun s _ => one_le_gained (fun r k x => ENNReal.one_le_ofReal.2 (g1 r k x)) (ENNReal.one_le_ofReal.2 G1) s)
      (host' := fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s) fun r k x off => some <$> sample (pl' w r k x off))
      (fun c s T x y i f => ?_) (B w.a) Sim.start _ ⟨fun _ => rfl, fun r hr => by cases hr⟩) (le_of_eq ?_)
    · exact plan_step hα (pl := pl w) (pl' := pl' w) (fun _ _ _ => ENNReal.ofReal_ne_top) st c s T x y i (f rfl)
    simp only [owed, gained, Sim.start, List.map_nil, List.sum_nil, List.prod_nil, List.length_nil, Nat.sub_zero, zero_add, one_mul]
  have n := chance_nonneg (planned Even χ pl') B
  generalize (planned Even χ pl).chance B = x, (planned Even χ pl').chance B = y at main n ⊢
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := G ^ _) (by positivity), ← ENNReal.ofReal_rpow_of_nonneg n (by rw [one_div]; linarith),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, div_eq_mul_inv (M.cap : ℝ), Real.rpow_mul G0.le,
    ← ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_natCast, ENNReal.ofReal_pow G0.le, one_div]
theorem rejects : Rejects := fun _ _ _ Even χ _ _ _ _ B snd =>
  planned_power snd.signs.1 snd.signs.2.1 snd.signs.2.2.1 Even χ _ _ (fun w r k => snd.stake w.a.2 w.g r w.s k) B
end Ogive.Core
