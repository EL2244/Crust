import RobustTables.Proof.Passes.Foul.BudgetGiven
import RobustTables.Proof.Blame.Budget
import RobustTables.Proof.Luck.Whole

/-! # Few attempts that are not clean, within a budget of calls -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Blame (Count moveFee counting)
open MoulinCores (bits)
open scoped ENNReal
open Luck Luck.Whole Giving
namespace Budgeting
section General
variable {Z α σ : Type} {V : Z → Type}
/-- A test that does not read the counts. -/
theorem mean_uncounted {fee : Z → Count} {h : (x : Z) → σ → PMF (V x × σ)} (c : Prog Z V α) (m : Count) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (c.serve (counting fee) m) s) (fun r => φ (r.1.1, r.2)) = mean (lawWith h c s) φ := by
  induction c generalizing m s with
  | ret b => exact (mean_pure _ _).trans (mean_pure _ _).symm
  | draw l k ih => exact (mean_bind _ _ _).trans ((mean_congr _ fun b _ => ih b m s).trans (mean_bind _ _ _).symm)
  | ask x k ih =>
    rw [Blame.serve_counting]
    exact (mean_bind _ _ _).trans ((mean_congr _ fun y _ => ih y.1 _ y.2).trans (mean_bind _ _ _).symm)
/-- A measure of the state that grows with the fees is bounded by the counts. -/
theorem grows_counted {fee : Z → Count} {h : (x : Z) → σ → PMF (V x × σ)} {μ : σ → ℕ∞} {π : Count → ℕ} (add : ∀ a b, π (a + b) = π a + π b)
    (hh : ∀ x s, ∀ r ∈ (h x s).support, μ r.2 ≤ μ s + π (fee x)) (c : Prog Z V α) (m : Count) (s : σ) (i : μ s ≤ π m) :
    ∀ r ∈ (lawWith h (c.serve (counting fee) m) s).support, μ r.2 ≤ π r.1.2 := by
  induction c generalizing m s with
  | ret b => intro r hr; rw [mem_lawWith_pure.1 hr]; exact i
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b m s i r hr
  | ask x k ih =>
    intro r hr
    rw [Blame.serve_counting] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ih y.1 _ y.2 ((hh x s y hy).trans ?_) r hr
    rw [add, Nat.cast_add]; gcongr
end General

variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Z : X.Cheats} {Q : ℕ} {ε ρ : ℝ} {β : ℕ} {H : Bytes → Out} {ν : Shares → PMF Pair} {key : Key}
  {next : Books p → Turn p} {n h h' m : ℕ}
theorem fee_tries (x : Bytes ⊕ X.Move) : (moveFee x).2.1 = (tries x).toNat ∧ (moveFee x).2.2 = (Luck.others x).toNat := by
  rcases x with z | x
  · exact ⟨rfl, rfl⟩
  · simp only [moveFee, tries, Luck.others]; cases x.Tries <;> exact ⟨rfl, rfl⟩
/-- An end within the budget has few cells. -/
theorem not_over {g : X.Fixed} {α : Type} (A : X.Player α) {r}
    (hr : r ∈ (lawWith (onMove C C' Q key (ahead H ν g)) (A.serve (counting moveFee) 0) (({}, {}, {}), fun _ => none)).support) (b : r.1.2 ≤ (h, h', m)) :
    ¬ Over C h' (h' + m) r.2.2 := by
  have one (K : Cell X → Prop) (π : Count → ℕ) (add : ∀ a b, π (a + b) = π a + π b)
      (hK : ∀ x s, Law.Calls (fun z => decide (K z)) (host C C' Q key x s) (π (moveFee x))) : filled K r.2.2 ≤ π r.1.2 :=
    grows_counted (μ := fun u : X.State × Tabs X => filled K u.2) add (fun x u y hy => by
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact filled_mixed (hK x u.1) ht) A 0 _ (by simp [filled]) r hr
  have a₁ := one (MineCell C) (·.2.1) (fun _ _ => rfl) fun x s => by rw [(fee_tries x).1]; exact (host_mine C C' Q key x s).law
  have a₂ := one (BlendCell Set.univ) (fun c => c.2.1 + c.2.2) (fun _ _ => add_add_add_comm ..) fun x s => by
    rw [(fee_tries x).1, (fee_tries x).2]; exact (host_blend C C' Q key _ x s).law
  rintro (e | e)
  · exact absurd (a₁.trans (Nat.cast_le.2 b.2.1)) (not_le.2 e)
  · exact absurd (a₂.trans (Nat.cast_le.2 (add_le_add b.2.1 b.2.2))) (not_le.2 e)
variable (C C' Z Q key next n) in
/-- The end of the run with its counts. -/
def ended : X.Whole ((((Books p × X.Net Z.σ) × Count) × X.State) × (Name → p.Party → Sent)) := do
  let r ← played C C' Q key ((Firm.together C Z Q next n).serve (counting moveFee) 0)
  (r, ·) <$> honestly C' key r.2.1 r.2.2.2 (r.1.1.1.given.map (·.attempt))
/-- The count on ends at which failed batches have named cheaters. -/
theorem good_le (hF : X.Fine C C' ε) (h1 : X.luck ε < 1) (hρ : 0 ≤ ρ) (hn : X.Audits next β ρ) :
    mean (lazy (cellLaw H ν) (ended C C' Z Q key next n) fun _ => none) (fun r => if r.1.1.2 ≤ (h, h', m) then ind (Good C X r.1.1.1.1) *
      (r.1.1.1.1.given.countP fun y => decide (¬ Clean C r.1.1.1.2 y.attempt (r.2 y.attempt)) : ℕ) else 0) ≤
    Q * (.ofReal ((h' + m : ℕ) * ε) + .ofReal ((h' + 1) ^ 2 * bits 511)) + .ofReal ((ρ + β * X.luck ε) / (1 - X.luck ε)) * p.f := by
  have hk := Sound.keeps
  have fr := frames_of hk
  have run := framesRun_of fr
  have be := before_of hk fr run apart
  have bw := between_of fr run apart
  have cl := closing_of hk fr run apart
  have bk := batchKeeps_of split be bw cl run apart
  have bs := batchStep_of bk (lateBatch_of lateFalls fr run apart split) (audit_of split be bw (testing_of hk) cl mass run apart) run apart
  refine lazy_le_mixed _ Firmly _ _ fun g => ?_
  have walk := session_le (Ψ := worth C C' Q key g h' (h' + m) _)
    (turn_le (Z := Z) (Q := Q) (H := H) (ν := ν) (key := key) (g := g) bk bs (listStep_of lateFalls run apart) hF h1 hρ rfl hn) n {}
  let φ (r : Books p × St Z) : ℝ≥0∞ := if Over C h' (h' + m) r.2.2.2 then 0 else ind (Good C X r.1) * foul C C' key g r.1.given r.2
  refine le_trans ?_ (coordinator_le (φ := φ) (Q := Q) (H := H) (ν := ν) (key := key) (g := g) (next := next) (n := n) (start_of hk) hF (fun σ => ?_) fun σ hσ =>
    (mean_mono _ fun r hr => le_worth ((walk σ hσ).1 r hr)).trans ((walk σ hσ).2.trans (worth_start hF hσ)))
  · rw [mean_onOrder, ← Firm.together, ← mean_uncounted (fee := moveFee) _ 0, mean_onMove, ← played_eq, ended, mean_lawWith_seq]
    refine mean_mono _ fun r hr => mean_le _ fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := mem_lawWith_map.1 hy
    dsimp only
    split
    · next b =>
      rw [played_eq] at hr
      simp only [φ]
      rw [if_neg (not_over (r := (r.1.1, r.1.2, r.2)) _ ((mem_onMove C C' Q key _).2 hr) b)]
      refine mul_le_mul' le_rfl (le_of_eq (congrArg Nat.cast (List.countP_congr fun z hz => ?_)))
      rw [decide_eq_true_iff, decide_eq_true_iff]
      exact iff_of_eq (congrArg (fun t => ¬ Clean C r.1.1.1.2 z.attempt t) (mem_honestly ht _ (List.mem_map_of_mem hz)))
    · exact zero_le
  · simp only [φ]
    split
    · exact zero_le
    · simp [foul, Books.given]
/-- The chance of an end within the budget that is not sound. -/
theorem unsound_le (fine : X.Fine C C' ε) :
    mean (lazy (cellLaw H ν) (Blame.idealRun C C' Q key H Z next n) fun _ => none) (fun r => ind (r.1 ∧ r.2 ≤ (h, h', m))) ≤
      .ofReal ((h' + 17 * m) * bits 127 + (6 * h' + 34 * m) * ε + (h' + m) * ε + (2 * (h' + m) * ε + p.f * h' / Fintype.card X.F) + (h' + 1) ^ 2 * bits 511) := by
  have e := eps_pos fine.ok; have b := bits_pos 511; have b' := bits_pos 127
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (Blame.union_at Sound.copy Sound.steady Z Q H ν key next n _ fine).trans ?_
  rw [Fin.sum_univ_five]
  have hl := Blame.loggedAt
  exact add_le_add (add_le_add (add_le_add (add_le_add (Blame.tagAt_of Sound.keeps Sound.timely hl p X C C' Z Q ε H ν key next n h h' m fine)
    (Blame.keyAt_of (keysShut_of aheadStep afterStep) hl p X C C' Z Q ε H ν key next n h h' m fine))
    (Blame.rowAt_of Sound.keeps Sound.timely hl p X C C' Z Q ε H ν key next n h h' m fine))
    (Blame.laneAt_of Sound.keeps Sound.keepsNet Sound.twice hl p X C C' Z Q ε H ν key next n h h' m fine))
    (Blame.leafAt_of hl p X C C' Z Q ε H ν key next n h h' m fine)
end Budgeting
open Budgeting

theorem foulBudget : FoulBudget := by
  intro p X C C' Z Q L ε ρ β H ν key next n h h' m hF h1 hρ hn
  have e₁ : idealFoul C C' Q key Z next n = (fun r => (r.1.1.1.1.given.countP fun y => decide (¬ Clean C r.1.1.1.2 y.attempt (r.2 y.attempt)), r.1.1.2)) <$>
      ended C C' Z Q key next n := by simp only [idealFoul, ended, _root_.map_bind, Functor.map_map, bind_pure_comp]
  have e₂ : Blame.idealRun C C' Q key H Z next n = (fun r => (¬ Firm.Sound C next H key r.1.1.1.1 r.1.1.1.2 r.1.2 r.2, r.1.1.2)) <$>
      ended C C' Z Q key next n := by simp only [Blame.idealRun, ended, _root_.map_bind, Functor.map_map, bind_pure_comp]
  have u := unsound_le (Z := Z) (Q := Q) (H := H) (ν := ν) (key := key) (next := next) (n := n) (h := h) (h' := h') (m := m) hF
  have hm := good_le (Z := Z) (Q := Q) (H := H) (ν := ν) (key := key) (n := n) (h := h) (h' := h') (m := m) hF h1 hρ hn
  rw [e₂, Luck.lazy_map, mean_map] at u
  rw [e₁, Luck.lazy_map, mean_map]
  refine (mean_mono _ (g' := fun r => (if r.1.1.2 ≤ (h, h', m) then ind (Good C X r.1.1.1.1) *
      (r.1.1.1.1.given.countP fun y => decide (¬ Clean C r.1.1.1.2 y.attempt (r.2 y.attempt)) : ℕ) else 0) +
      L * ind (¬ Firm.Sound C next H key r.1.1.1.1 r.1.1.1.2 r.1.2 r.2 ∧ r.1.1.2 ≤ (h, h', m))) fun r _ => ?_).trans ?_
  · dsimp only
    split
    · next b =>
      by_cases hs : Firm.Sound C next H key r.1.1.1.1 r.1.1.1.2 r.1.2 r.2
      · rw [ind_pos (show Good C X r.1.1.1.1 from hs.batches.1), one_mul]
        exact le_add_right (by exact_mod_cast min_le_right ..)
      · rw [ind_pos (And.intro hs b), mul_one]
        exact le_add_left (by exact_mod_cast min_le_left ..)
    · exact zero_le
  · rw [mean_add, mean_mul]
    refine (add_le_add hm (mul_le_mul' le_rfl u)).trans ?_
    have e := eps_pos hF.ok; have l := luck_pos hF.ok; have b := bits_pos 511; have b' := bits_pos 127
    have d : 0 ≤ (ρ + β * X.luck ε) / (1 - X.luck ε) := div_nonneg (by positivity) (by linarith)
    have t : bits 510 = 2 * bits 511 := by
      rw [show (510 : ℝ) = (510 : ℕ) by norm_num, show (511 : ℝ) = (511 : ℕ) by norm_num, bits_nat, bits_nat, pow_succ _ 510]; field_simp
    rw [← ENNReal.ofReal_natCast Q, ← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_natCast p.f, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg Q), ← ENNReal.ofReal_mul (Nat.cast_nonneg L), ← ENNReal.ofReal_mul d,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), Firm.slip, t]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : (Q : ℝ) ≤ L + (Q - L : ℕ) := by exact_mod_cast le_add_tsub
    have s := mul_le_mul_of_nonneg_right q (show 0 ≤ levy ε h' m by unfold levy; positivity)
    unfold levy at s ⊢
    generalize ((Q - L : ℕ) : ℝ) = z at s ⊢
    push_cast
    have r : (ρ + β * X.luck ε) / (1 - X.luck ε) * p.f = p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) := by ring
    rw [r]
    linarith

end RobustTables.Passes
