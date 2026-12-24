import Nunatak.Engine.Proof.Slips.SignerStat
import Nunatak.Engine.Proof.Slips.SignerDoom
/-! # The potential

Each run carries the chance that is left for a false proof of its other signer to pass: 1 if the claim after the coins read
so far is true though a relation is false, plus the chance of each coin still to come. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The chance of the coins to come -/
/-- The chance of the points from level `j` on. -/
def tail (F : Field₂) (ns j : ℕ) : ℝ≥0∞ := (∑ k ∈ Finset.Ico j 5, Check.deg ns k : ℕ) / (Fintype.card F.E - 2 ^ 16 : ℕ)
/-- The chance of the coins to come after `j` coins, where the weights were read at `N` points at most. -/
def rem (F : Field₂) (N ns j : ℕ) : ℝ≥0∞ :=
  if j = 0 then N / Fintype.card F.E + 1 / Fintype.card F.E + tail F ns 0 else tail F ns (j - 1)
theorem tail_anti (ns : ℕ) {j j' : ℕ} (h : j ≤ j') : tail F ns j' ≤ tail F ns j :=
  ENNReal.div_le_div_right (Nat.cast_le.2 (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left h))) _
theorem rem_anti (N ns : ℕ) {j j' : ℕ} (h : j ≤ j') : rem F N ns j' ≤ rem F N ns j := by
  unfold rem
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · omega
  · exact (tail_anti ns (Nat.zero_le _)).trans le_add_self
  · exact tail_anti ns (by omega)
theorem rem_succ (N ns : ℕ) (j : Fin 5) :
    Check.deg ns j / (Fintype.card F.E - 2 ^ 16 : ℕ) + rem F N ns (j.val + 2) = rem F N ns (j.val + 1) := by
  rw [rem, rem, if_neg (by omega), if_neg (by omega), tail, tail, ← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_cancel,
    show j.val + 2 - 1 = j.val + 1 by omega, Finset.sum_eq_sum_Ico_succ_bot j.isLt]
theorem rem_zero_le (N : ℕ) {ns : ℕ} (h : ns ≤ Facts.maxSlots) : rem F N ns 0 ≤ N / Fintype.card F.E + hiddenSound F := by
  rw [rem, if_pos rfl, add_assoc, hiddenSound]
  have k : ∀ K, ns ≤ K → Check.soundBound F.E ns ≤ (Finset.range (K + 1)).sup (Check.soundBound F.E) := fun K e =>
    Finset.le_sup (f := Check.soundBound F.E) (Finset.mem_range.2 (Nat.lt_succ_of_le e))
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (k slotCap (h.trans (by norm_num))))
  rw [Check.soundBound, tail, Finset.range_eq_Ico]

/-! ## The potential of a run -/
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (A : Mat) (N : ℕ)
/-- A relation of the corrupt signer's proof is false, and the run took five levels or the claim after the coins read so far is
true. -/
def Escaped (Θ : Seeds F M) (Wt : Wts F) (r : Run F M) : Prop :=
  Watched c r ∧ ∃ rq sd, r.request F M = some rq ∧ r.sid = some sd ∧
    let J := instOf A r rq sd (fam (viewOf c Fpr key Θ) rq sd) r.st
    FalseRel J.t₁ J.t₂ ∧ (stage r.st = 6 ∨
      ¬ J.Doomed (Wt ((Θ sd).coins (1 - r.me)).1) (Inputs.levelsIn r.st) ((Θ sd).coins (1 - r.me)) (stage r.st - 1))
/-- The chance that is left for run `r`. -/
def pot (Θ : Seeds F M) (Wt : Wts F) (r : Run F M) : ℝ≥0∞ :=
  if stage r.st = 6 then ind (Escaped c Fpr key A Θ Wt r) else if r.st.failed then 0
  else ind (1 ≤ stage r.st ∧ Escaped c Fpr key A Θ Wt r) + rem F N (slots r.plan) (stage r.st)
variable {c Fpr key A}
theorem instOf_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (Δ : Shifts F) (r : Run F M) (rq : Request)
    (sd : Sid) (st : RunState F M) (q : Option (Part F M)) :
    instOf A (shiftRun c Δ r) rq sd seed' { st with part := q } = instOf A r rq sd seed st := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
theorem out_iff {Θ : Seeds F M} {Wt : Wts F} {r : Run F M} {rq : Request} {sd : Sid} (hq : r.request F M = some rq)
    (hs : r.sid = some sd) : Escaped c Fpr key A Θ Wt r ↔ Watched c r ∧
      let J := instOf A r rq sd (fam (viewOf c Fpr key Θ) rq sd) r.st
      FalseRel J.t₁ J.t₂ ∧ (stage r.st = 6 ∨
        ¬ J.Doomed (Wt ((Θ sd).coins (1 - r.me)).1) (Inputs.levelsIn r.st) ((Θ sd).coins (1 - r.me)) (stage r.st - 1)) := by
  refine and_congr_right fun _ => ⟨fun ⟨rq', sd', h₁, h₂, h⟩ => ?_, fun h => ⟨rq, sd, hq, hs, h⟩⟩
  obtain rfl := Option.some.inj (hq.symm.trans h₁)
  obtain rfl := Option.some.inj (hs.symm.trans h₂)
  exact h
/-- **A redraw keeps the potential.** -/
theorem pot_reset {s : St F M} {r : Run F M} (k : RunOk c Fpr key A s r) (C : CoinTab F) (W : Wts F) (Δ : Shifts F) :
    pot c Fpr key A N (tweakAll (newCoins s.g s.Θ C) Δ s.Θ) (newWts s.seen s.Wt W) (shiftRun c Δ r) =
      pot c Fpr key A N s.Θ s.Wt r := by
  have key' : stage r.st = 6 ∨ (¬ r.st.failed ∧ 1 ≤ stage r.st) →
      (Escaped c Fpr key A (tweakAll (newCoins s.g s.Θ C) Δ s.Θ) (newWts s.seen s.Wt W) (shiftRun c Δ r) ↔
        Escaped c Fpr key A s.Θ s.Wt r) := fun h => by
    refine and_congr_right fun w => exists_congr fun rq => exists_congr fun sd => and_congr_right fun hq =>
      and_congr_right fun hs => ?_
    have e := instOf_same (A := A) (c := c) (fam_strip c Fpr key s.Θ (newCoins s.g s.Θ C) Δ rq sd) Δ r rq sd r.st
      (shiftRun c Δ r).st.part
    refine Iff.trans (by rw [show instOf A (shiftRun c Δ r) rq sd _ (shiftRun c Δ r).st = _ from e]) (and_congr_right fun _ => ?_)
    rcases h with h | ⟨h₁, h₂⟩
    · exact iff_of_true (.inl h) (.inl h)
    refine or_congr Iff.rfl (not_congr ?_)
    obtain ⟨g, m⟩ := k.stage w sd hs h₁
    have e₁ : (keepCoins (s.g sd) ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me))).1 = ((s.Θ sd).coins (1 - r.me)).1 :=
      if_pos (g ▸ h₂)
    show Inst.Doomed _ (newWts s.seen s.Wt W (keepCoins (s.g sd) ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me))).1)
      (Inputs.levelsIn r.st) (keepCoins (s.g sd) ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me))) (stage r.st - 1) ↔ _
    rw [e₁, newWts, if_pos (m h₂)]
    exact Inst.doomed_congr (instOf_ok A r (by rw [request_plan hq]; exact k.ok) ..) _ fun j hj => ⟨rfl, if_pos (by omega)⟩
  show (if stage r.st = 6 then _ else if r.st.failed then 0 else ind (1 ≤ stage r.st ∧ _) + rem F N (slots r.plan) (stage r.st)) = _
  unfold pot
  split_ifs with h₁ h₂
  · exact ind_congr (key' (.inl h₁))
  · rfl
  · exact congrArg (· + _) (ind_congr (and_congr_right fun h => key' (.inr ⟨h₂, h⟩)))
theorem pot_fail (Θ : Seeds F M) (Wt : Wts F) {r r' : Run F M} (h : r'.st = { r.st with failed := true }) (h₁ : r'.me = r.me)
    (h₂ : r'.plan = r.plan) (h₃ : r'.own = r.own) (h₄ : r'.other = r.other) (h₅ : r'.sid = r.sid) (h₆ : r'.gOld = r.gOld) :
    pot c Fpr key A N Θ Wt r' ≤ pot c Fpr key A N Θ Wt r := by
  obtain ⟨p, me, pl, ow, ot, sid, go, st, dn, gs⟩ := r'
  dsimp only at h h₁ h₂ h₃ h₄ h₅ h₆
  subst h h₁ h₂ h₃ h₄ h₅ h₆
  unfold pot
  by_cases k : stage r.st = 6
  · rw [if_pos k, if_pos (by exact k)]; exact le_rfl
  · rw [if_neg (by exact k), if_pos rfl]; exact zero_le
theorem pot_zero (Θ : Seeds F M) (Wt : Wts F) {r : Run F M} (h : stage r.st = 0) :
    pot c Fpr key A N Θ Wt r = if r.st.failed then 0 else rem F N (slots r.plan) 0 := by
  simp [pot, h]
/-- A body taken with no new coin read, or by a run whose other signer is honest, does not raise the potential. -/
theorem pot_took {Θ : Seeds F M} {Wt : Wts F} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M} {b : Body F}
    {st : RunState F M} (hq : r.request F M = some rq) (hs : r.sid = some sd) (ok : r.plan.Ok) (hl : ¬ r.st.failed)
    (hist : Hist (totalOf r.plan) r.st) (t : Took Wt (Run.inputs F M A r rq sd (fam (viewOf c Fpr key Θ) rq sd)) P r.st b st)
    (h : ¬ Watched c r ∨ stageAfter (totalOf r.plan) r.st b = stage r.st) :
    pot c Fpr key A N Θ Wt (ran r st) ≤ pot c Fpr key A N Θ Wt r := by
  have hist' : Hist (Run.inputs F M A r rq sd (fam (viewOf c Fpr key Θ) rq sd)).total r.st := by rwa [total_inputs hq]
  have es := t.stage
  have le := t.stage_le hist'
  rw [total_inputs hq] at es le
  have out : 1 ≤ stage st → Escaped c Fpr key A Θ Wt (ran r st) → stage st = stage r.st ∧ Escaped c Fpr key A Θ Wt r := fun p o => by
    have e : stage st = stage r.st := es.trans (h.resolve_left (not_not.2 o.1))
    have pos : 0 < Inputs.coinsOut r.st := by
      have := hist.lev
      rw [e, stage] at p
      split_ifs at p <;> omega
    obtain ⟨f₁, f₂⟩ := t.fixed hist' pos
    obtain ⟨w, fr, d⟩ := (out_iff (r := ran r st) hq hs).1 o
    have eI : instOf A (ran r st) rq sd (fam (viewOf c Fpr key Θ) rq sd) (ran r st).st =
        instOf A r rq sd (fam (viewOf c Fpr key Θ) rq sd) r.st := instOf_halves A r rq sd _ f₁ f₂
    rw [eI] at fr d
    refine ⟨e, (out_iff hq hs).2 ⟨w, fr, ?_⟩⟩
    by_cases six : stage r.st = 6
    · exact .inl six
    refine .inr fun d' => d.resolve_left (fun e' => six (e ▸ e')) ?_
    show Inst.Doomed _ _ (Inputs.levelsIn st) _ (stage st - 1)
    rw [e]
    refine (Inst.doomed_congr (instOf_ok A r (by rw [request_plan hq]; exact ok) ..) _ fun j hj => ⟨?_, rfl⟩).1 d'
    have := hist.lev'
    have lt : j.val < (Inputs.levelsIn r.st).length := by
      rw [stage] at hj six
      split_ifs at hj six <;> omega
    rw [t.levels, levelsIn_add, List.getD_append _ _ _ _ lt]
  show (if stage st = 6 then _ else if st.failed then 0 else ind (1 ≤ stage st ∧ _) + rem F N (slots r.plan) (stage st)) ≤ _
  unfold pot
  rw [if_neg hl]
  by_cases k : stage st = 6
  · rw [if_pos k]
    by_cases o : Escaped c Fpr key A Θ Wt (ran r st)
    · obtain ⟨e, o'⟩ := out (by omega) o
      rw [if_pos (e ▸ k), ind_pos o, ind_pos o']
    · rw [ind_neg o]; exact zero_le
  · have k' : stage r.st ≠ 6 := fun e => by
      have : stage st ≤ 6 := by have := (t.hist hist').five; rw [stage]; split_ifs <;> omega
      omega
    rw [if_neg k, if_neg k']
    split_ifs
    · exact zero_le
    · exact add_le_add (ind_mono fun ⟨p, o⟩ => ⟨(out p o).1 ▸ p, (out p o).2⟩) (rem_anti N _ (es ▸ le))

/-! ## A new coin -/
variable (c Fpr key A)
/-- The proof of the other signer as it stands when run `r` reads its next coin, on the body `b`. -/
def instAt (Θ : Seeds F M) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F) : Inst F :=
  instOf A r rq sd (fam (viewOf c Fpr key Θ) rq sd) (if stage r.st = 0 then { addBody r.st b with
    mine := r.st.mine ++ [⟨none, halvesNext (Run.inputs F M A r rq sd (fam (viewOf c Fpr key Θ) rq sd)) P (addBody r.st b),
      none, none, none⟩] } else r.st)
/-- A bound on the potential of the run after it reads its next coin, drawn from the tables `C` and `W`. -/
def drawn (s : St F M) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M) (b : Body F) (C : CoinTab F) (W : Wts F) : ℝ≥0∞ :=
  let J := instAt c Fpr key A s.Θ r rq sd P b
  let x := keepCoins (stage r.st) ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me))
  ind (FalseRel J.t₁ J.t₂ ∧ ¬ J.Doomed (newWts s.seen s.Wt W x.1) (Inputs.levelsIn (addBody r.st b)) x (stage r.st)) +
    rem F N (slots r.plan) (stage r.st + 1)
variable {c Fpr key A}
theorem mean_tab (sd : Sid) (i : Signer) (f : Coins F → ℝ≥0∞) : mean (unif (CoinTab F)) (fun C => f (C sd i)) = mean (unif (Coins F)) f :=
  (mean_eval sd fun y : Signer → Coins F => f (y i)).trans (mean_eval i f)
theorem mean_drawn {s : St F M} {r : Run F M} (k : RunOk c Fpr key A s r) (w : Watched c r) {rq : Request} {sd : Sid}
    (hq : r.request F M = some rq) (hs : r.sid = some sd) (hl : ¬ r.st.failed) (h5 : stage r.st ≤ 5) (hN : s.seen.length ≤ N)
    (P : Part F M) (b : Body F) :
    mean (unif (CoinTab F)) (fun C => mean (unif (Wts F)) fun W => drawn c Fpr key A N s r rq sd P b C W) ≤
      pot c Fpr key A N s.Θ s.Wt r := by
  have ok : (instAt c Fpr key A s.Θ r rq sd P b).Ok := instOf_ok A r (by rw [request_plan hq]; exact k.ok) ..
  have sl : (instAt c Fpr key A s.Θ r rq sd P b).t₁.1.sum = slots r.plan := by
    rw [instAt, (instOf_shape ..).1, request_plan hq]; rfl
  unfold drawn pot
  rw [if_neg (by omega), if_neg hl]
  simp only [mean_add_const]
  by_cases z : stage r.st = 0
  · generalize instAt c Fpr key A s.Θ r rq sd P b = J at *
    generalize Inputs.levelsIn (addBody r.st b) = lv
    rw [z, rem, rem, if_neg (by omega), if_pos rfl]
    refine le_trans (add_le_add ?_ le_rfl) le_add_self
    refine (mean_tab sd (1 - r.me) fun y => mean (unif (Wts F)) fun W => ind (FalseRel J.t₁ J.t₂ ∧
      ¬ J.Doomed (newWts s.seen s.Wt W (keepCoins 0 ((s.Θ sd).coins (1 - r.me)) y).1) lv
        (keepCoins 0 ((s.Θ sd).coins (1 - r.me)) y) 0)).le.trans ?_
    calc _ ≤ mean (unif (Coins F)) fun y => ind (y.1 ∈ s.seen) + 1 / Fintype.card F.E := by
          refine mean_mono _ fun y _ => ?_
          by_cases m : y.1 ∈ s.seen
          · exact (mean_ind_le_one _ _).trans ((ind_pos m).ge.trans le_self_add)
          refine le_trans ?_ le_add_self
          by_cases f : FalseRel J.t₁ J.t₂
          · refine le_trans (mean_mono _ fun W _ => ind_mono fun e => ?_) ((mean_eval y.1 fun u => ind (¬ J.Doomed u lv
              (keepCoins 0 ((s.Θ sd).coins (1 - r.me)) y) 0)).le.trans (Inst.doomed_weights ok f _ _))
            have : newWts s.seen s.Wt W (keepCoins 0 ((s.Θ sd).coins (1 - r.me)) y).1 = W y.1 := if_neg m
            exact this ▸ e.2
          · exact (mean_le _ fun W _ => (ind_neg fun e => f e.1).le).trans zero_le
      _ ≤ _ := by
          rw [mean_add_const, mean_unif_prod]
          simp only [mean_const]
          refine add_le_add (mean_unif_set {y | y ∈ s.seen} N ?_) le_rfl
          have e : ({y | y ∈ s.seen} : Set F.E) = ↑s.seen.toFinset := by ext y; simp
          rw [e, Set.encard_coe_eq_coe_finsetCard]
          exact_mod_cast (List.toFinset_card_le _).trans hN
  · obtain ⟨j, hj⟩ : ∃ j : Fin 5, stage r.st = j.val + 1 := ⟨⟨stage r.st - 1, by omega⟩, by dsimp only; omega⟩
    have eJ : instAt c Fpr key A s.Θ r rq sd P b = instOf A r rq sd (fam (viewOf c Fpr key s.Θ) rq sd) r.st := by
      rw [instAt, if_neg z]
    by_cases o : Escaped c Fpr key A s.Θ s.Wt r
    · rw [ind_pos ⟨by omega, o⟩]
      exact add_le_add (mean_le_one _ fun _ => mean_ind_le_one _ _) (rem_anti N _ (Nat.le_succ _))
    rw [out_iff hq hs, ← eJ] at o
    generalize instAt c Fpr key A s.Θ r rq sd P b = J at *
    refine le_trans ?_ le_add_self
    rw [hj, ← rem_succ, ← sl]
    refine add_le_add ?_ le_rfl
    by_cases f : FalseRel J.t₁ J.t₂
    swap
    · exact (mean_le _ fun C _ => mean_le _ fun W _ => (ind_neg fun e => f e.1).le).trans zero_le
    have d : J.Doomed (s.Wt ((s.Θ sd).coins (1 - r.me)).1) (Inputs.levelsIn r.st) ((s.Θ sd).coins (1 - r.me)) j := by
      by_contra d
      exact o ⟨w, f, .inr (by rw [hj]; exact d)⟩
    have m := (k.stage w sd hs hl).2 (by omega)
    generalize (s.Θ sd).coins (1 - r.me) = x at *
    refine (mean_tab sd (1 - r.me) fun y => mean (unif (Wts F)) fun W => ind (FalseRel J.t₁ J.t₂ ∧
      ¬ J.Doomed (newWts s.seen s.Wt W (keepCoins (j.val + 1) x y).1) (Inputs.levelsIn (addBody r.st b))
        (keepCoins (j.val + 1) x y) (j.val + 1))).le.trans ?_
    rw [mean_coins j]
    refine mean_le _ fun y _ => le_trans (mean_mono _ fun p _ => mean_le _ fun W _ => ind_mono fun e => ?_)
      (Inst.doomed_point ok (s.Wt x.1) (Inputs.levelsIn (addBody r.st b)) (keepCoins (j.val + 1) x y) j ?_)
    · have e₁ : keepCoins (j.val + 1) x (y.1, update y.2 j p) =
          ((keepCoins (j.val + 1) x y).1, update (keepCoins (j.val + 1) x y).2 j p) := by
        refine Prod.ext rfl (funext fun n => ?_)
        by_cases e' : n = j
        · subst e'; simp [keepCoins]
        · simp [keepCoins, update_of_ne e']
      have e₂ : newWts s.seen s.Wt W (keepCoins (j.val + 1) x (y.1, update y.2 j p)).1 = s.Wt x.1 := by
        have : (keepCoins (j.val + 1) x (y.1, update y.2 j p)).1 = x.1 := by simp [keepCoins]
        rw [this, newWts, if_pos m]
      rw [e₂, e₁] at e
      exact e.2
    · refine (Inst.doomed_congr ok _ fun n hn => ⟨?_, (if_pos (by omega)).symm⟩).1 d
      have := k.hist.lev'
      have lt : n.val < (Inputs.levelsIn r.st).length := by
        rw [stage] at hj
        split_ifs at hj <;> omega
      rw [levelsIn_add, List.getD_append _ _ _ _ lt]
/-- After a redraw, a body taken with a new coin read leaves at most this potential. -/
theorem pot_le_drawn (hc : c.active = true) {s : St F M} (h : Inv c Fpr key A s) {r : Run F M} (m : r ∈ s.z.runs) (w : Watched c r)
    {rq : Request} {sd : Sid} {P : Part F M} (hq : r.request F M = some rq) (hs : r.sid = some sd) (hp : r.st.part = some P)
    (hl : ¬ r.st.failed) (C : CoinTab F) (W : Wts F) (Y : Shifts F) {b : Body F} {st : RunState F M} {P₁ : Part F M} :
    let s₁ := reset c Fpr key A s C W Y
    let r₁ := shiftRun c (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y) r
    r₁.st.part = some P₁ → Took s₁.Wt (Run.inputs F M A r₁ rq sd (fam (viewOf c Fpr key s₁.Θ) rq sd)) P₁ r₁.st b st →
    stageAfter (totalOf r.plan) r.st b ≠ stage r.st →
      pot c Fpr key A N s₁.Θ s₁.Wt (ran r₁ st) ≤ drawn c Fpr key A N s r rq sd P b C W := by
  intro s₁ r₁ hp₁ t ne
  have k := h.run r m
  have k₁ : RunOk c Fpr key A s₁ r₁ := (h.reset hc C W Y).run r₁ (List.mem_map_of_mem m)
  have hq₁ : r₁.request F M = some rq := hq
  have hist : Hist (Run.inputs F M A r₁ rq sd (fam (viewOf c Fpr key s₁.Θ) rq sd)).total r₁.st := by
    rw [total_inputs hq₁]; exact k₁.hist
  have es : stage st = stageAfter (totalOf r.plan) r.st b := by have := t.stage; rwa [total_inputs hq₁] at this
  have cnt : (Inputs.levelsIn (addBody r.st b)).length = (Inputs.levelsIn r.st).length ∨
      ((Inputs.levelsIn (addBody r.st b)).length = (Inputs.levelsIn r.st).length + 1 ∧ (Inputs.levelsIn r.st).length < 5 ∧
        (Inputs.levelsIn r.st).length + 1 ≤ Inputs.coinsOut r.st) := t.count
  have k₅ := k.hist.five
  have k₆ := k.hist.lev
  have nx : stage st = stage r.st + 1 := by
    rw [es]
    unfold stageAfter stage at *
    split_ifs at * <;> omega
  have ex : (s₁.Θ sd).coins (1 - r.me) = keepCoins (stage r.st) ((s.Θ sd).coins (1 - r.me)) (C sd (1 - r.me)) := by
    rw [← (k.stage w sd hs hl).1]; rfl
  have e := fam_strip c Fpr key s.Θ (newCoins s.g s.Θ C)
    (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y) rq sd
  have eJ₁ : instOf A r₁ rq sd (fam (viewOf c Fpr key s₁.Θ) rq sd) r₁.st = instOf A r rq sd (fam (viewOf c Fpr key s.Θ) rq sd) r.st :=
    instOf_same e _ r rq sd r.st _
  have eJ : instOf A (ran r₁ st) rq sd (fam (viewOf c Fpr key s₁.Θ) rq sd) (ran r₁ st).st = instAt c Fpr key A s.Θ r rq sd P b := by
    unfold instAt
    by_cases z : stage r.st = 0
    · rw [if_pos z, ← instOf_same (c := c) e _ r rq sd _ none]
      refine instOf_halves A r₁ rq sd _ ?_ t.theirHalves
      have ne' : ¬ Ended r₁.st := fun e' => by
        have := k.hist.fin e'
        rw [stage, if_pos this] at z; omega
      obtain rfl := Option.some.inj (hp₁.symm.trans (congrArg (Option.map _) hp))
      refine t.halves.trans ?_
      rw [if_neg ne']
      have := halvesNext_same (inputs_same e A r rq sd) P (Inputs.otherFromPart P + shiftOf c
        (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y) r) (addBody r.st b) r₁.st.part
      refine (congrArg (Inputs.halvesOf r.st true ++ ·) this).trans ?_
      simp [Inputs.halvesOf]
    · rw [if_neg z, ← eJ₁]
      have pos : 0 < Inputs.coinsOut r₁.st := by
        change 0 < Inputs.coinsOut r.st
        rw [stage] at z
        split_ifs at z <;> omega
      obtain ⟨f₁, f₂⟩ := t.fixed hist pos
      exact instOf_halves A r₁ rq sd _ f₁ f₂
  have out : Escaped c Fpr key A s₁.Θ s₁.Wt (ran r₁ st) → FalseRel (instAt c Fpr key A s.Θ r rq sd P b).t₁
      (instAt c Fpr key A s.Θ r rq sd P b).t₂ ∧ ¬ (instAt c Fpr key A s.Θ r rq sd P b).Doomed
        (s₁.Wt ((s₁.Θ sd).coins (1 - r.me)).1) (Inputs.levelsIn (addBody r.st b)) ((s₁.Θ sd).coins (1 - r.me)) (stage r.st) := fun o => by
    obtain ⟨-, fr, d⟩ := (out_iff (r := ran r₁ st) hq hs).1 o
    rw [eJ] at fr d
    refine ⟨fr, fun d' => ?_⟩
    rcases d with d | d
    · have five : stage r.st = 5 := by change stage st = 6 at d; omega
      have l4 : (Inputs.levelsIn r.st).length = 4 ∧ (Inputs.levelsIn (addBody r.st b)).length = 5 := by
        change stage st = 6 at d
        rw [es, stageAfter] at d
        rw [stage] at five
        by_cases s : ¬ Ended r.st ∧ Shows (totalOf r.plan) (addBody r.st b)
        · have : Inputs.coinsOut r.st < 5 := s.2.2.2.1
          split_ifs at five <;> omega
        · rw [if_neg s] at d
          split_ifs at five d <;> omega
      rcases hb : b.level with _ | lv
      · have := levelsIn_add r.st b
        rw [hb] at this
        simp [this, l4.1] at l4
      have pass := (t.level lv hb).2.2 l4.1
      rw [five, instAt, if_neg (by omega), ← eJ₁, levelsIn_add, hb] at d'
      refine Inst.doomed_test (instOf_ok A r₁ (by rw [request_plan hq]; exact k.ok) ..) _ _ _ d' ?_
      have w₁ : Watched c r₁ := w
      have pr : proverOf c rq.plan.roles = 1 - r.me := by rw [request_plan hq]; exact (w.prover hc).symm
      unfold Passes at pass
      rw [(k₁.pair w₁ rq sd P₁ hq₁ hs hp₁).2, coinsOf_inputs c Fpr key _ hq₁, runCoins_watched hc w₁, truePair, plain,
        coinsFor_watched hc w₁ hq₁, pr] at pass
      exact pass
    · refine d ?_
      show Inst.Doomed _ _ (Inputs.levelsIn st) _ (stage st - 1)
      rw [nx, t.levels]
      exact d'
  rw [ex] at out
  show (if stage st = 6 then _ else if st.failed then 0 else ind (1 ≤ stage st ∧ _) + rem F N (slots r.plan) (stage st)) ≤ _
  unfold drawn
  split_ifs
  · exact (ind_mono out).trans le_self_add
  · exact zero_le
  · rw [nx]; exact add_le_add (ind_mono fun o => out o.2) le_rfl
end Nunatak.Engine.Slips.Signer
